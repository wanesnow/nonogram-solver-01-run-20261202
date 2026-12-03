import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { solveSat } from './sat.ts';
import { beliefSolve, repair } from './belief.ts';

const inputDirectory = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDirectory = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function readPuzzle(id) {
  const text = readFileSync(`${inputDirectory}/${id}/puzzle.txt`, 'utf8').trimEnd().split(/\r?\n/);
  const [width, height] = text[0].trim().split(/\s+/).map(Number);
  const clues = text.slice(1, 1 + width + height).map(line => line.trim().split(/\s+/).map(Number).filter(value => value > 0));
  return { id, width, height, clues };
}

function makeLine(indices, clue) {
  const empty = [];
  const filled = [];
  let state = 0;
  empty[0] = 0;
  filled[0] = -1;
  for (let block = 0; block < clue.length; block++) {
    filled[state] = state + 1;
    for (let offset = 0; offset < clue[block]; offset++) {
      state++;
      empty[state] = -1;
      filled[state] = offset + 1 < clue[block] ? state + 1 : -1;
    }
    if (block + 1 < clue.length) {
      empty[state] = state + 1;
      state++;
      empty[state] = state;
      filled[state] = -1;
    }
  }
  empty[state] = state;
  const states = state + 1;
  return {
    indices, empty: Int16Array.from(empty), filled: Int16Array.from(filled), states,
    forward: new Float64Array((indices.length + 1) * states),
    backward: new Float64Array((indices.length + 1) * states),
    probabilities: new Float64Array(indices.length), count: 0, cache: new Map(),
  };
}

function analyze(line, grid, budget) {
  const { indices, empty, filled, states, forward, backward, probabilities } = line;
  const length = indices.length;
  budget.work += length;
  if (budget.work > budget.limit) return -1;
  let key = '';
  for (const cell of indices) key += grid[cell];
  const cached = line.cache.get(key);
  if (cached) {
    line.count = cached.count;
    probabilities.set(cached.probabilities);
    for (let position = 0; position < length; position++) if (cached.values[position]) grid[indices[position]] = cached.values[position];
    return cached.count ? 1 : 0;
  }
  budget.work += length * states * 3;
  if (budget.work > budget.limit) return -1;
  forward.fill(0);
  backward.fill(0);
  forward[0] = 1;
  for (let position = 0; position < length; position++) {
    const value = grid[indices[position]];
    const base = position * states;
    const next = base + states;
    for (let state = 0; state < states; state++) {
      const paths = forward[base + state];
      if (!paths) continue;
      if (value !== 1 && empty[state] >= 0) forward[next + empty[state]] += paths;
      if (value !== 2 && filled[state] >= 0) forward[next + filled[state]] += paths;
    }
  }
  const count = forward[length * states + states - 1];
  line.count = count;
  if (!count) return 0;
  backward[length * states + states - 1] = 1;
  for (let position = length - 1; position >= 0; position--) {
    const value = grid[indices[position]];
    const base = position * states;
    const next = base + states;
    let black = 0;
    let white = 0;
    for (let state = 0; state < states; state++) {
      const blackPaths = value !== 2 && filled[state] >= 0 ? backward[next + filled[state]] : 0;
      const whitePaths = value !== 1 && empty[state] >= 0 ? backward[next + empty[state]] : 0;
      backward[base + state] = blackPaths + whitePaths;
      black += forward[base + state] * blackPaths;
      white += forward[base + state] * whitePaths;
    }
    probabilities[position] = black / count;
    if (grid[indices[position]] === 0 && (!black || !white)) grid[indices[position]] = black ? 1 : 2;
  }
  if (line.cache.size >= 128) line.cache.delete(line.cache.keys().next().value);
  line.cache.set(key, { count, probabilities: probabilities.slice(), values: Uint8Array.from(indices, cell => grid[cell]) });
  return 1;
}

function propagate(lines, grid, width, height, budget, initial, reasons) {
  const queue = initial ? [...initial] : lines.map((line, index) => index);
  const queued = new Uint8Array(lines.length);
  for (const index of queue) queued[index] = 1;
  for (let head = 0; head < queue.length; head++) {
    const index = queue[head];
    queued[index] = 0;
    const line = lines[index];
    const previous = line.indices.map(cell => grid[cell]);
    const status = analyze(line, grid, budget);
    if (status !== 1) {
      if (status === 0 && reasons) {
        budget.conflict = 0n;
        for (const cell of line.indices) budget.conflict |= reasons[cell];
      }
      return status;
    }
    let explanation = null;
    for (let position = 0; position < line.indices.length; position++) {
      const cell = line.indices[position];
      if (previous[position] === grid[cell]) continue;
      if (reasons) {
        if (explanation === null) {
          explanation = 0n;
          for (let source = 0; source < line.indices.length; source++) if (previous[source]) explanation |= reasons[line.indices[source]];
        }
        reasons[cell] = explanation;
      }
      const crossing = index < height ? height + cell % width : Math.floor(cell / width);
      if (!queued[crossing]) {
        queued[crossing] = 1;
        queue.push(crossing);
      }
    }
  }
  return 1;
}

function placements(line, grid) {
  const answers = [];
  const pattern = new Uint8Array(line.indices.length);
  function visit(position, state) {
    if (position === pattern.length) {
      if (state === line.states - 1) answers.push(pattern.slice());
      return;
    }
    const value = grid[line.indices[position]];
    const next = (position + 1) * line.states;
    const black = line.filled[state];
    const white = line.empty[state];
    if (value !== 2 && black >= 0 && line.backward[next + black]) {
      pattern[position] = 1;
      visit(position + 1, black);
    }
    if (value !== 1 && white >= 0 && line.backward[next + white]) {
      pattern[position] = 2;
      visit(position + 1, white);
    }
  }
  visit(0, 0);
  return answers;
}

function solve(puzzle, limit, initialGrid = null) {
  const { width, height, clues } = puzzle;
  const lines = [];
  for (let row = 0; row < height; row++) lines.push(makeLine(Array.from({ length: width }, (_, column) => row * width + column), clues[row]));
  for (let column = 0; column < width; column++) lines.push(makeLine(Array.from({ length: height }, (_, row) => row * width + column), clues[height + column]));
  const budget = { work: 0, limit, nodes: 0 };
  let best = new Uint8Array(width * height);
  let bestKnown = 0;
  function search(grid, initial) {
    budget.nodes++;
    const status = propagate(lines, grid, width, height, budget, initial);
    if (status !== 1) return null;
    let unknown = 0;
    for (const value of grid) if (value === 0) unknown++;
    if (grid.length - unknown > bestKnown) {
      best = grid.slice();
      bestKnown = grid.length - unknown;
    }
    if (!unknown) return grid;
    const candidates = [];
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell]) continue;
      const row = Math.floor(cell / width);
      const column = cell % width;
      const blackRow = lines[row].probabilities[column];
      const blackColumn = lines[height + column].probabilities[row];
      const black = blackRow * blackColumn;
      const white = (1 - blackRow) * (1 - blackColumn);
      const probability = black / (black + white);
      const score = 1 / Math.log2(Math.min(lines[row].count, lines[height + column].count) + 1) + Math.abs(probability - 0.5) * 0.4;
      candidates.push({ cell, row, column, preferred: probability >= 0.5 ? 1 : 2, score });
    }
    candidates.sort((left, right) => right.score - left.score || left.cell - right.cell);
    const probeCount = Math.min(candidates.length, budget.nodes === 1 ? 256 : 64);
    let selected = null;
    let impact = -1;
    for (let candidateIndex = 0; candidateIndex < probeCount; candidateIndex++) {
      const candidate = candidates[candidateIndex];
      const branches = [];
      const statuses = [];
      const reductions = [];
      for (const value of [candidate.preferred, 3 - candidate.preferred]) {
        const branch = grid.slice();
        branch[candidate.cell] = value;
        const status = propagate(lines, branch, width, height, budget, [candidate.row, height + candidate.column]);
        if (status < 0) return null;
        branches.push(branch);
        statuses.push(status);
        let remaining = 0;
        for (const known of branch) if (!known) remaining++;
        reductions.push(unknown - remaining);
        if (status === 1 && !remaining) return branch;
      }
      if (!statuses[0] && !statuses[1]) return null;
      if (!statuses[0] || !statuses[1]) return search(branches[statuses[0] ? 0 : 1]);
      let changed = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (!grid[cell] && branches[0][cell] && branches[0][cell] === branches[1][cell]) {
          grid[cell] = branches[0][cell];
          changed = true;
        }
      }
      if (changed) return search(grid);
      const score = Math.min(...reductions) * 10 + Math.max(...reductions);
      if (score > impact) {
        impact = score;
        selected = branches;
      }
    }
    for (const branch of selected) {
      const answer = search(branch);
      if (answer) return answer;
      if (budget.work > budget.limit) return null;
    }
    return null;
  }
  const answer = search(initialGrid ? initialGrid.slice() : new Uint8Array(width * height));
  return { grid: answer ?? best, solved: answer !== null, work: budget.work, nodes: budget.nodes, known: bestKnown };
}

function solveBackjump(puzzle, limit) {
  const { width, height, clues } = puzzle;
  const lines = [];
  for (let row = 0; row < height; row++) lines.push(makeLine(Array.from({ length: width }, (_, column) => row * width + column), clues[row]));
  for (let column = 0; column < width; column++) lines.push(makeLine(Array.from({ length: height }, (_, row) => row * width + column), clues[height + column]));
  const budget = { work: 0, limit, nodes: 0, conflict: 0n };
  let best = new Uint8Array(width * height);
  let bestKnown = 0;
  function visit(grid, reasons, depth) {
    budget.nodes++;
    const status = propagate(lines, grid, width, height, budget, null, reasons);
    if (status < 0) return null;
    if (!status) return budget.conflict;
    let unknown = 0;
    for (const value of grid) if (!value) unknown++;
    if (grid.length - unknown > bestKnown) {
      best = grid.slice();
      bestKnown = grid.length - unknown;
    }
    if (!unknown) return grid;
    let chosen = -1;
    let smallest = Infinity;
    for (let index = 0; index < lines.length; index++) {
      const line = lines[index];
      if (line.count > 1 && line.count < smallest && line.indices.some(cell => !grid[cell])) {
        chosen = index;
        smallest = line.count;
      }
    }
    const line = lines[chosen];
    let cell = -1;
    let preferred = 1;
    let certainty = -1;
    for (let position = 0; position < line.indices.length; position++) {
      const index = line.indices[position];
      if (grid[index]) continue;
      const row = Math.floor(index / width);
      const column = index % width;
      const blackRow = lines[row].probabilities[column];
      const blackColumn = lines[height + column].probabilities[row];
      const black = blackRow * blackColumn;
      const white = (1 - blackRow) * (1 - blackColumn);
      const probability = black / (black + white);
      if (Math.abs(probability - 0.5) > certainty) {
        certainty = Math.abs(probability - 0.5);
        cell = index;
        preferred = probability >= 0.5 ? 1 : 2;
      }
    }
    const decision = 1n << BigInt(depth);
    let conflict = 0n;
    for (const value of [preferred, 3 - preferred]) {
      const branch = grid.slice();
      const evidence = reasons.slice();
      branch[cell] = value;
      evidence[cell] = decision;
      const result = visit(branch, evidence, depth + 1);
      if (result === null || typeof result !== 'bigint') return result;
      if (!(result & decision)) return result;
      conflict |= result;
    }
    return conflict & ~decision;
  }
  const answer = visit(new Uint8Array(width * height), Array(width * height).fill(0n), 0);
  const solved = answer !== null && typeof answer !== 'bigint';
  return { grid: solved ? answer : best, solved, work: budget.work, nodes: budget.nodes, known: bestKnown };
}

const puzzles = readdirSync(inputDirectory).sort().map(readPuzzle).sort((left, right) => left.width * left.height - right.width * right.height || left.id.localeCompare(right.id));
let remainingWork = 5_000_000_000;
for (const puzzle of puzzles) {
  let result = { grid: new Uint8Array(puzzle.width * puzzle.height), solved: false, work: 0, nodes: 0, known: 0 };
  if (puzzle.width <= 50 && puzzle.height <= 50 && remainingWork > 0) {
    result = solve(puzzle, Math.min(100_000_000, Math.floor(remainingWork / 4)));
    remainingWork -= result.work * 4;
  }
  if (!result.solved && remainingWork > 0) {
    const belief = beliefSolve(puzzle, makeLine, propagate, Math.min(600_000_000, remainingWork), true);
    remainingWork -= belief.work;
    result = { ...belief, nodes: belief.iterations, known: belief.grid.length };
    if (!result.solved && remainingWork > 0) {
      const corrected = repair(puzzle, belief, solve, Math.min(180_000_000, Math.floor(remainingWork / 4)));
      remainingWork -= corrected.work * 4;
      if (corrected.solved) result = corrected;
    }
    if (!result.solved && remainingWork > 0) {
      const corrected = solveSat(puzzle, makeLine, analyze, propagate, Math.min(100_000_000, Math.floor(remainingWork / 7)), 'lazy', belief.probabilities);
      remainingWork -= corrected.work * 7;
      if (corrected.solved) result = corrected;
    }
  }
  const rows = [];
  for (let row = 0; row < puzzle.height; row++) {
    let text = '';
    for (let column = 0; column < puzzle.width; column++) text += result.grid[row * puzzle.width + column] === 1 ? '#' : '.';
    rows.push(text);
  }
  mkdirSync(`${outputDirectory}/${puzzle.id}`, { recursive: true });
  writeFileSync(`${outputDirectory}/${puzzle.id}/solution.txt`, rows.join('\n') + '\n');
  console.error(`${puzzle.id} ${puzzle.width}x${puzzle.height} solved=${result.solved} work=${result.work} nodes=${result.nodes} known=${result.known} remaining=${remainingWork}`);
}
