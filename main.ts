import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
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
    for (let state = Math.max(0, states - 1 - (length - position)); state <= Math.min(position, states - 1); state++) {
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
    for (let state = Math.max(0, states - 1 - (length - position)); state <= Math.min(position, states - 1); state++) {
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

function propagate(lines, grid, width, height, budget, initial) {
  const queue = initial ? [...initial] : lines.map((line, index) => index);
  const queued = new Uint8Array(lines.length);
  for (const index of queue) queued[index] = 1;
  for (let head = 0; head < queue.length; head++) {
    const index = queue[head];
    queued[index] = 0;
    const line = lines[index];
    const previous = line.indices.map(cell => grid[cell]);
    const status = analyze(line, grid, budget);
    if (status !== 1) return status;
    for (let position = 0; position < line.indices.length; position++) {
      const cell = line.indices[position];
      if (previous[position] === grid[cell]) continue;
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
const puzzles = readdirSync(inputDirectory).sort().map(readPuzzle).sort((left, right) => left.width * left.height - right.width * right.height || left.id.localeCompare(right.id));
let remainingWork = 10_000_000_000;
const records = puzzles.map(puzzle => ({ puzzle, result: { grid: new Uint8Array(puzzle.width * puzzle.height), solved: false, work: 0, nodes: 0, known: 0, violations: Infinity }, spent: 0 }));
for (const record of records) {
  const { puzzle } = record;
  if (puzzle.width <= 50 && puzzle.height <= 50 && remainingWork > 0) {
    record.result = solve(puzzle, Math.min(100_000_000, Math.floor(remainingWork / 4)));
    record.spent += record.result.work * 4;
    remainingWork = Math.max(0, remainingWork - record.result.work * 4);
  }
}
const trajectories = [
  { limit: 800_000_000, damping: 0.85, scale: 700, cap: 0.35, rate: 0.07 },
  { limit: 600_000_000 },
  { limit: 800_000_000, damping: 0.5, scale: 450, cap: 0.4, rate: 0.06 },
  { limit: 800_000_000, damping: 0.7, scale: 500, cap: 0.3, rate: 0.07 },
  { limit: 800_000_000, damping: 0.85, scale: 700, cap: 0.35, rate: 0.07, perturb: 0.2, stall: 25 },
];
for (let phase = 0; phase < trajectories.length && remainingWork > 0; phase++) {
  const pending = records.filter(record => !record.result.solved);
  for (let index = 0; index < pending.length && remainingWork > 0; index++) {
    const record = pending[index];
    const { puzzle } = record;
    const allowance = Math.min(trajectories[phase].limit, Math.floor(remainingWork / (pending.length - index)));
    const belief = beliefSolve(puzzle, makeLine, propagate, allowance, true, trajectories[phase]);
    record.spent += belief.work;
    remainingWork = Math.max(0, remainingWork - belief.work);
    if (belief.solved || belief.violations < (record.result.violations ?? Infinity)) record.result = { ...belief, nodes: belief.iterations, known: belief.grid.length, phase };
    if (!belief.solved && belief.violations <= 16 && remainingWork > 0) {
      const corrected = repair(puzzle, belief, solve, Math.min(50_000_000, Math.floor(remainingWork / (4 * (pending.length - index)))));
      record.spent += corrected.work * 4;
      remainingWork = Math.max(0, remainingWork - corrected.work * 4);
      if (corrected.solved) record.result = { ...corrected, phase };
    }
  }
}
for (const record of records) {
  const { puzzle } = record;
  if (record.result.solved || puzzle.width > 50 || puzzle.height > 50 || remainingWork <= 400_000_000) continue;
  const retried = solve(puzzle, Math.min(200_000_000, Math.floor(remainingWork / 4)));
  record.spent += retried.work * 4;
  remainingWork = Math.max(0, remainingWork - retried.work * 4);
  if (retried.solved) record.result = { ...retried, phase: 'exact-retry' };
}
for (const { puzzle, result, spent } of records) {
  const rows = [];
  for (let row = 0; row < puzzle.height; row++) {
    let text = '';
    for (let column = 0; column < puzzle.width; column++) text += result.grid[row * puzzle.width + column] === 1 ? '#' : '.';
    rows.push(text);
  }
  mkdirSync(`${outputDirectory}/${puzzle.id}`, { recursive: true });
  writeFileSync(`${outputDirectory}/${puzzle.id}/solution.txt`, rows.join('\n') + '\n');
  console.error(`${puzzle.id} ${puzzle.width}x${puzzle.height} solved=${result.solved} work=${spent} nodes=${result.nodes} known=${result.known} phase=${result.phase ?? 'exact'} remaining=${remainingWork}`);
}
