function matches(grid, indices, clue) {
  let block = 0;
  let run = 0;
  for (const cell of indices) {
    if (grid[cell] === 1) run++;
    else if (run) {
      if (clue[block++] !== run) return false;
      run = 0;
    }
  }
  if (run && clue[block++] !== run) return false;
  return block === clue.length;
}

export function beliefSolve(puzzle, makeLine, propagate, limit, reinforced = false, options = {}) {
  const { width, height, clues } = puzzle;
  const lines = [];
  for (let row = 0; row < height; row++) lines.push(makeLine(Array.from({ length: width }, (_, column) => row * width + column), clues[row]));
  for (let column = 0; column < width; column++) lines.push(makeLine(Array.from({ length: height }, (_, row) => row * width + column), clues[height + column]));
  let fixed = new Uint8Array(width * height);
  const budget = { work: 0, limit };
  const status = propagate(lines, fixed, width, height, budget);
  if (status !== 1) return { grid: fixed, solved: false, probabilities: new Float64Array(fixed.length).fill(0.5), work: budget.work, iterations: 0, violations: Infinity, contradiction: status === 0 };
  const native = prepareMessages(lines, width, height, fixed);
  fixed = native.fixed;
  const { rowMessages, columnMessages, fields } = native;
  const damping = options.damping ?? 0.3;
  let state = 173;
  let best = fixed.slice();
  let probabilities = new Float64Array(fixed.length).fill(0.5);
  let bestViolations = Infinity;
  let iteration = 0;
  let improved = 0;
  let perturbed = 0;
  for (; iteration < 500; iteration++) {
    let change = 0;
    for (let index = 0; index < lines.length; index++) {
      const line = lines[index];
      budget.work += line.indices.length * line.states * 7;
      if (budget.work > limit) return { grid: best, solved: false, probabilities, work: budget.work, iterations: iteration, violations: bestViolations };
      change = Math.max(change, native.message(index, damping));
    }
    const grid = new Uint8Array(fixed.length);
    const current = new Float64Array(fixed.length);
    for (let cell = 0; cell < fixed.length; cell++) {
      if (fixed[cell]) {
        grid[cell] = fixed[cell];
        current[cell] = fixed[cell] === 1 ? 1 : 0;
        continue;
      }
      const black = rowMessages[cell] * columnMessages[cell] * fields[cell];
      const white = (1 - rowMessages[cell]) * (1 - columnMessages[cell]) * (1 - fields[cell]);
      current[cell] = black / (black + white);
      grid[cell] = current[cell] >= 0.5 ? 1 : 2;
    }
    let violations = 0;
    for (let index = 0; index < lines.length; index++) if (!matches(grid, lines[index].indices, clues[index])) violations++;
    if (violations < bestViolations) {
      bestViolations = violations;
      best = grid;
      probabilities = current;
      improved = iteration;
    }
    if (!violations) return { grid, solved: true, probabilities: current, work: budget.work, iterations: iteration + 1, violations };
    if (reinforced && iteration >= 30) {
      const strength = Math.min(options.cap ?? 0.35, (iteration - 29) / (options.scale ?? 700));
      for (let cell = 0; cell < fixed.length; cell++) {
        const probability = Math.max(1e-8, Math.min(1 - 1e-8, current[cell]));
        const odds = Math.pow(probability / (1 - probability), strength);
        const target = odds / (1 + odds);
        fields[cell] += (options.rate ?? 0.05) * (target - fields[cell]);
      }
    }
    if (!reinforced && change < 1e-10) break;
    if (options.perturb && iteration >= 80 && iteration - improved >= (options.stall ?? 40) && iteration - perturbed >= (options.stall ?? 40)) {
      const bad = lines.map((line, index) => !matches(grid, line.indices, clues[index]));
      for (let cell = 0; cell < fixed.length; cell++) {
        if (fixed[cell] || !bad[Math.floor(cell / width)] && !bad[height + cell % width]) continue;
        state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
        fields[cell] = 0.5 + options.perturb * (state / 4294967296 - 0.5);
        rowMessages[cell] = 0.5 + 0.7 * (rowMessages[cell] - 0.5);
        columnMessages[cell] = 0.5 + 0.7 * (columnMessages[cell] - 0.5);
      }
      perturbed = iteration;
    }
  }
  return { grid: best, solved: false, probabilities, work: budget.work, iterations: iteration, violations: bestViolations };
}

export function repair(puzzle, belief, exactSolve, limit) {
  const { width, height, clues } = puzzle;
  const badRows = [];
  const badColumns = [];
  for (let row = 0; row < height; row++) {
    const indices = Array.from({ length: width }, (_, column) => row * width + column);
    if (!matches(belief.grid, indices, clues[row])) badRows.push(row);
  }
  for (let column = 0; column < width; column++) {
    const indices = Array.from({ length: height }, (_, row) => row * width + column);
    if (!matches(belief.grid, indices, clues[height + column])) badColumns.push(column);
  }
  let work = 0;
  let nodes = 0;
  for (const radius of [0, 1, 2, 4, 8]) {
    const initial = belief.grid.slice();
    for (let cell = 0; cell < initial.length; cell++) {
      const row = Math.floor(cell / width);
      const column = cell % width;
      if (badRows.some(bad => Math.abs(row - bad) <= radius) || badColumns.some(bad => Math.abs(column - bad) <= radius)) initial[cell] = 0;
    }
    const result = exactSolve(puzzle, Math.min(40_000_000, limit - work), initial);
    work += result.work;
    nodes += result.nodes;
    if (result.solved) return { ...result, work, nodes, radius };
    if (work >= limit) break;
  }
  return { grid: belief.grid, solved: false, work, nodes };
}
import { prepareMessages } from './messages.ts';
