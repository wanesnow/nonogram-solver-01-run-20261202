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

function message(line, incoming, outgoing, fixed, fields, damping) {
  const { indices, states, empty, filled, forward, backward } = line;
  const weights = line.probabilities;
  for (let position = 0; position < indices.length; position++) {
    const cell = indices[position];
    const black = incoming[cell] * fields[cell];
    const white = (1 - incoming[cell]) * (1 - fields[cell]);
    weights[position] = Math.max(1e-10, Math.min(1 - 1e-10, black / (black + white)));
  }
  forward.fill(0);
  backward.fill(0);
  forward[0] = 1;
  for (let position = 0; position < indices.length; position++) {
    const base = position * states;
    const next = base + states;
    const value = fixed[indices[position]];
    const probability = weights[position];
    for (let state = 0; state < states; state++) {
      const paths = forward[base + state];
      if (!paths) continue;
      if (value !== 1 && empty[state] >= 0) forward[next + empty[state]] += paths * (1 - probability);
      if (value !== 2 && filled[state] >= 0) forward[next + filled[state]] += paths * probability;
    }
    let total = 0;
    for (let state = 0; state < states; state++) total += forward[next + state];
    if (!total) return Infinity;
    for (let state = 0; state < states; state++) forward[next + state] /= total;
  }
  backward[indices.length * states + states - 1] = 1;
  for (let position = indices.length - 1; position >= 0; position--) {
    const base = position * states;
    const next = base + states;
    const value = fixed[indices[position]];
    const probability = weights[position];
    let total = 0;
    for (let state = 0; state < states; state++) {
      const black = value !== 2 && filled[state] >= 0 ? backward[next + filled[state]] * probability : 0;
      const white = value !== 1 && empty[state] >= 0 ? backward[next + empty[state]] * (1 - probability) : 0;
      backward[base + state] = black + white;
      total += black + white;
    }
    if (!total) return Infinity;
    for (let state = 0; state < states; state++) backward[base + state] /= total;
  }
  let change = 0;
  for (let position = 0; position < indices.length; position++) {
    const cell = indices[position];
    if (fixed[cell]) {
      outgoing[cell] = fixed[cell] === 1 ? 1 : 0;
      continue;
    }
    const base = position * states;
    const next = base + states;
    let black = 0;
    let white = 0;
    for (let state = 0; state < states; state++) {
      const paths = forward[base + state];
      if (filled[state] >= 0) black += paths * backward[next + filled[state]];
      if (empty[state] >= 0) white += paths * backward[next + empty[state]];
    }
    if (!(black + white)) return Infinity;
    const probability = black / (black + white);
    const updated = Math.max(1e-10, Math.min(1 - 1e-10, outgoing[cell] + damping * (probability - outgoing[cell])));
    change = Math.max(change, Math.abs(updated - outgoing[cell]));
    outgoing[cell] = updated;
  }
  return change;
}

export function beliefSolve(puzzle, makeLine, propagate, limit, reinforced = false) {
  const { width, height, clues } = puzzle;
  const lines = [];
  for (let row = 0; row < height; row++) lines.push(makeLine(Array.from({ length: width }, (_, column) => row * width + column), clues[row]));
  for (let column = 0; column < width; column++) lines.push(makeLine(Array.from({ length: height }, (_, row) => row * width + column), clues[height + column]));
  const fixed = new Uint8Array(width * height);
  const budget = { work: 0, limit };
  propagate(lines, fixed, width, height, budget);
  const rowMessages = new Float64Array(fixed.length).fill(0.5);
  const columnMessages = new Float64Array(fixed.length).fill(0.5);
  const fields = new Float64Array(fixed.length).fill(0.5);
  let best = fixed.slice();
  let probabilities = new Float64Array(fixed.length).fill(0.5);
  let bestViolations = Infinity;
  let iteration = 0;
  for (; iteration < 500; iteration++) {
    let change = 0;
    for (let index = 0; index < lines.length; index++) {
      const line = lines[index];
      budget.work += line.indices.length * line.states * 7;
      if (budget.work > limit) return { grid: best, solved: false, probabilities, work: budget.work, iterations: iteration, violations: bestViolations };
      change = Math.max(change, message(line, index < height ? columnMessages : rowMessages, index < height ? rowMessages : columnMessages, fixed, fields, 0.3));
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
    }
    if (!violations) return { grid, solved: true, probabilities: current, work: budget.work, iterations: iteration + 1, violations };
    if (reinforced && iteration >= 30) {
      const strength = Math.min(0.35, (iteration - 29) / 700);
      for (let cell = 0; cell < fixed.length; cell++) {
        const probability = Math.max(1e-8, Math.min(1 - 1e-8, current[cell]));
        const odds = Math.pow(probability / (1 - probability), strength);
        const target = odds / (1 + odds);
        fields[cell] += 0.05 * (target - fields[cell]);
      }
    }
    if (!reinforced && change < 1e-10) break;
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
