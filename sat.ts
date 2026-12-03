import { readFileSync } from 'node:fs';

const wasmModule = new WebAssembly.Module(readFileSync(new URL('./search.wasm', import.meta.url)));
const wasmInstance = new WebAssembly.Instance(wasmModule, {});

export function runWasm(search) {
  let literalCount = 0;
  for (const clause of search.clauses) literalCount += clause.length;
  const theory = search.theory ?? [];
  const pointer = wasmInstance.exports.prepare(search.variables, search.clauses.length, literalCount, search.limit, theory.length);
  if (!pointer) return false;
  const input = new Int32Array(wasmInstance.exports.memory.buffer, pointer, search.variables + 1 + search.clauses.length + literalCount + theory.length);
  for (let variable = 1; variable <= search.variables; variable++) {
    const score = Math.max(1, Math.round(search.initialActivities[variable] * 1000));
    input[variable] = search.initialPhases[variable] >= 0 ? score : -score;
  }
  let offset = search.variables + 1 + search.clauses.length;
  for (let index = 0; index < search.clauses.length; index++) {
    const clause = search.clauses[index];
    input[search.variables + 1 + index] = clause.length;
    input.set(clause, offset);
    offset += clause.length;
  }
  input.set(theory, offset);
  const solved = wasmInstance.exports.solve() === 1;
  const statistics = new Int32Array(wasmInstance.exports.memory.buffer, wasmInstance.exports.statistics(), 4);
  search.work = statistics[0];
  search.conflicts = statistics[1];
  search.finalClauses = statistics[2];
  search.finalLiterals = statistics[3];
  search.values = new Int8Array(wasmInstance.exports.memory.buffer, wasmInstance.exports.assignment(), search.variables + 1);
  return solved;
}

export class ClauseSearch {
  constructor(limit) {
    this.limit = limit;
    this.work = 0;
    this.variables = 0;
    this.clauses = [];
    this.initialPhases = [0];
    this.initialActivities = [0];
    this.units = [];
    this.trail = [];
    this.boundaries = [];
    this.head = 0;
    this.increment = 1;
    this.conflicts = 0;
    this.restartAt = 100;
    this.restartLength = 100;
    this.restartIndex = 1;
  }

  variable(phase = 1, activity = 0) {
    this.variables++;
    this.initialPhases.push(phase);
    this.initialActivities.push(activity);
    return this.variables;
  }

  clause(literals) {
    const index = this.clauses.length;
    this.clauses.push(Int32Array.from(literals));
    return index;
  }

  code(literal) {
    return literal > 0 ? literal * 2 : -literal * 2 + 1;
  }

  truth(literal) {
    return literal > 0 ? this.values[literal] : -this.values[-literal];
  }

  better(left, right) {
    return this.activities[left] > this.activities[right] || this.activities[left] === this.activities[right] && left < right;
  }

  swap(left, right) {
    const saved = this.heap[left];
    this.heap[left] = this.heap[right];
    this.heap[right] = saved;
    this.positions[this.heap[left]] = left;
    this.positions[saved] = right;
  }

  rise(position) {
    while (position > 0) {
      const parent = (position - 1) >> 1;
      if (!this.better(this.heap[position], this.heap[parent])) break;
      this.swap(position, parent);
      position = parent;
    }
  }

  insert(variable) {
    if (this.positions[variable] >= 0) return;
    this.positions[variable] = this.heap.length;
    this.heap.push(variable);
    this.rise(this.heap.length - 1);
  }

  decision() {
    while (this.heap.length) {
      const variable = this.heap[0];
      const last = this.heap.pop();
      this.positions[variable] = -1;
      if (this.heap.length) {
        this.heap[0] = last;
        this.positions[last] = 0;
        let position = 0;
        while (position * 2 + 1 < this.heap.length) {
          let child = position * 2 + 1;
          if (child + 1 < this.heap.length && this.better(this.heap[child + 1], this.heap[child])) child++;
          if (!this.better(this.heap[child], this.heap[position])) break;
          this.swap(position, child);
          position = child;
        }
      }
      if (!this.values[variable]) return variable;
    }
    return 0;
  }

  bump(variable) {
    this.activities[variable] += this.increment;
    if (this.positions[variable] >= 0) this.rise(this.positions[variable]);
  }

  enqueue(literal, reason) {
    const variable = Math.abs(literal);
    const value = literal > 0 ? 1 : -1;
    if (this.values[variable]) return this.values[variable] === value;
    this.values[variable] = value;
    this.levels[variable] = this.boundaries.length;
    this.reasons[variable] = reason;
    this.phases[variable] = value;
    this.trail.push(literal);
    return true;
  }

  watch(index) {
    const clause = this.clauses[index];
    if (clause.length === 1) this.units.push(index);
    else {
      this.watches[this.code(clause[0])].push(index);
      this.watches[this.code(clause[1])].push(index);
    }
  }

  propagate() {
    while (this.head < this.trail.length) {
      const falseLiteral = -this.trail[this.head++];
      const watched = this.watches[this.code(falseLiteral)];
      let offset = 0;
      while (offset < watched.length) {
        if (++this.work > this.limit) return -2;
        const index = watched[offset];
        const clause = this.clauses[index];
        if (clause[0] === falseLiteral) {
          clause[0] = clause[1];
          clause[1] = falseLiteral;
        }
        if (this.truth(clause[0]) === 1) {
          offset++;
          continue;
        }
        let replacement = -1;
        for (let position = 2; position < clause.length; position++) {
          this.work++;
          if (this.truth(clause[position]) !== -1) {
            replacement = position;
            break;
          }
        }
        if (replacement >= 0) {
          const literal = clause[replacement];
          clause[replacement] = falseLiteral;
          clause[1] = literal;
          watched[offset] = watched[watched.length - 1];
          watched.pop();
          this.watches[this.code(literal)].push(index);
          continue;
        }
        if (!this.enqueue(clause[0], index)) return index;
        offset++;
      }
    }
    return -1;
  }

  backtrack(level) {
    if (this.boundaries.length <= level) return;
    const start = this.boundaries[level];
    for (let position = this.trail.length - 1; position >= start; position--) {
      const variable = Math.abs(this.trail[position]);
      this.values[variable] = 0;
      this.reasons[variable] = -1;
      this.insert(variable);
    }
    this.trail.length = start;
    this.head = Math.min(this.head, start);
    this.boundaries.length = level;
  }

  learn(index) {
    const learned = [0];
    const touched = [];
    let pending = 0;
    let resolved = 0;
    let cursor = this.trail.length - 1;
    do {
      const clause = this.clauses[index];
      for (const literal of clause) {
        this.work++;
        const variable = Math.abs(literal);
        if (variable === Math.abs(resolved) || this.seen[variable] || !this.levels[variable]) continue;
        this.seen[variable] = 1;
        touched.push(variable);
        this.bump(variable);
        if (this.levels[variable] === this.boundaries.length) pending++;
        else learned.push(literal);
      }
      while (!this.seen[Math.abs(this.trail[cursor])]) cursor--;
      resolved = this.trail[cursor--];
      this.seen[Math.abs(resolved)] = 0;
      pending--;
      index = this.reasons[Math.abs(resolved)];
    } while (pending > 0);
    learned[0] = -resolved;
    let write = 1;
    for (let position = 1; position < learned.length; position++) {
      const variable = Math.abs(learned[position]);
      const reason = this.reasons[variable];
      let redundant = reason >= 0;
      if (redundant) {
        for (const literal of this.clauses[reason]) {
          const dependency = Math.abs(literal);
          if (dependency !== variable && this.levels[dependency] && !this.seen[dependency]) {
            redundant = false;
            break;
          }
        }
      }
      if (!redundant) learned[write++] = learned[position];
    }
    learned.length = write;
    let level = 0;
    let highest = 1;
    for (let position = 1; position < learned.length; position++) {
      const current = this.levels[Math.abs(learned[position])];
      if (current > level) {
        level = current;
        highest = position;
      }
    }
    if (learned.length > 1) {
      const saved = learned[1];
      learned[1] = learned[highest];
      learned[highest] = saved;
    }
    for (const variable of touched) this.seen[variable] = 0;
    return { learned, level };
  }

  run() {
    this.values = new Int8Array(this.variables + 1);
    this.phases = Int8Array.from(this.initialPhases);
    this.activities = Float64Array.from(this.initialActivities);
    this.levels = new Int32Array(this.variables + 1);
    this.reasons = new Int32Array(this.variables + 1).fill(-1);
    this.seen = new Uint8Array(this.variables + 1);
    this.positions = new Int32Array(this.variables + 1).fill(-1);
    this.heap = [];
    this.watches = Array.from({ length: (this.variables + 1) * 2 + 2 }, () => []);
    for (let variable = 1; variable <= this.variables; variable++) this.insert(variable);
    for (let index = 0; index < this.clauses.length; index++) {
      if (!this.clauses[index].length) return false;
      this.watch(index);
    }
    for (const index of this.units) if (!this.enqueue(this.clauses[index][0], index)) return false;
    while (this.work <= this.limit) {
      const conflict = this.propagate();
      if (conflict === -2) return false;
      if (conflict >= 0) {
        if (!this.boundaries.length) return false;
        this.conflicts++;
        const { learned, level } = this.learn(conflict);
        this.backtrack(level);
        const index = this.clause(learned);
        this.watch(index);
        if (!this.enqueue(learned[0], index)) return false;
        this.increment *= 1.05;
        if (this.increment > 1e80) {
          for (let variable = 1; variable <= this.variables; variable++) this.activities[variable] *= 1e-80;
          this.increment *= 1e-80;
        }
        if (this.conflicts >= this.restartAt) {
          this.backtrack(0);
          this.restartIndex++;
          let index = this.restartIndex;
          let power = 1;
          while ((2 ** power) - 1 < index) power++;
          while (index !== (2 ** power) - 1) {
            index -= (2 ** (power - 1)) - 1;
            power--;
            while ((2 ** power) - 1 < index) power++;
          }
          this.restartLength = 64 * 2 ** (power - 1);
          this.restartAt = this.conflicts + this.restartLength;
        }
      } else {
        const variable = this.decision();
        if (!variable) return true;
        this.boundaries.push(this.trail.length);
        this.enqueue(this.phases[variable] > 0 ? variable : -variable, -1);
      }
    }
    return false;
  }
}

export function solveSat(puzzle, makeLine, analyze, propagate, limit, encoding = 'full', hint = null) {
  const { width, height, clues } = puzzle;
  const lines = [];
  for (let row = 0; row < height; row++) lines.push(makeLine(Array.from({ length: width }, (_, column) => row * width + column), clues[row]));
  for (let column = 0; column < width; column++) lines.push(makeLine(Array.from({ length: height }, (_, row) => row * width + column), clues[height + column]));
  const grid = new Uint8Array(width * height);
  const budget = { work: 0, limit: 50_000_000 };
  propagate(lines, grid, width, height, budget);
  const search = new ClauseSearch(limit);
  const cells = new Int32Array(grid.length);
  for (let cell = 0; cell < grid.length; cell++) {
    if (grid[cell]) continue;
    const row = Math.floor(cell / width);
    const column = cell % width;
    const black = lines[row].probabilities[column] * lines[height + column].probabilities[row];
    const white = (1 - lines[row].probabilities[column]) * (1 - lines[height + column].probabilities[row]);
    const probability = hint ? hint[cell] : black / (black + white);
    cells[cell] = search.variable(probability >= 0.5 ? 1 : -1, 1 + Math.abs(probability - 0.5));
  }
  for (let lineIndex = 0; encoding !== 'lazy' && lineIndex < lines.length; lineIndex++) {
    const indices = lines[lineIndex].indices;
    const clue = clues[lineIndex];
    const line = makeLine(indices, clue);
    analyze(line, grid.slice(), budget);
    const coverage = Array.from({ length: indices.length }, () => []);
    const blocks = [];
    let state = 0;
    for (let blockIndex = 0; blockIndex < clue.length; blockIndex++) {
      const options = [];
      for (let start = 0; start < indices.length; start++) {
        if (grid[indices[start]] === 2 || !line.forward[start * line.states + state] || !line.backward[(start + 1) * line.states + state + 1]) continue;
        const variable = search.variable(1, 2);
        const prefix = search.variable();
        options.push({ start, variable, prefix });
        for (let position = start; position < start + clue[blockIndex]; position++) {
          coverage[position].push(variable);
          if (cells[indices[position]]) search.clause([-variable, cells[indices[position]]]);
        }
        for (const position of [start - 1, start + clue[blockIndex]]) {
          if (position >= 0 && position < indices.length && cells[indices[position]]) search.clause([-variable, -cells[indices[position]]]);
        }
      }
      for (const option of options) search.initialActivities[option.variable] = 2 + 1 / options.length;
      for (let option = 0; option < options.length; option++) {
        const { variable, prefix } = options[option];
        search.clause([-variable, prefix]);
        if (!option) search.clause([-prefix, variable]);
        else {
          const previous = options[option - 1].prefix;
          search.clause([-previous, prefix]);
          search.clause([-prefix, previous, variable]);
          search.clause([-previous, -variable]);
        }
        if (blockIndex) {
          const prior = blocks[blockIndex - 1];
          const cutoff = options[option].start - clue[blockIndex - 1] - 1;
          let compatible = -1;
          for (let candidate = 0; candidate < prior.length; candidate++) if (prior[candidate].start <= cutoff) compatible = candidate;
          search.clause(compatible >= 0 ? [-prefix, prior[compatible].prefix] : [-prefix]);
        }
      }
      search.clause(options.length ? [options[options.length - 1].prefix] : []);
      blocks.push(options);
      state += clue[blockIndex] + 1;
    }
    for (let position = 0; position < indices.length; position++) {
      const cell = indices[position];
      if (grid[cell] === 2) continue;
      search.clause(grid[cell] === 1 ? coverage[position] : [-cells[cell], ...coverage[position]]);
    }
  }
  search.theory = [width, height, ...Array.from(cells, (variable, cell) => variable || -grid[cell])];
  for (const clue of clues) search.theory.push(clue.length, ...clue);
  const solved = runWasm(search);
  if (solved) for (let cell = 0; cell < grid.length; cell++) if (cells[cell]) grid[cell] = search.values[cells[cell]] > 0 ? 1 : 2;
  return { grid, solved, work: search.work, nodes: search.conflicts, known: grid.reduce((sum, value) => sum + Number(value !== 0), 0), variables: search.variables, clauses: search.finalClauses, literals: search.finalLiterals };
}
