typedef unsigned int Unsigned;
typedef unsigned char Byte;
typedef signed char SignedByte;
typedef unsigned long long Bits;

extern Byte __heap_base;
static Unsigned arena;
static int *input;
static int variables;
static int clause_count;
static int clause_capacity;
static int literal_count;
static int literal_capacity;
static int *offsets;
static int *lengths;
static int *literals;
static int *watches;
static int *next_watch;
static SignedByte *values;
static SignedByte *phases;
static int *levels;
static int *reasons;
static double *activities;
static Byte *seen;
static int *heap;
static int *positions;
static int heap_length;
static int *trail;
static int trail_length;
static int trail_head;
static int *boundaries;
static int depth;
static int *learned;
static int *touched;
static int learned_length;
static int learned_level;
static double increment;
static Unsigned work;
static Unsigned limit;
static int conflicts;
static int restart_index;
static int restart_at;
static int result_data[4];
static int theory_words;
static int width;
static int height;
static int *cell_variables;
static int *variable_cells;
static int *clue_counts;
static int **clues;
static Byte *dirty;
static Byte *forward;
static Byte *backward;
static Bits *forward_low;
static Bits *forward_high;
static Bits *backward_low;
static Bits *backward_high;
static int *empty_edges;
static int *filled_edges;
static int theory_propagate(void);

void *memset(void *destination, int value, Unsigned length) {
  Byte *bytes = destination;
  for (Unsigned index = 0; index < length; index++) bytes[index] = (Byte)value;
  return destination;
}

void *memcpy(void *destination, const void *source, Unsigned length) {
  Byte *target = destination;
  const Byte *original = source;
  for (Unsigned index = 0; index < length; index++) target[index] = original[index];
  return destination;
}

static void *allocate(Unsigned bytes) {
  Unsigned start = (arena + 15) & ~15u;
  Unsigned end = start + bytes;
  Unsigned current = __builtin_wasm_memory_size(0) * 65536;
  if (end > current) {
    Unsigned pages = (end - current + 65535) / 65536;
    if (__builtin_wasm_memory_grow(0, pages) == (Unsigned)-1) return (void *)0;
  }
  arena = end;
  void *pointer = (void *)start;
  memset(pointer, 0, bytes);
  return pointer;
}

static int absolute(int literal) {
  return literal < 0 ? -literal : literal;
}

static int code(int literal) {
  return literal > 0 ? literal * 2 : -literal * 2 + 1;
}

static int truth(int literal) {
  return literal > 0 ? values[literal] : -values[-literal];
}

static int better(int left, int right) {
  return activities[left] > activities[right] || (activities[left] == activities[right] && left < right);
}

static void heap_swap(int left, int right) {
  int saved = heap[left];
  heap[left] = heap[right];
  heap[right] = saved;
  positions[heap[left]] = left;
  positions[saved] = right;
}

static void rise(int position) {
  while (position > 0) {
    int parent = (position - 1) / 2;
    if (!better(heap[position], heap[parent])) break;
    heap_swap(position, parent);
    position = parent;
  }
}

static void insert(int variable) {
  if (positions[variable] >= 0) return;
  positions[variable] = heap_length;
  heap[heap_length++] = variable;
  rise(heap_length - 1);
}

static int decision(void) {
  while (heap_length) {
    int variable = heap[0];
    int last = heap[--heap_length];
    positions[variable] = -1;
    if (heap_length) {
      heap[0] = last;
      positions[last] = 0;
      int position = 0;
      while (position * 2 + 1 < heap_length) {
        int child = position * 2 + 1;
        if (child + 1 < heap_length && better(heap[child + 1], heap[child])) child++;
        if (!better(heap[child], heap[position])) break;
        heap_swap(position, child);
        position = child;
      }
    }
    if (!values[variable]) return variable;
  }
  return 0;
}

static void bump(int variable) {
  activities[variable] += increment;
  if (positions[variable] >= 0) rise(positions[variable]);
}

static int enqueue(int literal, int reason) {
  int variable = absolute(literal);
  int value = literal > 0 ? 1 : -1;
  if (values[variable]) return values[variable] == value;
  values[variable] = value;
  phases[variable] = value;
  levels[variable] = depth;
  reasons[variable] = reason;
  trail[trail_length++] = literal;
  if (theory_words && variable_cells[variable] >= 0) {
    int cell = variable_cells[variable];
    dirty[cell / width] = 1;
    dirty[height + cell % width] = 1;
  }
  return 1;
}

static void watch_clause(int index) {
  if (lengths[index] < 2) return;
  int *clause = literals + offsets[index];
  for (int which = 0; which < 2; which++) {
    int slot = index * 2 + which;
    int bucket = code(clause[which]);
    next_watch[slot] = watches[bucket];
    watches[bucket] = slot;
  }
}

static int propagate_clauses(void) {
  while (trail_head < trail_length) {
    int false_literal = -trail[trail_head++];
    int *link = watches + code(false_literal);
    while (*link >= 0) {
      if (++work > limit) return -2;
      int slot = *link;
      int index = slot / 2;
      int which = slot & 1;
      int *clause = literals + offsets[index];
      int other = clause[1 - which];
      if (truth(other) == 1) {
        link = next_watch + slot;
        continue;
      }
      int replacement = -1;
      for (int position = 2; position < lengths[index]; position++) {
        work++;
        if (truth(clause[position]) != -1) {
          replacement = position;
          break;
        }
      }
      if (replacement >= 0) {
        int literal = clause[replacement];
        clause[replacement] = false_literal;
        clause[which] = literal;
        *link = next_watch[slot];
        int bucket = code(literal);
        next_watch[slot] = watches[bucket];
        watches[bucket] = slot;
        continue;
      }
      if (!enqueue(other, index)) return index;
      link = next_watch + slot;
    }
  }
  return -1;
}

static int propagate(void) {
  while (1) {
    int conflict = propagate_clauses();
    if (conflict != -1) return conflict;
    conflict = theory_propagate();
    if (conflict != -1) return conflict;
    if (trail_head == trail_length) return -1;
  }
}

static void backtrack(int level) {
  if (depth <= level) return;
  int start = boundaries[level];
  for (int position = trail_length - 1; position >= start; position--) {
    int variable = absolute(trail[position]);
    values[variable] = 0;
    reasons[variable] = -1;
    if (theory_words && variable_cells[variable] >= 0) {
      int cell = variable_cells[variable];
      dirty[cell / width] = 1;
      dirty[height + cell % width] = 1;
    }
    insert(variable);
  }
  trail_length = start;
  if (trail_head > start) trail_head = start;
  depth = level;
}

static int cell_at(int line, int position) {
  return line < height ? line * width + position : position * width + line - height;
}

static int cell_value(int cell) {
  int variable = cell_variables[cell];
  if (variable > 0) return values[variable];
  return variable == -1 ? 1 : -1;
}

static int bit_count(Bits low, Bits high) {
  return __builtin_popcountll(low) + __builtin_popcountll(high);
}

static void choose_reason(Bits *low, Bits *high, Bits alternative_low, Bits alternative_high) {
  if (bit_count(alternative_low, alternative_high) < bit_count(*low, *high)) {
    *low = alternative_low;
    *high = alternative_high;
  }
}

static int theory_clause(int line, int length, Bits low, Bits high, int asserted) {
  int count = 0;
  if (asserted) learned[count++] = asserted;
  for (int position = 0; position < length; position++) {
    Bits mask = (Bits)1 << (position < 64 ? position : position - 64);
    if (!(position < 64 ? low & mask : high & mask)) continue;
    int cell = cell_at(line, position);
    int variable = cell_variables[cell];
    if (variable <= 0 || !levels[variable]) continue;
    learned[count++] = values[variable] > 0 ? -variable : variable;
  }
  if (clause_count >= clause_capacity || literal_count + count > literal_capacity) return -2;
  int index = clause_count++;
  offsets[index] = literal_count;
  lengths[index] = count;
  memcpy(literals + literal_count, learned, count * sizeof(int));
  literal_count += count;
  watch_clause(index);
  if (!asserted || !enqueue(asserted, index)) return index;
  return -1;
}

static int solve_line(int line) {
  int length = line < height ? width : height;
  int final = 0;
  for (int state = 0; state < 72; state++) {
    empty_edges[state] = -1;
    filled_edges[state] = -1;
  }
  empty_edges[0] = 0;
  for (int block = 0; block < clue_counts[line]; block++) {
    filled_edges[final] = final + 1;
    for (int offset = 0; offset < clues[line][block]; offset++) {
      final++;
      if (offset + 1 < clues[line][block]) filled_edges[final] = final + 1;
    }
    if (block + 1 < clue_counts[line]) {
      empty_edges[final] = final + 1;
      final++;
      empty_edges[final] = final;
    }
  }
  empty_edges[final] = final;
  int states = final + 1;
  work += length * states * 3;
  if (work > limit) return -2;
  int total = (length + 1) * states;
  memset(forward, 0, total);
  memset(backward, 0, total);
  memset(forward_low, 0, total * sizeof(Bits));
  memset(forward_high, 0, total * sizeof(Bits));
  memset(backward_low, 0, total * sizeof(Bits));
  memset(backward_high, 0, total * sizeof(Bits));
  forward[0] = 1;
  for (int position = 0; position < length; position++) {
    int cell = cell_at(line, position);
    int value = cell_value(cell);
    int variable = cell_variables[cell];
    Bits cell_low = variable > 0 && levels[variable] && position < 64 ? (Bits)1 << position : 0;
    Bits cell_high = variable > 0 && levels[variable] && position >= 64 ? (Bits)1 << (position - 64) : 0;
    int base = position * states;
    int next = base + states;
    for (int state = 0; state < states; state++) {
      for (int kind = 0; kind < 2; kind++) {
        int destination = kind ? filled_edges[state] : empty_edges[state];
        if (destination < 0) continue;
        int blocked = kind ? value < 0 : value > 0;
        if (!blocked && forward[base + state]) forward[next + destination] = 1;
        else {
          Bits low = blocked ? cell_low : forward_low[base + state];
          Bits high = blocked ? cell_high : forward_high[base + state];
          if (blocked && !forward[base + state]) choose_reason(&low, &high, forward_low[base + state], forward_high[base + state]);
          forward_low[next + destination] |= low;
          forward_high[next + destination] |= high;
        }
      }
    }
    for (int state = 0; state < states; state++) if (forward[next + state]) {
      forward_low[next + state] = 0;
      forward_high[next + state] = 0;
    }
  }
  if (!forward[length * states + final]) return theory_clause(line, length, forward_low[length * states + final], forward_high[length * states + final], 0);
  backward[length * states + final] = 1;
  for (int position = length - 1; position >= 0; position--) {
    int cell = cell_at(line, position);
    int value = cell_value(cell);
    int variable = cell_variables[cell];
    Bits cell_low = variable > 0 && levels[variable] && position < 64 ? (Bits)1 << position : 0;
    Bits cell_high = variable > 0 && levels[variable] && position >= 64 ? (Bits)1 << (position - 64) : 0;
    int base = position * states;
    int next = base + states;
    for (int state = 0; state < states; state++) {
      for (int kind = 0; kind < 2; kind++) {
        int destination = kind ? filled_edges[state] : empty_edges[state];
        if (destination < 0) continue;
        int blocked = kind ? value < 0 : value > 0;
        if (!blocked && backward[next + destination]) backward[base + state] = 1;
        else {
          Bits low = blocked ? cell_low : backward_low[next + destination];
          Bits high = blocked ? cell_high : backward_high[next + destination];
          if (blocked && !backward[next + destination]) choose_reason(&low, &high, backward_low[next + destination], backward_high[next + destination]);
          backward_low[base + state] |= low;
          backward_high[base + state] |= high;
        }
      }
      if (backward[base + state]) {
        backward_low[base + state] = 0;
        backward_high[base + state] = 0;
      }
    }
  }
  for (int position = 0; position < length; position++) {
    int cell = cell_at(line, position);
    int variable = cell_variables[cell];
    if (variable <= 0 || values[variable]) continue;
    int base = position * states;
    int next = base + states;
    for (int kind = 0; kind < 2; kind++) {
      int possible = 0;
      Bits reason_low = 0;
      Bits reason_high = 0;
      for (int state = 0; state < states; state++) {
        int destination = kind ? filled_edges[state] : empty_edges[state];
        if (destination < 0) continue;
        if (forward[base + state] && backward[next + destination]) {
          possible = 1;
          break;
        }
        Bits low = forward[base + state] ? backward_low[next + destination] : forward_low[base + state];
        Bits high = forward[base + state] ? backward_high[next + destination] : forward_high[base + state];
        if (!forward[base + state] && !backward[next + destination]) choose_reason(&low, &high, backward_low[next + destination], backward_high[next + destination]);
        reason_low |= low;
        reason_high |= high;
      }
      if (!possible) {
        int conflict = theory_clause(line, length, reason_low, reason_high, kind ? -variable : variable);
        if (conflict != -1) return conflict;
        break;
      }
    }
  }
  return -1;
}

static int theory_propagate(void) {
  if (!theory_words) return -1;
  for (int line = 0; line < width + height; line++) {
    if (!dirty[line]) continue;
    dirty[line] = 0;
    int conflict = solve_line(line);
    if (conflict != -1) return conflict;
  }
  return -1;
}

static void learn(int index) {
  learned_length = 1;
  int touched_length = 0;
  int pending = 0;
  int resolved = 0;
  int cursor = trail_length - 1;
  do {
    int *clause = literals + offsets[index];
    for (int position = 0; position < lengths[index]; position++) {
      work++;
      int literal = clause[position];
      int variable = absolute(literal);
      if (variable == absolute(resolved) || seen[variable] || !levels[variable]) continue;
      seen[variable] = 1;
      touched[touched_length++] = variable;
      bump(variable);
      if (levels[variable] == depth) pending++;
      else learned[learned_length++] = literal;
    }
    while (!seen[absolute(trail[cursor])]) cursor--;
    resolved = trail[cursor--];
    seen[absolute(resolved)] = 0;
    pending--;
    index = reasons[absolute(resolved)];
  } while (pending > 0);
  learned[0] = -resolved;
  int write = 1;
  for (int position = 1; position < learned_length; position++) {
    int variable = absolute(learned[position]);
    int reason = reasons[variable];
    int redundant = reason >= 0;
    if (redundant) {
      int *clause = literals + offsets[reason];
      for (int dependency_index = 0; dependency_index < lengths[reason]; dependency_index++) {
        int dependency = absolute(clause[dependency_index]);
        if (dependency != variable && levels[dependency] && !seen[dependency]) {
          redundant = 0;
          break;
        }
      }
    }
    if (!redundant) learned[write++] = learned[position];
  }
  learned_length = write;
  learned_level = 0;
  int highest = 1;
  for (int position = 1; position < learned_length; position++) {
    int level = levels[absolute(learned[position])];
    if (level > learned_level) {
      learned_level = level;
      highest = position;
    }
  }
  if (learned_length > 1) {
    int saved = learned[1];
    learned[1] = learned[highest];
    learned[highest] = saved;
  }
  for (int position = 0; position < touched_length; position++) seen[touched[position]] = 0;
}

static int restart_unit(int position) {
  int power = 1;
  while ((1 << power) - 1 < position) power++;
  if (position == (1 << power) - 1) return 1 << (power - 1);
  return restart_unit(position - (1 << (power - 1)) + 1);
}

__attribute__((export_name("prepare")))
Unsigned prepare(int variable_count, int initial_clauses, int initial_literals, int work_limit, int extra_words) {
  arena = (Unsigned)&__heap_base;
  variables = variable_count;
  clause_count = initial_clauses;
  literal_count = initial_literals;
  limit = (Unsigned)work_limit;
  work = 0;
  conflicts = 0;
  heap_length = 0;
  trail_length = 0;
  trail_head = 0;
  depth = 0;
  increment = 1;
  restart_index = 1;
  restart_at = 100;
  theory_words = extra_words;
  input = allocate((variables + 1 + clause_count + literal_count + extra_words) * sizeof(int));
  return (Unsigned)input;
}

__attribute__((export_name("solve")))
int solve(void) {
  clause_capacity = clause_count + 250000;
  literal_capacity = literal_count + 8000000;
  offsets = allocate(clause_capacity * sizeof(int));
  lengths = allocate(clause_capacity * sizeof(int));
  literals = allocate(literal_capacity * sizeof(int));
  watches = allocate((variables * 2 + 4) * sizeof(int));
  next_watch = allocate(clause_capacity * 2 * sizeof(int));
  values = allocate(variables + 1);
  phases = allocate(variables + 1);
  levels = allocate((variables + 1) * sizeof(int));
  reasons = allocate((variables + 1) * sizeof(int));
  activities = allocate((variables + 1) * sizeof(double));
  seen = allocate(variables + 1);
  heap = allocate((variables + 1) * sizeof(int));
  positions = allocate((variables + 1) * sizeof(int));
  trail = allocate((variables + 1) * sizeof(int));
  boundaries = allocate((variables + 1) * sizeof(int));
  learned = allocate((variables + 1) * sizeof(int));
  touched = allocate((variables + 1) * sizeof(int));
  if (!touched) return 0;
  if (theory_words) {
    int *data = input + variables + 1 + clause_count + literal_count;
    width = *data++;
    height = *data++;
    cell_variables = data;
    data += width * height;
    variable_cells = allocate((variables + 1) * sizeof(int));
    for (int variable = 0; variable <= variables; variable++) variable_cells[variable] = -1;
    for (int cell = 0; cell < width * height; cell++) if (cell_variables[cell] > 0) variable_cells[cell_variables[cell]] = cell;
    clue_counts = allocate((width + height) * sizeof(int));
    clues = allocate((width + height) * sizeof(int *));
    dirty = allocate(width + height);
    for (int line = 0; line < width + height; line++) {
      clue_counts[line] = *data++;
      clues[line] = data;
      data += clue_counts[line];
      dirty[line] = 1;
    }
    forward = allocate(72 * 72);
    backward = allocate(72 * 72);
    forward_low = allocate(72 * 72 * sizeof(Bits));
    forward_high = allocate(72 * 72 * sizeof(Bits));
    backward_low = allocate(72 * 72 * sizeof(Bits));
    backward_high = allocate(72 * 72 * sizeof(Bits));
    empty_edges = allocate(72 * sizeof(int));
    filled_edges = allocate(72 * sizeof(int));
    if (!filled_edges) return 0;
  }
  for (int bucket = 0; bucket < variables * 2 + 4; bucket++) watches[bucket] = -1;
  for (int variable = 1; variable <= variables; variable++) {
    reasons[variable] = -1;
    positions[variable] = -1;
    phases[variable] = input[variable] >= 0 ? 1 : -1;
    activities[variable] = (double)absolute(input[variable]) / 1000;
    insert(variable);
  }
  int *input_lengths = input + variables + 1;
  int *input_literals = input_lengths + clause_count;
  memcpy(literals, input_literals, literal_count * sizeof(int));
  int offset = 0;
  for (int index = 0; index < clause_count; index++) {
    offsets[index] = offset;
    lengths[index] = input_lengths[index];
    offset += lengths[index];
    if (!lengths[index]) return 0;
    watch_clause(index);
  }
  for (int index = 0; index < clause_count; index++) {
    if (lengths[index] == 1 && !enqueue(literals[offsets[index]], index)) return 0;
  }
  while (work <= limit) {
    int conflict = propagate();
    if (conflict == -2) return 0;
    if (conflict >= 0) {
      if (!depth) return 0;
      conflicts++;
      learn(conflict);
      backtrack(learned_level);
      if (clause_count >= clause_capacity || literal_count + learned_length > literal_capacity) return 0;
      int index = clause_count++;
      offsets[index] = literal_count;
      lengths[index] = learned_length;
      memcpy(literals + literal_count, learned, learned_length * sizeof(int));
      literal_count += learned_length;
      watch_clause(index);
      if (!enqueue(learned[0], index)) return 0;
      increment *= 1.05;
      if (increment > 1e80) {
        for (int variable = 1; variable <= variables; variable++) activities[variable] *= 1e-80;
        increment *= 1e-80;
      }
      if (conflicts >= restart_at) {
        backtrack(0);
        restart_index++;
        restart_at = conflicts + 64 * restart_unit(restart_index);
      }
    } else {
      int variable = decision();
      if (!variable) return 1;
      boundaries[depth++] = trail_length;
      enqueue(phases[variable] > 0 ? variable : -variable, -1);
    }
  }
  return 0;
}

__attribute__((export_name("assignment")))
Unsigned assignment(void) {
  return (Unsigned)values;
}

__attribute__((export_name("statistics")))
Unsigned statistics(void) {
  result_data[0] = (int)work;
  result_data[1] = conflicts;
  result_data[2] = clause_count;
  result_data[3] = literal_count;
  return (Unsigned)result_data;
}
