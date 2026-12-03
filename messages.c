typedef unsigned char Byte;
typedef unsigned short Index;

typedef struct {
  Index indices[70];
  short empty[71];
  short filled[71];
  int length;
  int states;
  double forward[5041];
  double backward[5041];
  double weights[70];
} Line;

static Line lines[140];
static Byte fixed[4900];
static double row_messages[4900];
static double column_messages[4900];
static double fields[4900];
static int height;

__attribute__((export_name("prepare")))
int prepare(int width, int rows) {
  height = rows;
  for (int cell = 0; cell < width * rows; cell++) {
    fixed[cell] = 0;
    row_messages[cell] = 0.5;
    column_messages[cell] = 0.5;
    fields[cell] = 0.5;
  }
  return (int)fixed;
}

__attribute__((export_name("rows")))
int rows(void) { return (int)row_messages; }

__attribute__((export_name("columns")))
int columns(void) { return (int)column_messages; }

__attribute__((export_name("fields")))
int field_pointer(void) { return (int)fields; }

__attribute__((export_name("configure")))
int configure(int index, int length, int states) {
  lines[index].length = length;
  lines[index].states = states;
  return (int)lines[index].indices;
}

static double clamp(double value) {
  if (value < 1e-10) return 1e-10;
  if (value > 1 - 1e-10) return 1 - 1e-10;
  return value;
}

static int lower(int position, int length, int states) {
  int bound = states - 1 - (length - position);
  return bound > 0 ? bound : 0;
}

static int upper(int position, int states) {
  return position < states - 1 ? position : states - 1;
}

__attribute__((export_name("message")))
double message(int index, double damping) {
  Line *line = &lines[index];
  int length = line->length;
  int states = line->states;
  double *incoming = index < height ? column_messages : row_messages;
  double *outgoing = index < height ? row_messages : column_messages;
  for (int position = 0; position < length; position++) {
    int cell = line->indices[position];
    double black = incoming[cell] * fields[cell];
    double white = (1 - incoming[cell]) * (1 - fields[cell]);
    line->weights[position] = clamp(black / (black + white));
  }
  for (int offset = 0; offset < (length + 1) * states; offset++) {
    line->forward[offset] = 0;
    line->backward[offset] = 0;
  }
  line->forward[0] = 1;
  for (int position = 0; position < length; position++) {
    int base = position * states;
    int next = base + states;
    Byte value = fixed[line->indices[position]];
    double probability = line->weights[position];
    for (int state = lower(position, length, states); state <= upper(position, states); state++) {
      double paths = line->forward[base + state];
      if (!paths) continue;
      if (value != 1 && line->empty[state] >= 0) line->forward[next + line->empty[state]] += paths * (1 - probability);
      if (value != 2 && line->filled[state] >= 0) line->forward[next + line->filled[state]] += paths * probability;
    }
    double total = 0;
    for (int state = lower(position + 1, length, states); state <= upper(position + 1, states); state++) total += line->forward[next + state];
    if (!total) return __builtin_inf();
    for (int state = lower(position + 1, length, states); state <= upper(position + 1, states); state++) line->forward[next + state] /= total;
  }
  line->backward[length * states + states - 1] = 1;
  for (int position = length - 1; position >= 0; position--) {
    int base = position * states;
    int next = base + states;
    Byte value = fixed[line->indices[position]];
    double probability = line->weights[position];
    double total = 0;
    for (int state = lower(position, length, states); state <= upper(position, states); state++) {
      double black = value != 2 && line->filled[state] >= 0 ? line->backward[next + line->filled[state]] * probability : 0;
      double white = value != 1 && line->empty[state] >= 0 ? line->backward[next + line->empty[state]] * (1 - probability) : 0;
      line->backward[base + state] = black + white;
      total += black + white;
    }
    if (!total) return __builtin_inf();
    for (int state = lower(position, length, states); state <= upper(position, states); state++) line->backward[base + state] /= total;
  }
  double change = 0;
  for (int position = 0; position < length; position++) {
    int cell = line->indices[position];
    if (fixed[cell]) {
      outgoing[cell] = fixed[cell] == 1 ? 1 : 0;
      continue;
    }
    int base = position * states;
    int next = base + states;
    double black = 0;
    double white = 0;
    for (int state = lower(position, length, states); state <= upper(position, states); state++) {
      double paths = line->forward[base + state];
      if (line->filled[state] >= 0) black += paths * line->backward[next + line->filled[state]];
      if (line->empty[state] >= 0) white += paths * line->backward[next + line->empty[state]];
    }
    if (!(black + white)) return __builtin_inf();
    double probability = black / (black + white);
    double updated = clamp(outgoing[cell] + damping * (probability - outgoing[cell]));
    double difference = updated - outgoing[cell];
    if (difference < 0) difference = -difference;
    if (difference > change) change = difference;
    outgoing[cell] = updated;
  }
  return change;
}
