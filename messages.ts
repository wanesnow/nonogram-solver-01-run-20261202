import { readFileSync } from 'node:fs';

const module = new WebAssembly.Module(readFileSync(new URL('./messages.wasm', import.meta.url)));
const native = new WebAssembly.Instance(module).exports;

export function prepareMessages(lines, width, height, known) {
  const fixed = new Uint8Array(native.memory.buffer, native.prepare(width, height), known.length);
  fixed.set(known);
  for (let index = 0; index < lines.length; index++) {
    const line = lines[index];
    const pointer = native.configure(index, line.indices.length, line.states);
    new Uint16Array(native.memory.buffer, pointer, 70).set(line.indices);
    new Int16Array(native.memory.buffer, pointer + 140, 71).set(line.empty);
    new Int16Array(native.memory.buffer, pointer + 282, 71).set(line.filled);
  }
  return {
    fixed,
    rowMessages: new Float64Array(native.memory.buffer, native.rows(), known.length),
    columnMessages: new Float64Array(native.memory.buffer, native.columns(), known.length),
    fields: new Float64Array(native.memory.buffer, native.fields(), known.length),
    message: native.message,
  };
}
