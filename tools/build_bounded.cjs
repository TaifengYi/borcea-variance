// Compile the pinned upstream proof in small Lake batches. Each completed
// target has an ordinary Lake trace, so an interrupted run can be resumed.
const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const { spawnSync } = require('node:child_process');

const [target = 'BorceaVariance.Main', widthText = '2'] = process.argv.slice(2);
const width = Number(widthText);
if (!Number.isSafeInteger(width) || width < 1 || !/^[\w.]+$/.test(target)) {
  throw new Error('Usage: node tools/build_bounded.cjs MODULE [positive batch size]');
}
const cwd = path.resolve(__dirname, '..');
const pkg = path.join(cwd, '.lake', 'packages', 'borcea_variance');
const outputs = path.join(pkg, '.lake', 'build', 'lib', 'lean');
const pending = new Map();
function visit(name) {
  if (pending.has(name)) return;
  const stem = name.split('.').join(path.sep);
  const src = path.join(pkg, stem + '.lean');
  if (!fs.existsSync(src) || fs.existsSync(path.join(outputs, stem + '.olean'))) return;
  const imports = Array.from(fs.readFileSync(src, 'utf8').matchAll(
    /^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)/gm
  ), match => match[1]);
  pending.set(name, imports);
  imports.forEach(visit);
}
function build(names) {
  const result = spawnSync('lake', ['build', ...names.map(name => '+' + name)], {
    cwd, stdio: 'inherit', windowsHide: true,
  });
  if (result.error) throw result.error;
  if (result.status !== 0) process.exit(result.status ?? 1);
}
if (!fs.existsSync(path.join(pkg, ...target.split('.')) + '.lean')) {
  throw new Error('Target is absent from the pinned upstream source tree: ' + target);
}
visit(target);
while (pending.size > 0) {
  const capacity = Math.max(1, Math.min(width, Math.floor(os.freemem() / (2 ** 30 * 2))));
  const ready = Array.from(pending).filter(([, deps]) => deps.every(dep => !pending.has(dep)))
    .slice(0, capacity).map(([name]) => name);
  if (!ready.length) throw new Error('Unresolved cycle in the upstream import graph');
  console.log(new Date().toISOString(), pending.size, 'remaining;', ready.join(', '));
  build(ready);
  ready.forEach(name => pending.delete(name));
}
// Lake checks timestamps and traces of previously built dependencies as well.
build([target]);
