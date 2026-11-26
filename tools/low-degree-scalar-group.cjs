// Co-locate several independent tile proofs so that the large physical import
// state is loaded once per group. Each tile still has its own kernel reduction.
const fs = require('node:fs');
const path = require('node:path');
const root = process.argv[2];
const maxLeaves = Number(process.argv[3] ?? 1600);
if (!root || !Number.isInteger(maxLeaves) || maxLeaves < 256) {
  throw new Error('Supply the certificate directory and an integer leaf budget ≥ 256');
}
const source = n => path.join(root, n + '.lean');
const name = path.basename(root);
const packedTables = process.argv.includes('--packed-tables');
const entries = fs.readdirSync(root).filter(n => /^Block\d+\.lean$/.test(n)).sort();
const importName = n => 'import Borcea.' + name + '.' + n;
if (packedTables) {
  const parts = fs.readdirSync(root).filter(n => /^(Energy|Log|Power)\d+\.lean$/.test(n)).sort();
  const dependencies = new Set(), pieces = [];
  const namespace = 'Borcea.LowDegreeCover.' + name;
  for (const file of [...parts, 'EnergyLookup.lean', 'LogLookup.lean', 'PowerLookup.lean', 'Tables.lean']) {
    const text = fs.readFileSync(path.join(root, file), 'utf8');
    for (const line of text.match(/^import [^\r\n]+/gm) ?? []) {
      if (!line.startsWith('import Borcea.' + name + '.')) dependencies.add(line);
    }
    const start = text.indexOf('\ndef '), finish = text.lastIndexOf('\nend ' + namespace);
    if (start < 0 || finish < start) throw new Error('Missing table declarations in ' + file);
    pieces.push(text.slice(start + 1, finish));
  }
  const header = [...dependencies].join('\n') + '\n\nnamespace ' + namespace +
    '\n\nopen FiniteCells\n\nset_option maxRecDepth 16000\nset_option maxHeartbeats 0\n\n';
  fs.writeFileSync(source('PackedTables'), header + pieces.join('\n') + '\nend ' + namespace + '\n');
}
const imports = [], inside = [];
let group = 0, leaves = 0, header = '', end = '';
function flush() {
  if (!inside.length) return;
  const part = 'Group' + String(group++).padStart(3,'0');
  fs.writeFileSync(source(part), header + inside.join('\n') + end);
  imports.push(importName(part));
  inside.length = 0;
  leaves = 0;
}
for (const entry of entries) {
  const src = fs.readFileSync(path.join(root, entry), 'utf8');
  const index = Number(entry.slice(5,-5));
  const start = src.indexOf('private def tree : Tree');
  const finish = src.lastIndexOf('\nend ');
  if (start < 0 || finish < start) throw new Error('Missing tree in ' + entry);
  const body = src.slice(start,finish);
  const tree = body.slice(0,body.indexOf('theorem tile'));
  const count = [...tree.matchAll(/(?<=[" ])\d+(?=[" ])/g)].length;
  if (count + leaves > maxLeaves) flush();
  header = src.slice(0,start);
  if (packedTables) header = header.replace(importName('Tables'), importName('PackedTables'));
  end = src.slice(finish);
  inside.push(body.replaceAll(/\btree\b/g, 'tree' + index));
  leaves += count;
}
flush();
const complete = fs.readFileSync(source('Complete'),'utf8').replace(/^(import [^\n]+\n)+/, imports.join('\n')+'\n');
fs.writeFileSync(source('CompleteGrouped'), complete);
console.log('Packed '+entries.length+' independently checked subtrees into '+group+' modules');
