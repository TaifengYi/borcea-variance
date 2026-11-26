// Factor each supplied mesh certificate into independent kernel reductions.
// The joins use the Boolean bisection equation of the original checker.
import fs from 'node:fs';
import {emitCheckedTree} from './compact-checked-tree.mjs';

for (const number of [90,91,93,96]) {
  const source = fs.readFileSync(`Borcea/SeventeenMesh${number}.lean`, 'utf8');
  const split = source.replace(/def (mesh\d+to\d+(?:High|Low))Tree : Tree := centroidTree%\s*((?:"[^"\r\n]+"\s*)+)set_option maxRecDepth 100000 in\s*set_option maxHeartbeats 0 in\s*theorem \1_accepted :\s*Mesh\.accepts markedRegister \(([^)]+)\) \1 \1Tree (\w+) = true := by decide \+kernel/g,
    (_, label, tree, product, domain) => {
      const tokens = [...tree.matchAll(/"([^"]+)"/g)].flatMap(m => m[1].split(' '));
      const lines = emitCheckedTree({label, tokens, product, radius:3.5, block:22});
      return lines.join('\n').replaceAll('accepts sharedFloor WideLog.register', 'Mesh.accepts markedRegister') +
        `\ntheorem ${label}_accepted : Mesh.accepts markedRegister (${product}) ${label} ${label}Tree ${domain} = true := ${label}Tree_ok`;
    });
  if (split === source || !split.includes('HighTree_ok') || !split.includes('LowTree_ok')) throw Error(`Parsing ${number}`);
  fs.writeFileSync(`Borcea/RangeBridgeMesh${number}.lean`, split.replace('open BorceaVariance CentroidCover FiniteCells', 'open BorceaVariance CentroidCover FiniteCells\n\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0'));
}
