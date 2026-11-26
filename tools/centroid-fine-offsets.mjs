import {readFileSync, writeFileSync} from 'node:fs';

const denominator = 1048576;
const wide = process.argv.includes('--wide');
const grid = wide ? 256 : 1024;
const namespace = wide ? 'WideLog' : 'SharpLog';
const sourceName = wide ? 'Borcea/CentroidWideLogData.lean' : 'Borcea/SeventeenFineLogData.lean';
const outputName = wide ? 'Borcea/CentroidWideOffsetData.lean' : 'Borcea/SeventeenFineOffsetData.lean';
const source = readFileSync(sourceName, 'utf8');
const witnesses = Array.from(source.matchAll(/⟨(\d+)\/1048576,(\d+)\/1048576,[^\n]+?,(\d+)\/1048576⟩/g),
  match => match.slice(1, 4).map(Number));
if (witnesses.length !== 512) throw new Error('Expected 512 ordinary log support rows.');

let largestTotal = -Infinity;
const rows = witnesses.map(([slope, multiplier, cap], index) => {
  const power = Math.max(0, Math.floor(denominator * (index / grid) ** (11 / 7) - 1e-9));
  const offset = Math.ceil(slope * (index + 1) / grid + multiplier * (1 - power / denominator) + 1e-8);
  largestTotal = Math.max(largestTotal, cap + offset);
  return `  ⟨${power}/${denominator},${largestTotal - cap}/${denominator}⟩` +
    (index + 1 === witnesses.length ? ']' : ',');
});

const result = ['import Mathlib.Data.Rat.Defs', '', 'namespace Borcea.FiniteExclusions.'+namespace, '',
  'set_option maxRecDepth 16000 in', 'def offsetData : Array (ℚ × ℚ) := #[', ...rows, '',
  'end Borcea.FiniteExclusions.'+namespace, ''].join('\n');
if (process.argv.includes('--check')) {
  if (readFileSync(outputName, 'utf8').replaceAll('\r\n', '\n') !== result) throw new Error('Offset table differs.');
} else {
  writeFileSync(outputName, result);
}

