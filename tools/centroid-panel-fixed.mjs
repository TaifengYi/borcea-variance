// Export optional quadrature hints and replay them with the verified fixed-point checker.
// Run in Formalization: node tools/centroid-panel-fixed.mjs prepare|emit DEGREE.
// Between commands run `lake env lean .lake/PanelHintsDEGREE.lean` and save its stdout
// to .lake/PanelHintsDEGREE.log. `prepare-exact` also chooses and prechecks the masks
// in Lean's evaluator. All exported hints are rechecked in the proof kernel.
import fs from 'node:fs';

const [mode, degree] = process.argv.slice(2);
if (!['prepare', 'prepare-exact', 'prepare-grid', 'emit', 'emit-grid'].includes(mode) || !/^\d+$/.test(degree ?? '')) {
  throw new Error('Expected prepare|emit DEGREE');
}
const original = fs.readFileSync(`Borcea/RangeBridgeBoxes${degree}.lean`, 'utf8').replaceAll('\r', '');
const grid = mode.endsWith('-grid');
const kind = grid ? 'Grid' : 'Fixed';
const source = original.replace('import Borcea.RangeBridgeBank', `import Borcea.CentroidPanel${kind}Bank`)
  .replaceAll('.RangeBridge.Band', `.RangeBridge.${kind}Band`);
const pieces = [...source.matchAll(/private def (stage\w+?)Part(\d+) : Bank := fastCoverBank% (\d+)\s+((?:"[\d, ]+"\s*)+)private theorem \w+_ok : \w+\.test \(bankLeaf floors ([\w.]+) \(([^)]+)\) \w+\) = true := by decide \+kernel/g)];
const phases = new Map();
for (const match of pieces) {
  const [,stage,,start,records,reg,P] = match;
  const count = [...records.matchAll(/\d+(?:,\d+){8}/g)].length;
  phases.set(stage, {stage,reg,P, count: Number(start)+count});
}
if (!pieces.length) throw new Error('No arithmetic banks found');
const footer = source.match(/^end [^\n]+/m)[0];
const prefix = source.slice(0, source.indexOf('def bank (P'));

if (mode.startsWith('prepare')) {
  const definitions = prefix.replace(/^private theorem [^\n]+\n/gm, '');
  const emit = [...phases.values()].map(({stage,reg,P,count}) => `
#eval do
  for i in [:${count}] do
    let row := ${stage}Rows.get i
    if row.hint ≥ 2147483648 then
      let b := row.region.val.box
      let H := CriticalCover.curvature (floors (${P}) ${stage}) ${stage} b
      let n := row.hint - 2147483648
      let K : ℚ := ((n%65536:ℕ):ℚ)/65536
      let N := 4*2^(n/33554432)
      let v := Int.floor (H*4096)
      let mut words : Array String := #[]
      for j in [:${stage}.hi+1-${stage}.lo] do
        let m := ${stage}.lo+j
        let bits := Panel.Fixed.chooseMask m N b H K
        if !(Panel.Fixed.score m N bits b (min (${P}) (2*b.ah)) H K < 1) then
          throw <| IO.userError s!"fixed approximation failed at ${stage} row {i} degree {m+1}"
        words := words.push (toString bits)
      IO.println s!"panel ${stage} {i} {v} {String.intercalate "," words.toList}"
`).join('');
  const gridFields = ['quadraticLinear','quadraticSquare','linear','distance','betaWeight','linearWeight','retainedWeight'];
  const script = grid ? emit.replace(/        let bits :=[\s\S]*?words := words.push \(toString bits\)/g,
    `        let g := SmallGrid.coefficients m N b.sh H b.betaAA K b.ah\n        words := words.push s!"${gridFields.map(f=>`{g.${f}}`).join(':')}"`)
  : mode === 'prepare-exact' ? emit : emit
    .replace(/      let n := row.hint[^\n]*\n      let K[^\n]*\n      let N[^\n]*\n/g, '')
    .replace(/      let mut words[\s\S]*?IO.println s!"panel (stage\w+) [^\n]+/g,
      (_,stage) => `      IO.println s!"panel ${stage} {i} {v}"`);
  fs.writeFileSync(`.lake/Panel${grid?'Grid':''}Hints${degree}.lean`, `${definitions}\n${script}\n${footer}\n`);
} else {
  const logs = fs.readFileSync(`.lake/Panel${grid?'Grid':''}Hints${degree}.log`, 'utf8');
  const witnesses = new Map([...logs.matchAll(/^panel (stage\w+) (\d+) (-?\d+)(?: ([-\d,:]+))?\r?$/gm)]
    .map(([,stage,i,h,words]) => [`${stage}/${i}`, {h,words}]));
  const bounds = new Map([...source.matchAll(/^def (stage\w+) : Band := ⟨(\d+),(\d+),/gm)]
    .map(([,stage,lo,hi]) => [stage,[Number(lo),Number(hi)]]));
  function masksFor(row, h, range) {
    const [hint,al0,ah0,,,sl0,sh0] = row.split(',').map(Number);
    const unit = 2**32, al=al0/unit, ah=ah0/unit, sl=sl0/unit, s=sh0/unit;
    const encoded=hint-2**31, N=4*2**Math.floor(encoded/2**25), K=(encoded%65536)/65536;
    const A=al*al*sl, H=Number(h)/4096;
    const masks=[];
    for (let m=range[0]; m<=range[1]; m++) {
      const e=m-1, beta=Math.min(Math.sqrt(s),(m/e)**(e/2)*s), linear=Math.min(1,(m/e)**e*s);
      let mask=0n;
      for (let j=0;j<N;j++) {
        const u=(j+1)/N, d=Math.max(0,1-ah*u);
        function endpoint(t) {
          const q=1-H*t-A*t*(1-t), l=1-(1-K)*t;
          return [beta*Math.max(0,q)**(e/2),linear*Math.max(0,l)**e,
            s*Math.max(0,(m*q-d*d)/e)**(e/2),s*Math.max(0,(m*l-d)/e)**e];
        }
        const left=endpoint(j/N), right=endpoint(u);
        const values=left.map((x,k)=>(3*j+1)*x+(3*j+2)*right[k]);
        const best=values.indexOf(Math.min(...values));
        mask |= BigInt(best) << BigInt(2*j);
      }
      masks.push(mask.toString());
    }
    return masks.join(',');
  }
  let result = prefix;
  function tree(entries) {
    if (entries.length === 1) return entries[0];
    const k = Math.floor(entries.length/2);
    return `(.join ${tree(entries.slice(0,k))} ${tree(entries.slice(k))})`;
  }
  for (const [full,stage,part,start,records,reg,P] of pieces) {
    const rows = [...records.matchAll(/(\d+)(?:,\d+){8}/g)];
    const pieces = rows.map(([row,code],j) => {
      if (Number(code) < 2147483648) return '.plain';
      const w = witnesses.get(`${stage}/${Number(start)+j}`);
      if (!w) throw new Error(`Missing witness ${stage}/${Number(start)+j}`);
      let entries = w.words ?? masksFor(row,w.h,bounds.get(stage));
      if (grid) {
        const masks = masksFor(row,w.h,bounds.get(stage)).split(',');
        entries = w.words.split(',').map((field,i)=>`⟨${masks[i]},⟨${field.split(':').join(',')}⟩⟩`).join(',');
      }
      return `(.quadrature (${w.h}) #[${entries}])`;
    });
    const partName = `${stage}Part${part}`;
    const rule = grid ? 'verifyGrid_sound' : 'verify_sound';
    const proof = `Panel.Fixed.${rule} floors ${reg} (${P}) ${stage} ${partName} ${tree(pieces)} (by decide +kernel)`;
    result = result.replace(full, full.replace(/by decide \+kernel$/, proof));
  }
  let rest = source.slice(source.indexOf('def bank (P'));
  for (const {stage,reg,P} of phases.values()) {
    if (rest.includes(`private theorem ${stage}_select :`)) continue;
    rest = rest.replace(new RegExp(`private theorem ${stage}_ok :[^\n]+`), `private theorem ${stage}_select : bank (${P}) = ${stage}Rows := by norm_num [bank]
private theorem ${stage}_ok : checks floors ${reg} root bank (${P}) ${stage} ${stage}Tree e.domain = true := by
  apply checks_of
  · decide +kernel
  · rw [${stage}_select]; exact ${stage}Rows_ok
  · rw [${stage}_select]; exact ${stage}Coverage`);
  }
  const stages = [...phases.values()];
  const validity = stages.flatMap(({stage,P},i) => {
    const add = i === 0 ? `${stage}_ok` : `by rw [show (2:ℚ)⁻¹^${stages[i-1].stage.slice(5)} = ${P} by norm_num]; exact ${stage}_ok`;
    return stage === 'stageLow' ? ['by decide +kernel',add] : ['by decide +kernel','by decide +kernel',add];
  });
  rest = rest.replace(/(theorem accepted :[^\n]+? := )⟨[^\n]+/, `$1⟨${validity.join(',')}⟩`);
  fs.writeFileSync(`Borcea/RangeBridge${kind}${degree}.lean`, result+rest);
}
