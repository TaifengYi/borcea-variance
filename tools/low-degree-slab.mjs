import { writeFileSync } from 'node:fs';

// Each row controls all larger product lower bounds. The search index only
// chooses a witness. Soundness checks its actual product endpoint in Lean.
const DEN = 65536;
const scale = 1_000_000_000;
const up = x => Math.ceil((x + 2e-8) * scale);
const keys = new Set();
for (let i=1; i<=256; i++) keys.add(i*256);
for (let i=476; i<=511; i++) keys.add(i*128);
for (let k=1; k<=16; k++) keys.add(DEN - 2**(16-k));
const values = [...keys].sort((a,b)=>a-b);
const source = ['import Borcea.Sextic1710Slab', '', 'namespace Borcea.VarianceScan', '',
  'private def row (m x a b p e : ℕ) : SlabRow :=',
  '  ⟨(m:ℚ)/65536,(x:ℚ)/65536,(a:ℚ)/1000000000,(b:ℚ)/1000000000,',
  '    (p:ℚ)/1000000000,(e:ℚ)/1000000000⟩', '', 'private def slabs : Array SlabRow := #['];
for (let j=0; j<values.length; j++) {
  const key = values[j];
  const mass = key / DEN;
  const logInv = mass === 1 ? 0 : up(-Math.log(mass));
  let left=1, right=30;
  for(let step=0; step<60; step++) {
    const mid=(left+right)/2;
    if(mid-1-Math.log(mid) > (11/7)*logInv/scale+2e-7) right=mid;
    else left=mid;
  }
  const x = Math.max(1.0625*DEN, Math.ceil(right*DEN)+1);
  const xr=x/DEN;
  const logX=up(Math.log(xr));
  const power=up(xr**(14/11));
  const delta=xr-1-logX/scale;
  const gain=(11/7)*(logInv/scale)*(power/scale-1-(14/11)*(xr-1))/delta;
  const excess=logInv===0 ? 0 : up(gain);
  source.push(`  row ${key} ${x} ${logX} ${logInv} ${power} ${excess}${j+1===values.length ? ']' : ','}`);
}
// A binary comparison tree returns the largest tabulated mass index below k.
// Its result is separately checked before any bound can be used.
function search(lo, hi) {
  if (lo === hi) return String(lo);
  const mid = Math.ceil((lo+hi)/2);
  return `(if k<${values[mid]} then ${search(lo,mid-1)} else ${search(mid,hi)})`;
}
source.push('', `private def pick (k : ℕ) : ℕ := ${search(0,values.length-1)}`, '',
  'set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
  'private theorem all_valid : ∀ i : Fin slabs.size, (slabs[i]).valid=true := by decide +kernel', '',
  '/-- Upper quadratic cap after applying the certified lower bound on the ordinary product. -/',
  'def slabCap (n : ℕ) (M U0 : ℚ) : ℚ :=',
  '  let i := pick ⌊65536*M⌋₊',
  '  if h : i<slabs.size then',
  '    let r := slabs[i]',
  '    if r.mass≤M then min U0 (1+r.excess/n) else U0',
  '  else U0', '',
  'theorem slabCap_sound {n : ℕ} (hn : 0<n) (z : Fin n → ℂ) {M U0 : ℚ}',
  '    (hmass : (M:ℝ) ≤ ∏ j, ‖z j‖) (hm : ∑ j, ‖z j‖^(11/7:ℝ)≤n)',
  '    (hU : (∑ j, ‖z j‖^2)/(n:ℝ) ≤ (U0:ℝ)) :',
  '    (∑ j, ‖z j‖^2)/(n:ℝ) ≤ (slabCap n M U0:ℝ) := by',
  '  dsimp only [slabCap]',
  '  split_ifs with hi hM',
  '  · push_cast',
  '    apply le_min hU',
  '    let i : Fin slabs.size := ⟨_,hi⟩',
  '    have hmass\' : ((slabs[i]).mass:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM',
  '    exact SlabRow.sound (all_valid i) hn z (hmass\'.trans hmass) hm',
  '  · exact hU', '  · exact hU', '', 'end Borcea.VarianceScan', '');
writeFileSync('Borcea/Sextic1710SlabData.lean', source.join('\n'));