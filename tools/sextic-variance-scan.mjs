import { writeFileSync } from 'node:fs';

// Floating arithmetic only proposes witnesses. VarianceScan.accepts recomputes
// all power inequalities over the rationals, including the final moment cap.
const scale = 2 ** 28;
const caps = [118240, 123717, 128506, 132740, 136528, 139953, 143077, 145950, 148609, 151085, 153402, 155581, 157637, 159584, 161433, 163195, 164878, 166489, 168034];
const extended = process.argv.includes('--extended');
const quartic = process.argv.includes('--quartic');
const middle = process.argv.includes('--middle');
const rows = [
  'import Borcea.Sextic1710Scan',
  '',
  'namespace Borcea.VarianceScan',
  '',
  'private def witness (h p m w : ℕ) : Tree :=',
  '  .leaf ⟨(h:ℚ)/268435456,(p:ℚ)/268435456,(m:ℚ)/268435456,(w:ℚ)/268435456⟩',
  '',
];
const up = x => Math.ceil(x * scale + 2);
for (let n = middle ? 24 : quartic ? 4 : extended ? 11 : 5;
     n <= (middle ? 39 : quartic ? 4 : extended ? 23 : 10); n++) {
  const q = 17/7;
  const proposedCap = (((n-1)**(q/2)+(n-1)**(1-q/2))/n)**(2/q);
  const numerator = middle ? Math.ceil((proposedCap+.001)*100000) : quartic ? 113020 : caps[n-5];
  const cap = numerator / 100000;
  let next = 0;
  function make(l, u, depth) {
    if ((n-1) * l*l > 1) return { code: '.outside', size: 1 };
    if (depth > 24) throw new Error(`Uncovered mark at degree ${n}, w=${l}`);
    const h = up(Math.sqrt(n/2-n*(n-2)*l*l/4));
    const p = up((h/scale+(n-2)*u/2)**(17/7));
    const m = up(Math.max(0, h/scale-(n-2)*l/2)**(17/7));
    const w = up(u**(17/7));
    if ((p+(n-2)*w+m)/scale/n < cap**(17/14)-1e-10)
      return { code: `(witness ${h} ${p} ${m} ${w})`, size: 1 };
    const left = make(l, (l+u)/2, depth+1);
    const right = make((l+u)/2, u, depth+1);
    let code = `(.split ${left.code} ${right.code})`;
    let size = left.size+right.size;
    if (size >= 16) {
      const name = `block${n}_${next++}`;
      rows.push(`private def ${name} : Tree := ${code}`);
      code = name;
      size = 1;
    }
    return { code, size };
  }
  const tree = make(0, 1, 0);
  rows.push(`private def tree${n} : Tree := ${tree.code}`, '',
    'set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 0 in',
    `theorem variance_cap_${n} (z : Fin ${n} → ℂ) (hz : ∑j,z j=0)`,
    '    (hv : variance (17/10) z < 1) :',
    `    (∑j, ‖z j‖^2)/(${n}:ℝ) ≤ ${numerator}/100000 := by`,
    `  simpa only [Nat.cast_ofNat,Rat.cast_div,Rat.cast_ofNat] using physical_of_accepts (by decide : 3≤${n}) (cap:=${numerator}/100000)`,
    `    (by norm_num) tree${n} (by decide +kernel) z hz hv`,
    '');
}
rows.push('end Borcea.VarianceScan', '');
writeFileSync(middle ? 'Borcea/MiddleVarianceScanData.lean' : quartic ? 'Borcea/QuarticVarianceScanData.lean' : extended ?
  'Borcea/LowDegreeVarianceScanData.lean' : 'Borcea/Sextic1710ScanData.lean', rows.join('\n'));
