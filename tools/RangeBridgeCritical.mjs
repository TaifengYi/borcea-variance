import {readFileSync, writeFileSync} from 'node:fs';
import {criticalTree} from './centroid-critical-tree.mjs';
import {emitCheckedTree} from './compact-checked-tree.mjs';

const bands = process.argv.slice(2).map(x => x.split('-').map(Number));
for (const [first,last,cut] of bands) {
  const power = Math.round(8*Math.log2(first));
  const logFloor = `${Math.floor(((power*.69314718+1-2**power/first**8)/8)*10000)}/10000`;
  const radius = first <= 60 ? 4 : 3.5;
  const radiusText = radius===4 ? '4' : '7/2';
  const variance = Math.ceil(last**(3/17)*10000);
  const name = `range${first}to${last}`;
  const namespace = 'Borcea.FiniteExclusions.CriticalCover';
  const lines = ['import Borcea.CentroidCriticalUniformBridge','',`namespace ${namespace}`, 'open CentroidCover SignedCover FiniteCells SharpLog', '', 'set_option maxRecDepth 220000', 'set_option maxHeartbeats 0', '',`def ${name}Range : Range := ⟨${first},${last},${power},${radiusText},${variance}/10000⟩`];
  for (const [side,product] of [['High','1'],['Low',`1/${2**cut}`]]) {
    const v = Math.max(...Array.from({length:last-first+1}, (_,i) => {
      const n = first+i;
      return (n-2)/(n-1)*(side==='High'?1+11/8*cut/n:variance/10000);
    }));
    const vText=`${Math.ceil(v*10000)+1}/10000`;
    const label = name+side;
    const {tree, counts} = criticalTree(first,last,vText,logFloor,product,radiusText);
    console.log(side,counts.reduce((a,b)=>a+b,0),JSON.stringify(counts));
    lines.push(`def ${label} : Band := ⟨${first-1},${last-1},${vText},${logFloor}⟩`, '', ...emitCheckedTree({label,tokens:tree,product,radius,block:24}), `theorem ${label}_checked : check sharedFloor WideLog.register (${product}) ${label} ${label}Tree ${name}Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,${label}Tree_ok⟩`, '');
  }
  lines.push(`def ${name}Atlas : Atlas := .split ${cut} ${name}High ${name}HighTree (.low ${name}Low ${name}LowTree)`, `theorem ${name}_valid : ${name}Atlas.ValidWith (check sharedFloor WideLog.register) ${name}Range 1 := ⟨by decide +kernel,by decide +kernel,${name}High_checked,by decide +kernel,${name}Low_checked⟩`, '', `theorem ${name}_bound {n : ℕ} (hn : ${first} ≤ n) (hN : n ≤ ${last}) {p : ℝ} (hp : 17/10 ≤ p) : DegreeBound n p :=`, `  degreeBound_of_atlasWith _ (normalized WideLog.supports sharedFloor_supports) ${name}Range ${name}Atlas ${name}_valid (by decide +kernel) hn hN hp`, '', `end ${namespace}`, '');
  writeFileSync(`Borcea/RangeBridgeCritical${first}.lean`, lines.join('\n'));
}
