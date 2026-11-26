import {fineTree} from './centroid-fine-tree.mjs';
import {weightedTree} from './centroid-weighted-tree.mjs';
import {meshTree} from './centroid-mesh-tree.mjs';
import {writeFileSync} from 'node:fs';
const [lo0,hi0,k0,rad,output,kind="fine"]=process.argv.slice(2);
const lo=Number(lo0),hi=Number(hi0),k=Number(k0),j=Math.round(8*Math.log2(lo));
const rationalUp=x=>Math.ceil(x*1000-1e-12)+'/1000',num=z=>Number(z.split('/')[0])/1000;
const raw=rationalUp(hi**(3/17)),Vl=rationalUp((hi-2)/(hi-1)*num(raw)),Vh=rationalUp((lo-2)/(lo-1)*(1+1.375*k/lo));
const log=Math.floor(1000*(j*.69314718+1-(2**j)/(lo**8))/8)+'/1000';
const weighted=kind==='weighted', mesh=kind==='mesh';
const propose=mesh?meshTree:weighted?weightedTree:fineTree;
const name=kind+lo+'to'+hi,S=[mesh?'import Borcea.SeventeenMeshPhysical\nimport Borcea.SeventeenFineOffsets':weighted?'import Borcea.SeventeenWeightedPhysical':'import Borcea.SeventeenFineSigned','','namespace Borcea.FiniteExclusions.SharpLog',mesh?'open BorceaVariance CentroidCover FiniteCells':'open CentroidCover FiniteCells','','def '+name+'Domain : Cell := ⟨⟨0,'+rad+'⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩',''];
let stats=[];
for(const [suffix,V,P] of [['Low',Vl,'1/'+2**k],['High',Vh,'1']]){
 if(mesh)process.env.RW=suffix==='Low'?'.012':'.17';
 const n=name+suffix,words=propose(lo,hi,V,log,P,rad,mesh);stats.push((1+words.length)/2);
 S.push('def '+n+' : Band := ⟨'+(lo-1)+','+(hi-1)+','+V+','+log+'⟩','','def '+n+'Tree : Tree := centroidTree%');
 for(let i=0;i<words.length;i+=28)S.push('  "'+words.slice(i,i+28).join(' ')+'"');
 S.push('','set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in','theorem '+n+'_accepted :','    '+(mesh?'Mesh.accepts markedRegister':weighted?'Weighted.accepts register':'SignedCover.acceptsWith register')+' ('+P+') '+n+' '+n+'Tree '+name+'Domain = true := by decide +kernel','');
}
if (mesh) S.push(
  'theorem '+name+'_bound {n : ℕ} (hn : '+lo+' ≤ n) (hN : n ≤ '+hi+') {p : ℝ} (hp : 17/10 ≤ p) :',
  '    DegreeBound n p := by',
  '  let e : Range := ⟨'+lo+','+hi+','+j+','+rad+','+raw+'⟩',
  '  apply degreeBound_of_atlasWith (Mesh.accepts markedRegister) (Mesh.normalized marked_supports) e',
  '    (.split '+k+' '+name+'High '+name+'HighTree (.low '+name+'Low '+name+'LowTree))',
  '    _ (by decide +kernel) hn hN hp',
  '  refine ⟨by decide,by decide +kernel,'+name+'High_accepted,by decide +kernel,?_⟩',
  '  rw [show (2:ℚ)⁻¹^'+k+' = 1/'+2**k+' by norm_num]',
  '  exact '+name+'Low_accepted','');
S.push('end Borcea.FiniteExclusions.SharpLog','');writeFileSync(output,S.join('\n'));console.log({lo,hi,k,j,raw,Vl,Vh,log,stats});
