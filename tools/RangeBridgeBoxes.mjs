// Generate independently replayable box and coverage proofs for a degree band.
import fs from 'node:fs';
import {criticalTree} from './centroid-critical-tree.mjs';
import {panelLeaf} from './centroid-panel-leaf.mjs';

const args=process.argv.slice(2), scatter=args.includes('--scatter'), panels=scatter || args.includes('--panel');
const readOffsets=file=>[...fs.readFileSync('Borcea/'+file+'.lean','utf8').matchAll(/,(\d+)\/1048576⟩/g)].map(m=>Number(m[1])/1048576);
const offsets=panels?{fine:readOffsets('SeventeenFineOffsetData'),wide:readOffsets('CentroidWideOffsetData')}:undefined;
import {compress,integer,scale} from './cover-boxes.mjs';
const chunks=(arr,n)=>Array.from({length:Math.ceil(arr.length/n)},(_,i)=>arr.slice(i*n,i*n+n));
const linesOf=(arr,n)=>chunks(arr,n).map(part=>'  "'+part.join(' ')+'"');
const joinParts=(parts,wantProof)=>{
  if(parts.length===1)return parts[0].name+(wantProof?'_ok':'');
  const i=Math.floor(parts.length/2),l=joinParts(parts.slice(0,i),wantProof),r=joinParts(parts.slice(i),wantProof);
  return wantProof?`(joinTests ${parts[i].start} ${l} ${r})`:`(.join ${parts[i].start} ${l} ${r})`;
};

for(const arg of args.filter(x=>!x.startsWith('--'))){
  const [band,cs='5']=arg.split(':');const [first,last]=band.split('-').map(Number),cuts=cs.split(',').map(Number);
  const id=`boxes${first}to${last}`,ns=`Borcea.FiniteExclusions.RangeBridge.Band${first}To${last}`;
  const radius=first<=32?4.5:first<=60?4:3.5,rad=radius===4?'4':radius===4.5?'9/2':'7/2';
  const domain=[0,radius,0,1,0,1],ordinary=Math.ceil(last**(3/17)*10000),power=Math.round(8*Math.log2(first));
  const log=`${Math.floor((power*.69314718+1-2**power/first**8)/8*10000)}/10000`;
  const floor=scatter?'MiddleScatter.withScatter (fun _ t => Panel.withGeometry CriticalCover.sharedFloor t)':panels?'fun _ t => Panel.withGeometry CriticalCover.sharedFloor t':'fun _ _ => CriticalCover.sharedFloor';
  const reg=panels?'WideLog.markedRegister':'WideLog.register';
  const lines=['import Borcea.RangeBridgeBank',...(scatter?['import Borcea.MiddleScatterFloor']:panels?['import Borcea.CentroidWideOffsets']:[]),'',`namespace ${ns}`,'open BorceaVariance FiniteCells SharpLog CentroidCover LowDegreeCover FastCover','','set_option maxRecDepth 200000','set_option maxHeartbeats 0','',`def e : Range := ⟨${first},${last},${power},${rad},${ordinary}/10000⟩`,`def root : Region := ⟨⟨0,${integer(radius)}⟩,⟨0,${scale}⟩,⟨0,${scale}⟩,⟨0,${scale}⟩⟩`,`def floors : ℚ → Band → CriticalCover.Floor := ${floor}`,''];
  const stages=[];
  for(const [i,cut] of [...cuts,0].entries()){
    const product=i===0?'1':`1/${2**cuts[i-1]}`,label=cut?`stage${cut}`:'stageLow';
    const v=Math.max(...Array.from({length:last-first+1},(_,j)=>{const n=first+j;return (n-2)/(n-1)*(cut?1+11*cut/(8*n):ordinary/10000);}));
    const variance=`${Math.ceil(v*10000)+1}/10000`,params=[first,last,variance,log,product,rad,panels?panelLeaf:undefined,offsets,panels];
    const {tree}=criticalTree(...params,false,scatter);const {regions,words}=compress(tree,domain,criticalTree(...params,true,scatter));
    console.log(arg,label,'boxes',regions.length,'from',(tree.length+1)/2,'tree entries',words.length);
    lines.push(`def ${label} : Band := ⟨${first-1},${last-1},${variance},${log}⟩`);
    const parts=[];for(const [j,group] of chunks(regions,12).entries()){
      const start=j*12,name=`${label}Part${j}`;parts.push({name,start});
      lines.push(`private def ${name} : Bank := fastCoverBank% ${start}`,...linesOf(group.map(({b,hint})=>[hint,...b.map(integer),0,scale].join(',')),4),`private theorem ${name}_ok : ${name}.test (bankLeaf floors ${reg} (${product}) ${label}) = true := by decide +kernel`,'');
    }
    lines.push(`def ${label}Rows : Bank := ${joinParts(parts,false)}`,`private theorem ${label}Rows_ok : ${label}Rows.test (bankLeaf floors ${reg} (${product}) ${label}) = true := ${joinParts(parts,true)}`,`def ${label}Tree : Tree := centroidTree%`,...linesOf(words,36),`private theorem ${label}Coverage : FastCover.check (fun j => (${label}Rows.get j).region) ${label}Tree root = true := by decide +kernel`,'');
    stages.push({cut,product,label});
  }
  let selector=stages.at(-1).label+'Rows';for(const s of stages.slice(0,-1).reverse())selector=`if P = (${s.product}) then ${s.label}Rows else ${selector}`;
  lines.push(`def bank (P : ℚ) : Bank := ${selector}`);
  for(const {product,label} of stages)lines.push(`private theorem ${label}_select : bank (${product}) = ${label}Rows := by norm_num [bank]`,`private theorem ${label}_ok : checks floors ${reg} root bank (${product}) ${label} ${label}Tree e.domain = true := by`, '  apply checks_of','  · decide +kernel',`  · rw [${label}_select]; exact ${label}Rows_ok`,`  · rw [${label}_select]; exact ${label}Coverage`);
  let atlas='(.low stageLow stageLowTree)';for(const {cut,label} of stages.slice(0,-1).reverse())atlas=`(.split ${cut} ${label} ${label}Tree ${atlas})`;
  const valid=stages.flatMap(({label,cut,product},i)=>{const proof=i===0?label+'_ok':`by rw [show (2:ℚ)⁻¹^${cuts[i-1]} = ${product} by norm_num]; exact ${label}_ok`;return cut?['by decide +kernel','by decide +kernel',proof]:['by decide +kernel',proof];});
  lines.push(`def atlas : Atlas := ${atlas}`,`theorem accepted : atlas.ValidWith (checks floors ${reg} root bank) e 1 := ⟨${valid.join(',')}⟩`, '',`theorem ${id}_bound {n : ℕ} (hn : ${first} ≤ n) (hN : n ≤ ${last}) {p : ℝ} (hp : 17/10 ≤ p) : DegreeBound n p :=`, `  degreeBound_of_atlasWith _ (RangeBridge.normalized root bank ${scatter?'WideLog.marked_supports (MiddleScatter.supportsWith (Panel.geometry_supportsWith RangeBridge.commonFloor))':panels?'WideLog.marked_supports (Panel.geometry_supportsWith RangeBridge.commonFloor)':'WideLog.supports RangeBridge.commonFloor'}) e atlas accepted (by decide +kernel) hn hN hp`, '',`end ${ns}`,'');
  fs.writeFileSync(`Borcea/RangeBridgeBoxes${first}.lean`,lines.join('\n'));
}
