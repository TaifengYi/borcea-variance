import {readFileSync,writeFileSync} from 'node:fs';
import {criticalTree} from './centroid-critical-tree.mjs';
import {panelLeaf} from './centroid-panel-leaf.mjs';

const args=process.argv.slice(2), write=args.includes('--write');
const marked=args.includes('--marked'), register=marked?'WideLog.markedRegister':'WideLog.register';
const geometry=args.includes('--geometry');
const readOffsets=file=>[...readFileSync('Borcea/'+file+'.lean','utf8').matchAll(/,(\d+)\/1048576⟩/g)]
  .map(row=>Number(row[1])/1048576);
const offsets=marked?{fine:readOffsets('SeventeenFineOffsetData'),wide:readOffsets('CentroidWideOffsetData')}:undefined;
const cutOption=args.find(x=>x.startsWith('--cuts='));
const cuts=(cutOption?.slice(7) || '5').split(',').map(Number);
if(cuts.some((x,i)=>x<1||x>5||(i>0&&x<=cuts[i-1])))throw Error('Use increasing cuts from one to five.');
for(const arg of args.filter(x=>!x.startsWith('--'))) {
  const [first,last=first]=arg.split('-').map(Number), prefix='panel'+first+'to'+last;
  const logPower=Math.round(8*Math.log2(first));
  const log=Math.floor((logPower*.69314718+1-2**logPower/first**8)/8*10000)+'/10000';
  const ordinary=Math.ceil(last**(3/17)*10000), radius=first<=32?'9/2':first<=60?'4':'7/2';
  const range=prefix+'Range', lines=['import '+(geometry?'Borcea.CentroidPanelGeometry':'Borcea.CentroidPanelCover'),'import Borcea.CentroidCriticalTable',
    ...(marked?['import Borcea.CentroidWideOffsets']:[]),'',
    'namespace Borcea.FiniteExclusions.Panel','open BorceaVariance SharpLog CriticalCover SignedCover CentroidCover FiniteCells','',
    'set_option maxRecDepth 220000','set_option maxHeartbeats 0','',
    'def '+range+' : Range := ⟨'+[first,last,logPower,radius,ordinary+'/10000'].join(',')+'⟩',''];
  const names=[], stages=[...cuts,0];
  let failed=false;
  for(let index=0;index<stages.length;index++) {
    const cut=stages[index],P=index===0?'1':'1/'+2**stages[index-1], label=prefix+(cut?'Slice'+cut:'Low');
    const variance=Math.max(...Array.from({length:last-first+1},(_,j)=>{
      const n=first+j;
      return (n-2)/(n-1)*(cut===0?ordinary/10000:1+11*cut/(8*n));
    }));
    const V=(1+Math.ceil(variance*10000))+'/10000';
    try{
      const {tree}=criticalTree(first,last,V,log,P,radius,panelLeaf,offsets,geometry);
      const panelCount=tree.reduce((total,x)=>total+(Number(x)>=2147483648),0);
      console.log(arg,P,(tree.length+1)/2,panelCount);
      lines.push('def '+label+' : Band := ⟨'+[first-1,last-1,V,log].join(',')+'⟩','',
        'def '+label+'Tree : Tree := centroidTree%');
      for(let j=0;j<tree.length;j+=30)lines.push('  "'+tree.slice(j,j+30).join(' ')+'"');
      const floor=geometry?'(withGeometry sharedFloor '+label+')':'sharedFloor';
      lines.push('','theorem '+label+'_checked : Panel.check '+floor+' '+register+' ('+P+') '+label+
        ' '+label+'Tree '+range+'.domain=true := by decide +kernel','');
      names.push(label);
    }catch(e){console.log(arg,P,e.message);failed=true;}
  }
  if(failed)continue;
  let atlas='(.low '+names.at(-1)+' '+names.at(-1)+'Tree)';
  for(let i=cuts.length-1;i>=0;i--)atlas='(.split '+cuts[i]+' '+names[i]+' '+names[i]+'Tree '+atlas+')';
  const proofs=[];
  for(const name of names.slice(0,-1))proofs.push('by decide +kernel','by decide +kernel',name+'_checked');
  proofs.push('by decide +kernel',names.at(-1)+'_checked');
  const check=geometry?'(fun P t => Panel.check (withGeometry sharedFloor t) '+register+' P t)':
    '(Panel.check sharedFloor '+register+')';
  lines.push('def '+prefix+'Atlas : Atlas := '+atlas,'','theorem '+prefix+'_valid : '+prefix+
    'Atlas.ValidWith '+check+' '+range+' 1 := by',
    '  exact ⟨'+proofs.join(',')+'⟩','','end Borcea.FiniteExclusions.Panel','');
  if(write)writeFileSync('Borcea/CentroidPanelBand'+first+'.lean',lines.join('\n'));
}
