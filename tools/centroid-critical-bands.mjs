import {writeFileSync} from 'node:fs';
import {criticalTree} from './centroid-critical-tree.mjs';
import {emitCheckedTree} from './compact-checked-tree.mjs';

// Each group uses two ordinary-product strata and a common integral exponent.
const requested=process.argv.slice(2);
const custom=requested.filter(x=>/^\d+-\d+:\d+$/.test(x)).map(x=>x.split(/[-:]/).map(Number));
const bands=custom.length?custom:[[78,89,2],[72,77,4],[68,71,4],[64,67,4],[61,63,4],[60,60,4]];
const limited=requested.filter(x=>/^\d+$/.test(x)).map(Number);
for(const [first,last,cut] of bands.filter(([n])=>!limited.length||limited.includes(n))) {
  const pow=Math.round(8*Math.log2(first));
  const logLB=(pow*.69314718+1-2**pow/first**8)/8;
  const lo=Math.floor(logLB*10000)+'/10000',radius=first<=60?'4':first<=100?'7/2':first<=140?'13/4':'63/20';
  const uN=Math.ceil(last**(3/17)*10000),raw=uN/10000;
  const prefix='band'+first;
  const lines=['import Borcea.CentroidCriticalTable','',
    'namespace Borcea.FiniteExclusions.CriticalCover','open CentroidCover SignedCover FiniteCells SharpLog','',
    'set_option maxRecDepth 220000','set_option maxHeartbeats 0','',
    'def '+prefix+'Range : Range := ⟨'+[first,last,pow,radius,uN+'/10000'].join(',')+'⟩',''];
  for(const [name,ordinary,P] of [['High',n=>1+11/8*cut/n,'1'],['Low',()=>raw,'1/'+2**cut]]){
    const V=Math.max(...Array.from({length:last-first+1},(_,i)=>{const n=first+i;return (n-2)/(n-1)*ordinary(n)}));
    const varRat=(1+Math.ceil(V*10000))+'/10000';
    const {tree,counts}=criticalTree(first,last,varRat,lo,P,radius),label=prefix+name;
    lines.push('def '+label+' : Band := ⟨'+[first-1,last-1,varRat,lo].join(',')+'⟩','',
      ...emitCheckedTree({label,tokens:tree,product:P,radius:radius==='4'?4:3.5}),
      'theorem '+label+'_checked : check sharedFloor WideLog.register ('+P+') '+label+' '+label+
      'Tree '+prefix+'Range.domain=true := Bool.and_eq_true_iff.mpr ⟨by decide +kernel,'+label+'Tree_ok⟩','');
    console.log(first,last,name,JSON.stringify(counts));
  }
  lines.push('def '+prefix+'Atlas : Atlas := .split '+cut+' '+prefix+'High '+prefix+'HighTree (.low '+
    prefix+'Low '+prefix+'LowTree)','',
    'theorem '+prefix+'_valid : '+prefix+'Atlas.ValidWith (check sharedFloor WideLog.register) '+prefix+'Range 1 := by',
    '  exact ⟨by decide +kernel,by decide +kernel,'+prefix+'High_checked,by decide +kernel,'+prefix+'Low_checked⟩','',
    'end Borcea.FiniteExclusions.CriticalCover','');
  writeFileSync('Borcea/CentroidCriticalBand'+first+'.lean',lines.join('\n'));
}
