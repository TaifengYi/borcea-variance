import {writeFileSync} from 'node:fs';

// Search only proposes a subdivision. CentroidUniformChecker re-evaluates
// every proposed leaf over the rationals inside Lean.
const scale=65536, L=299, tolerance=1e-10;
function leaf(p,[al,ah,rl,rh,sl,sh]) {
  const v=sh-rl*rl;
  if (p && (v < -tolerance || sh*(ah*ah+1)<1-tolerance ||
      ah*ah*(1-sl)<Math.max(0,al-rh,rl-ah)**2-tolerance ||
      v<Math.max(0,1-ah*rh,al*rl-1)**2-tolerance)) return 'F';
  const upper=Math.min(sh**(4/11),1-al*al*sl/(4*ah+2),
    p ? Math.sqrt(Math.max(0,Math.min(1-rl*rl,(ah*ah+1)*v))) : 1);
  const code=Math.max(0,Math.ceil((upper+1e-12)*scale)), k=code/scale;
  const J=Math.min((p ? Math.min(1,2*ah) : Math.min(.5,2*ah))*rh*sh**149,3*ah*(ah+1/L));
  if(k<1 && k**L+J+ah*ah/(300*(1-k)**2)<1-tolerance) return String(code+3);
  const d=Math.sqrt(Math.max(0,v))+2**(-39), b=ah*Math.sqrt(Math.max(0,v))+2**(-39);
  if(p && d<1 && b/(1-d)<1 && 2*d**298+2*ah**3/(298*(1-d)**3*(1-b/(1-d))**2)<1-tolerance)
    return 'C';
}
function search(p,q,depth) {
  const code=leaf(p,q);
  if(code) return [code];
  if(depth>55) throw new Error('Uncovered cell '+JSON.stringify(q));
  const weights=[q[1]-q[0],p ? 1.3*(q[3]-q[2]) : 0,3*(q[5]-q[4])];
  const j=weights.indexOf(Math.max(...weights)), i=j*2;
  const left=[...q],right=[...q];
  left[i+1]=right[i]=(q[i]+q[i+1])/2;
  return [...search(p,left,depth+1),...search(p,right,depth+1),['a','r','s'][j]];
}
const out=['import Borcea.CentroidUniformChecker','','namespace Borcea.FiniteExclusions.UniformCover',''];
for(const p of [false,true]){
  const n=p ? 'upperProduct' : 'lowerProduct',lo=p ? '1/4' : '3/16';
  const words=search(p,[p ? .25 : 3/16,4,0,1,0,1],0);
  out.push('def '+n+'Tree : FiniteCells.Tree := centroidTree%');
  for(let j=0;j<words.length;j+=24)out.push('  "'+words.slice(j,j+24).join(' ')+'"');
  out.push('','def '+n+'Domain : FiniteCells.Cell := ⟨⟨'+lo+',4⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩','',
    'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
    'theorem '+n+'_accepted : accepts '+p+' '+n+'Tree '+n+'Domain = true := by decide +kernel','');
  process.stdout.write(n+' '+String((words.length+1)/2)+' leaves\n');
}
out.push('end Borcea.FiniteExclusions.UniformCover','');
writeFileSync('Borcea/CentroidUniformData.lean',out.join('\n'));
