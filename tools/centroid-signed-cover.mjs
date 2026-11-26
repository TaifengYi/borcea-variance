import {readFileSync,writeFileSync} from 'node:fs';

const [first,last,varText,logText,prodText,radiusText,moduleName]=process.argv.slice(2);
if(!moduleName)throw new Error('Expected first last variance logLower product radius module.');
function value(x){const [u,v='1']=x.split('/');return Number(u)/Number(v)}
const L=Number(first)-1,H=Number(last)-1,V=value(varText),P=value(prodText),log=value(logText);
const caps=[...readFileSync('Borcea/RootLogData.lean','utf8').matchAll(/,(\d+)\/65536⟩/g)].map(x=>Number(x[1])/65536);
const scale=65536,tol=1e-11;
function leaf([al,ah,rl,rh,sl,sh]) {
  const v=sh-rl*rl;
  if(v< -tol || sh*(ah*ah+V)<1-tol || (ah*ah+V-1)*(1-sl)<Math.max(0,al-rh,rl-ah)**2-tol ||
      V*v<Math.max(0,1-ah*rh,al*rl-1)**2-tol) return 'F';
  const diff=ah<=.5 ? H*caps[Math.max(0,Math.ceil(ah*256)-1)]+.75-log : Infinity;
  if(diff+L*(sh-1)/2< -tol)return 'J';
  const Hbox=Math.max(rl*rl+Math.min((1-V)*(1-sl),(1-V)*(1-sh)),1-(ah*ah+V)*v);
  const geom=Math.min(1,sh**(4/11),1-al*al*sl/(4*ah+2),Math.sqrt(Math.max(0,1-Hbox)));
  const proposal=diff<3 ? Math.ceil(4*(1-Math.max(0,diff)/64)**(-64)+1e-9) : 0;
  const B=proposal/4;
  const signed=B ? Math.sqrt(Math.max(0,1-al*al*(2-sh)+2*ah*((B-1/B)/L))) : Infinity;
  const kCode=Math.max(0,Math.ceil((Math.min(geom,signed)+1e-13)*scale)),K=kCode/scale,g=1-K;
  if(K<1 && (3-L*g)*ah**2<=6*g-tol){
    const E=K**L, score=E+ah**2*(1-(1+L*g)*E)/((L+1)*g*g);
    const joint=(H/(H+1))*Math.min(P,2*ah)*rh*sh**Math.floor(L/2);
    if(score+joint<1-tol) return String(3+kCode+(K>=geom+1e-14 ? 0 : proposal*scale));
  }
  const d=Math.sqrt(Math.max(0,V*v))+2**(-39),b=ah*Math.sqrt(Math.max(0,v))+2**(-39);
  if(d<1 && b/(1-d)<1 && 2*V*d**(L-1)+2*ah**3/((L-1)*(1-d)**3*(1-b/(1-d))**2)<1-tol)return 'C';
}
function children(q,j){
  const i=j*2,l=[...q],r=[...q];l[i+1]=r[i]=(q[i]+q[i+1])/2;return [l,r];
}
function merit(q,d){
  if(leaf(q))return 1;
  if(d===0)return 0;
  return .5*Math.max(...[0,1,2].map(j=>children(q,j).reduce((v,b)=>v+merit(b,d-1),0)));
}
function search(q,depth){
  const c=leaf(q);if(c)return [c];
  if(depth>=55)throw new Error('Uncovered cell '+JSON.stringify(q));
  const w=[q[1]-q[0],.12*(q[3]-q[2]),3*(q[5]-q[4])];
  const rank=w.map((v,j)=>children(q,j).reduce((sum,b)=>sum+merit(b,1),0)+.15*v/Math.max(...w));
  const j=rank.indexOf(Math.max(...rank)),[l,r]=children(q,j);
  return [...search(l,depth+1),...search(r,depth+1),['a','r','s'][j]];
}
const words=search([0,value(radiusText),0,1,0,1],0), b='degrees'+first+'to'+last;
const rows=[];for(let j=0;j<words.length;j+=26)rows.push('  "'+words.slice(j,j+26).join(' ')+'"');
writeFileSync('Borcea/'+moduleName+'.lean',['import Borcea.CentroidSignedCover','',
  'namespace Borcea.FiniteExclusions.SignedCover','','def '+b+' : CentroidCover.Band := ⟨'+L+','+H+','+varText+','+logText+'⟩','',
  'def '+b+'Tree : FiniteCells.Tree := centroidTree%',...rows,'','def '+b+'Cell : FiniteCells.Cell := ⟨⟨0,'+radiusText+'⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩','',
  'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
  'theorem '+b+'_accepted : accepts ('+prodText+') '+b+' '+b+'Tree '+b+'Cell = true := by decide +kernel','',
  'end Borcea.FiniteExclusions.SignedCover',''].join('\n'));
console.log(moduleName,(1+words.length)/2);
