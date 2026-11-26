import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';

const [loText,hiText,varianceText,logText,radiusText,out,productText="1",suffix=""] = process.argv.slice(2);
if (!out) throw new Error('Use: node tools/centroid-cover.mjs loDegree hiDegree variance logLower radius moduleFile');
function num(x) {
  const [u,v='1']=x.split('/');
  return Number(u)/Number(v);
}
const n0=Number(loText), n1=Number(hiText), m0=n0-1,m1=n1-1;
const V=num(varianceText), logLower=num(logText), radius=num(radiusText), product=num(productText), scale=65536;
const caps=[...readFileSync('Borcea/RootLogData.lean','utf8').matchAll(/,(\d+)\/65536⟩/g)].map(x=>Number(x[1])/65536);
if(caps.length!==128 || n0<3 || n1<n0)throw new Error('Invalid input or missing support table.');
const tol=1e-11,stats={feasible:0,log:0,direct:0,center:0};let depth=0;
function leaf(q){
  const [al,ah,rl,rh,sl,sh]=q, v=sh-rl*rl;
  if(v < -tol || sh*(ah*ah+V)<1-tol ||
    (ah*ah+V-1)*(1-sl)<Math.max(0,al-rh,rl-ah)**2-tol ||
    V*v<Math.max(0,1-ah*rh,al*rl-1)**2-tol) {
    stats.feasible++;return 'F';
  }
  if(ah<=.5 && m1*caps[Math.max(0,Math.ceil(ah*256)-1)]+m0*(sh-1)/2+.75<logLower-tol) {
    stats.log++;return 'J';
  }
  const H=Math.max(rl*rl+Math.min((1-V)*(1-sl),(1-V)*(1-sh)),1-(ah*ah+V)*v);
  const k0=Math.min(sh**(4/11),1-al*al*sl/(4*ah+2),Math.sqrt(Math.max(0,1-H)));
  const code=Math.max(0,Math.ceil((k0+1e-13)*scale)), k=code/scale, g=1-k;
  if(k<1) {
    const M=Math.min(product,2*ah), end=k**m0 + (m1/(m1+1))*M*rh*sh**Math.floor(m0/2);
    const tail=(m1/m0)*(1-(1+m0*g)*k**m0)/(n0*g*g);
    if(tail>=0 && end+ah*ah*tail<1-tol){stats.direct++;return String(code+3)}
  }
  const d=Math.sqrt(Math.max(0,V*v))+2**(-39), b=ah*Math.sqrt(Math.max(0,v))+2**(-39), y=b/(1-d);
  if(d<1 && y<1 && 2*V*d**(m0-1)+2*ah**3/((m0-1)*(1-d)**3*(1-y)**2)<1-tol){
    stats.center++;return 'C';
  }
}
function search(q,level){
  depth=Math.max(depth,level);const token=leaf(q);if(token)return [token];
  if(level>=55)throw new Error('Uncovered box '+JSON.stringify(q));
  const w=[q[1]-q[0],Number(process.env.RW||1.3)*(q[3]-q[2]),Number(process.env.SW||3)*(q[5]-q[4])],j=w.indexOf(Math.max(...w)),i=2*j;
  const l=q.slice(),h=q.slice();l[i+1]=h[i]=(q[i]+q[i+1])/2;
  return [...search(l,level+1),...search(h,level+1),['a','r','s'][j]];
}
const tokens=search([0,radius,0,1,0,1],0);
const rows=[];for(let j=0;j<tokens.length;j+=28)rows.push('  "'+tokens.slice(j,j+28).join(' ')+'"');
const name='degrees'+n0+'to'+n1+suffix;
const str=[
  'import Borcea.SeventeenFiniteClosureChecker','',
  'namespace Borcea.FiniteExclusions.CentroidCover','',
  'def '+name+' : Band := ⟨'+m0+','+m1+','+varianceText+','+logText+'⟩','',
  'def '+name+'Tree : FiniteCells.Tree := centroidTree%',...rows,'',
  'def '+name+'Domain : FiniteCells.Cell := ⟨⟨0,'+radiusText+'⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩','',
  'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
  'theorem '+name+'_accepted : acceptsWithProduct ('+productText+') '+name+' '+name+'Tree '+name+'Domain = true := by decide +kernel','',
  'end Borcea.FiniteExclusions.CentroidCover',''
].join('\n');
if(out!=="test")writeFileSync(resolve(out),str);console.log({n0,n1,depth,...stats});

