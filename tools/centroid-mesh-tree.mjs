import {readFileSync} from 'node:fs';

export function meshTree(first,last,varText,logText,prodText,radiusText,marked=false) {

function value(x){const [u,v='1']=x.split('/');return Number(u)/Number(v)}
const L=Number(first)-1,H=Number(last)-1,V=value(varText),P=value(prodText),log=value(logText);
const caps=[...readFileSync('Borcea/SeventeenFineLogData.lean','utf8').matchAll(/,(\d+)\/1048576⟩/g)].map(x=>Number(x[1])/1048576);
const offsets = marked ? [...readFileSync('Borcea/SeventeenFineOffsetData.lean','utf8').matchAll(/,(\d+)\/1048576⟩/g)].map(x=>Number(x[1])/1048576) : null;
const scale=65536,tol=1e-11;
function leaf([al,ah,rl,rh,sl,sh]) {
  const v=sh-rl*rl;
  if(v< -tol || sh*(ah*ah+V)<1-tol || (ah*ah+V-1)*(1-sl)<Math.max(0,al-rh,rl-ah)**2-tol ||
      V*v<Math.max(0,1-ah*rh,al*rl-1)**2-tol) return 'F';
  const inRegister=ah<=.5;
  const diff=inRegister ? H*caps[Math.max(0,Math.ceil(ah*1024)-1)]+(offsets?offsets[Math.max(0,Math.ceil(ah*1024)-1)]:.65)-log : Infinity;
  if(diff+L*(sh-1)/2< -tol)return 'J';
  const floor=al-(ah*ah+V-1)/12-(11/6)*Math.max(0,diff)/L;
  if(inRegister && ((1+sh)*diff<L*(1-sh)-tol || rh<floor-tol))return '3';
  const floorSq=inRegister ? 1+ah*ah*sh-2*Math.min(al*floor,ah*floor) : Infinity;
  const Hbox=Math.max(rl*rl+Math.min((1-V)*(1-sl),(1-V)*(1-sh)),1-(ah*ah+V)*v);
  const geom=Math.min(1,sh**(4/11),1-al*al*sl/(4*ah+2),Math.sqrt(Math.max(0,1-Hbox)));
  const proposal=diff<3 ? Math.ceil(4*(1-Math.max(0,diff)/64)**(-64)+1e-9) : 0;
  const B=proposal/4;
  const signed=B ? Math.sqrt(Math.max(0,1-al*al*(2-sh)+2*ah*((B-1/B)/L))) : Infinity;
  const kCode=Math.max(0,Math.ceil((Math.min(geom,signed,Math.sqrt(Math.max(0,floorSq)))+1e-13)*scale)),K=kCode/scale,g=1-K;
  if(K<1) {
    const E=K**L;
    const joint=(H/(H+1))*Math.min(P,2*ah)*rh*sh**Math.floor(L/2);
    const encoded=4+kCode+(K>=geom+1e-14 || K*K>=floorSq+tol ? 0 : proposal*scale);
    const gamma=g-K/(L-1);
    if(gamma>0 && E+joint+ah*ah*sh/((L+1)*gamma*gamma)<1-tol) return String(encoded+33554432);
    const score=E+ah**2*(1-(1+L*g)*E)/((L+1)*g*g);
    if((3-L*g)*ah**2<=6*g-tol && score+joint<1-tol) return String(encoded);
  }
  // Refine the signed reciprocal estimate with the total logarithmic slack.
  const slack=Math.max(0,diff-L*(1-sh)/2), exponent=slack+0.5;
  const proposalR=inRegister && exponent<4 ? Math.ceil(2*(1-exponent/64)**(-64)+1e-10) : 0;
  const rCode=proposalR<128?proposalR:0, D=rCode/2;
  const jFloor=D===0 ? 0 : Math.max(floor, al-(1-sl)
    -(2*(D+1)**2/(3*D+1))*Math.max(0,diff/L-(1-sh)/2));
  const meshGap=D===0 ? Hbox : Math.max(Hbox,2*Math.min(al*jFloor,ah*jFloor)-ah*ah*sh);
  const meshK=Math.min(geom,signed,Math.sqrt(Math.max(0,1-meshGap)));
  const mkCode=Math.max(0,Math.ceil((meshK+1e-13)*scale)), mk=mkCode/scale;
  const signCode=(mk>=geom+1e-14 || mk*mk>=1-meshGap+tol)?0:proposal;
  function markCode(mode) {return String(67108864+mkCode+65536*(signCode+256*(rCode+128*mode)));}
  if(rh<jFloor-tol && D>0)return markCode(0);
  if(mk<1){
    const mg=1-mk,mkL=mk**L,mjoint=(H/(H+1))*Math.min(P,2*ah)*rh*sh**Math.floor(L/2);
    const gamma=mg-mk/(L-1);
    if(gamma>0 && mkL+mjoint+ah*ah*sh/((L+1)*gamma*gamma)<1-tol)return markCode(2);
    if((3-L*mg)*ah**2<=6*mg-tol && mkL+mjoint+ah*ah*(1-(1+L*mg)*mkL)/((L+1)*mg**2)<1-tol)
      return markCode(1);
    const A=al*al*sl;
    const profile=x=>1-meshGap*x-A*x*(1-x);
    let total=0;
    for(let ix=0;ix<16;ix++){
      const l=ix/16,u=(ix+1)/16;
      const sq=Math.max(0,profile(l),profile(u));
      const height=Math.min(sq**Math.floor((L-1)/2),(1-mg*l)**(L-1));
      total+=(u*u-l*l)*height/2;
    }
    if(mkL+mjoint+ah*ah*H*total<1-tol)return markCode(3);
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
  const w=[q[1]-q[0],Number(process.env.RW||.12)*(q[3]-q[2]),3*(q[5]-q[4])];
  const rank=w.map((v,j)=>children(q,j).reduce((sum,b)=>sum+merit(b,1),0)+.15*v/Math.max(...w));
  const j=rank.indexOf(Math.max(...rank)),[l,r]=children(q,j);
  return [...search(l,depth+1),...search(r,depth+1),['a','r','s'][j]];
}
return search([0,value(radiusText),0,1,0,1],0);
}