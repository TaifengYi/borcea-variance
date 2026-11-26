import {readFileSync} from 'node:fs';

const registeredCaps = name => [...readFileSync('Borcea/'+name+'.lean','utf8')
  .matchAll(/,(\d+)\/1048576⟩/g)].map(x=>Number(x[1])/1048576);
const fine=registeredCaps('SeventeenFineLogData'),wide=registeredCaps('CentroidWideLogData');
const rayRows=[...readFileSync('Borcea/CriticalRayUniformCoeffs.lean','utf8').matchAll(
  /⟨([-\d.]+), ([-\d.]+), ([-\d.]+), ([-\d.]+)⟩/g)].map(m=>m.slice(1).map(Number));

export function criticalTree(first,last,varText,logText,prodText,radiusText,panelLeaf,offsets,geometry=false,probe=false,scatter=false) {
  function value(x){const [u,v='1']=x.split('/');return Number(u)/Number(v)}
  const L=first-1,H=last-1,V=value(varText),P=value(prodText),log=value(logText);
  const scale=65536,tol=1e-10,counts=Array(7).fill(0);
  function rawLeaf([al,ah,rl,rh,sl,sh]) {
    const v=sh-rl*rl;
    if(v< -tol || sh*(ah*ah+V)<1-tol || (ah*ah+V-1)*(1-sl)<Math.max(0,al-rh,rl-ah)**2-tol ||
       V*v<Math.max(0,1-ah*rh,al*rl-1)**2-tol)return [0,0];
    const fineIndex=Math.max(0,Math.ceil(ah*1024)-1), wideIndex=Math.max(0,Math.ceil(ah*256)-1);
    const diff=ah<=.5 ? H*fine[fineIndex]+(offsets?.fine[fineIndex] ?? .65)-log :
      ah<=2 ? H*wide[wideIndex]+(offsets?.wide[wideIndex] ?? .76)-log : Infinity;
    if(diff+L*(sh-1)/2< -tol)return [2,1];
    if((1+sh)*diff<L*(1-sh)-tol)return [6,1];
    const hl=al-(ah**2+V-1)/12-11/6*Math.max(0,diff)/L;
    if(rh<hl-tol)return [6,1];
    let floor=-1;
    if(al>=.25 && ah<=1.5 && ah-al<=1/16){
      floor=Infinity;
      for(let j=Math.max(32,Math.min(191,Math.floor(128*al)));j<=Math.min(191,Math.floor(128*ah));j++){
        let bound=-Infinity;
        for(const idx of [2*j,2*j+1]){
          const [C,d,e,lam]=rayRows[idx-64];
          bound=Math.max(bound,C+Math.min(d*al,d*ah)+Math.min(e*sl,e*sh)-lam*1.01);
        }
        floor=Math.min(floor,bound);
      }
    }
    if(geometry && al>=0 && rl>=0 && ah>0){
      const num=Math.max(al*al+rl*rl-Math.max(0,ah*ah+V-1)*(1-sl),1+al*al*rl*rl-V*v);
      if(num>0)floor=Math.max(floor,num/(2*ah));
    }
    if(scatter && L===H && V>0 && Number.isFinite(diff) && sh>0 && sh<=1 && ah>0){
      const J=Math.max(0,diff/L), x=(1-sh)/(1+sh);
      const D=2*sh*Math.max(0,-2*(x+x**3/3)+2*J);
      const num=rl**2+(al*sl)**2-V*D;
      floor=Math.max(floor,hl);
      if(num>0)floor=Math.max(floor,num/(2*ah*sh));
    }
    if(rh<floor-tol)return [1,2];
    const hBase=Math.max(rl*rl+Math.min((1-V)*(1-sl),(1-V)*(1-sh)),1-(ah*ah+V)*v);
    const hh=Math.floor(4096*Math.max(hBase,2*Math.min(al*floor,ah*floor)-ah*ah*sh))/4096;
    const aa=Math.floor(4096*al**2*sl)/4096;
    const geom=Math.min(1,sh**(4/11),1-al*al*sl/(4*ah+2),Math.sqrt(Math.max(0,1-hh)));
    const hRe=Number.isFinite(hl)?Math.sqrt(Math.max(0,1+ah*ah*sh-2*Math.min(al*hl,ah*hl))):Infinity;
    const proposal=diff<3 ? Math.ceil(4*(1-Math.max(0,diff)/64)**(-64)+1e-9):0;
    const B=proposal/4;
    const signed=B ? Math.sqrt(Math.max(0,1-al*al*(2-sh)+2*ah*((B-1/B)/L))) : Infinity;
    const raw=Math.min(geom,hRe,signed),id=Math.max(0,Math.ceil((raw+1e-12)*scale)),K=id/scale,g=1-K;
    const bCode=(signed+1e-10<Math.min(geom,hRe))?proposal:0;
    function code(mode){return 3+2*(id+bCode*65536+33554432*mode)}
    if(K<1 && bCode<512) {
      const E=K**L,joint=H/(H+1)*Math.min(P,2*ah)*rh*sh**Math.floor(L/2);
      const score=E+ah**2*(1-(1+L*g)*E)/((L+1)*g*g);
      if((3-L*g)*ah**2<=6*g-tol && score+joint<1-tol)return [code(0),3];
      const gamma=g-K/(L-1);
      if(gamma>0 && E+joint+ah**2*sh/((L+1)*gamma**2)<1-tol)return [code(1),4];
      if(hh>=0 && hh<=1) {
        const terms=24,k=Math.floor((L-1)/2);
        let integral=0,previous=1;
        for(let j=0;j<terms;j++){
          const l=j/terms,h=(j+1)/terms;
          const next=Math.max(0,1-hh*h-aa*h*(1-h))**k;
          integral+=((2*l+h)*previous+(l+2*h)*next)/(6*terms);
          previous=next;
        }
        if(E+joint+H*ah*ah*(Math.sqrt(sh)+2**(-39))*integral<1-tol)return [code(2),5];
      }
      if(panelLeaf) {
        const candidate=panelLeaf({L,H,P,al,ah,rh,sl,sh,curvature:hh,K,id,bCode});
        if(candidate!==undefined)return [candidate,5];
      }
    }
    const d=Math.sqrt(Math.max(0,V*v))+2**(-39),b=ah*Math.sqrt(Math.max(0,v))+2**(-39);
    if(d<1 && b/(1-d)<1 && 2*V*d**(L-1)+2*ah**3/((L-1)*(1-d)**3*(1-b/(1-d))**2)<1-tol)return [4,6];
  }
  if(probe)return box=>rawLeaf(box)?.[0];
  const cache=panelLeaf ? new Map() : undefined;
  function leaf(box) {
    if(!cache)return rawLeaf(box);
    const key=box.join(',');
    if(!cache.has(key))cache.set(key,rawLeaf(box));
    return cache.get(key);
  }
  function children(q,axis){
    const i=axis*2,l=[...q],r=[...q];l[i+1]=r[i]=(q[i]+q[i+1])/2;return [l,r];
  }
  function merit(q,depth){
    if(leaf(q))return 1;
    if(depth===0)return 0;
    return .5*Math.max(...[0,1,2].map(j=>children(q,j).reduce((sum,b)=>sum+merit(b,depth-1),0)));
  }
  function search(q,depth){
    const c=leaf(q);
    if(c){counts[c[1]]++;return [String(c[0])]}
    if(depth>=47)throw new Error('Uncovered '+JSON.stringify(q));
    const widths=[q[1]-q[0],.18*(q[3]-q[2]),3*(q[5]-q[4])];
    const rank=widths.map((x,j)=>panelLeaf && x<Math.max(...widths)/64 ? -1 :
      children(q,j).reduce((sum,b)=>sum+merit(b,1),0)+.15*x/Math.max(...widths));
    const axis=rank.indexOf(Math.max(...rank)),[l,r]=children(q,axis);
    return [...search(l,depth+1),...search(r,depth+1),['a','r','s'][axis]];
  }
  const tree=search([0,value(radiusText),0,1,0,1],0);
  return {tree,counts};
}
