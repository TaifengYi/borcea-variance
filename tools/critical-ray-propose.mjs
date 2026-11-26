import fs from "node:fs";
import {pathToFileURL} from "node:url";

// Untrusted coefficient selection. critical-ray-rows.mjs and the Lean
// certificate independently verify the result over both continuous rays.
function maximize(A,b,objective) {
  const n=objective.length,m=A.length;
  const D=A.map((r,i)=>Float64Array.from([...r,b[i]]));
  D.push(Float64Array.from([...objective.map(x=>-x),0]));
  const B=Array.from({length:m},(_,i)=>i+n), N=Array.from({length:n},(_,i)=>i);
  for(let iter=0;iter<2000;iter++){
    let s=-1;
    for(let j=0;j<n;j++) if(D[m][j]<-1e-8 && (s<0 || N[j]<N[s]))s=j;
    if(s<0){const x=Array(n).fill(0);for(let i=0;i<m;i++)if(B[i]<n)x[B[i]]=D[i][n];return x;}
    let r=-1;
    for(let i=0;i<m;i++)if(D[i][s]>1e-8){
      const fi=D[i][n]/D[i][s],fr=r<0?Infinity:D[r][n]/D[r][s];
      if(r<0||fi<fr-1e-8||(Math.abs(fi-fr)<=1e-8&&B[i]<B[r]))r=i;
    }
    if(r<0)throw Error("unbounded proposal");
    const inverse=1/D[r][s]; const pivot=D[r];
    for(let i=0;i<=m;i++)if(i!==r){
      const row=D[i], scale=row[s]*inverse;
      if(scale!==0)for(let j=0;j<=n;j++)if(j!==s)row[j]-=pivot[j]*scale;
      row[s]=-scale;
    }
    for(let j=0;j<=n;j++)if(j!==s)pivot[j]*=inverse;
    pivot[s]=inverse; [B[r],N[s]]=[N[s],B[r]];
  }
  throw Error("proposal simplex iteration limit");
}
export function propose(point,caps){
  const {id,n,a,r,s,umin=1,umax,sl=s,sh=s}=point;
  const m=n-1, al=point.al??Math.floor(a*256)/256, ah=point.ah??Math.ceil(a*256)/256;
  const [cap,off]=caps[Math.ceil(256*ah)-1]??[Infinity,0], J=point.noLog?0:(point.J??cap+(off-Math.log(n))/m);
  if (!Number.isFinite(J)) throw Error("Missing ordinary log cap for critical row "+id);
  let best=null;
  for(const secondary of point.secondaryOnly?[true]:[false,true]){
    const t=secondary?41/25:11/7;
    const T=point.T??((secondary?1.01:1)-t*(t-1)/2*n**(-(2-t)/(11/7))*umin/m);
    const features=(sg,x)=>{const z=Math.max(0,al-sg*x,sg*x-ah);return [sg/x,sg*x,1/x**2,z**t,Math.log(x)]};
    const A=[],b=[];
    for(const sg of [-1,1])for(let j=0;j<=300;j++){
      const x=j<=200?1+j/32:7.25+(44-7.25)*(j-200)/100;
      const [f,st,inv,zt,lg]=features(sg,x);
      A.push([1,st-al,ah-st,inv-sl,sh-inv,T-zt,J-lg]);b.push(2+f);
    }
    for(let j=0;j<7;j++){const row=Array(7).fill(0);row[j]=1;A.push(row);b.push(j===0?5:j===6&&point.noLog?0:12);}
    const opt=maximize(A,b,[1,0,0,0,0,0,0]);
    const quant=x=>Math.round(x*65536)/65536;
    const [c1,c2,L,h]=[opt[1]-opt[2],opt[3]-opt[4],opt[5],opt[6]].map(quant);
    let C=Infinity;
    for(const sg of [-1,1])for(let j=0;j<=60000;j++){
      const x=j<=40000?1+j/4096:1+40000/4096+(44-1-40000/4096)*(j-40000)/20000;
      const [f,st,inv,zt,lg]=features(sg,x);
      C=Math.min(C,f-c1*st-c2*inv+L*zt+h*lg);
    }
    C=Math.floor((C-.000015)*2**24)/2**24;
    const floor=C+Math.min(c1*al,c1*ah)+Math.min(c2*sl,c2*sh)-L*T-h*J;
    if(!best||floor>best.floor) best={id,n,al,ah,sl,sh,J,T,c1,c2,L,h,C,floor,r,secondary};
  }
  return best;
}
export function toCsv(row){
  return [row.id,row.secondary?'D':'d',row.al*64,row.ah*64,row.C,row.c1,row.c2,row.L,row.h].join(',');
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const [input,ordinaryLog,output]=process.argv.slice(2);
  const rows=JSON.parse(fs.readFileSync(input)),caps=JSON.parse(fs.readFileSync(ordinaryLog));
  const csv=rows.map(point=>{
    const best=propose(point,caps);
    console.log(JSON.stringify(best));
    return toCsv(best);
  });
  fs.writeFileSync(output,csv.join('\n')+'\n');
}
