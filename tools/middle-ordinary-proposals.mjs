function maximize(A,b,objective) {
  const n=objective.length,m=A.length;
  const D=A.map((r,i)=>Float64Array.from([...r,b[i]]));
  D.push(Float64Array.from([...objective.map(x=>-x),0]));
  const B=Array.from({length:m},(_,i)=>i+n), N=Array.from({length:n},(_,i)=>i);
  for(let iter=0;iter<2000;iter++){
    let s=-1;
    for(let j=0;j<n;j++) if(D[m][j]<-1e-8 && (s<0 || D[m][j]<D[m][s]))s=j;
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


import {writeFileSync} from 'node:fs';
const nmax=Number(process.argv[2]),grid=Number(process.argv[3]||64),reach=3.5,ds=6/nmax,m=nmax-1,rows=[];
for(let j=0;j<reach*grid;j++){
 const a=(j+.5)/grid,A=j/grid,B=(j+1)/grid;
 const rr=Math.max(.15,Math.min(.45,.15+.15*a));const block=[];
 for(const e of [11/7,41/25]){
 const Q=e===11/7?1:1.01,R=45,Obj=4;
 const aa=[],bb=[];for(const sg of [1,-1])for(let i=0;i<=180;i++){const y=ds*(R/ds)**(i/180),z=a-sg*y;
 aa.push([1,z+a/m,-z-a/m,rr/2-sg/y,(Q*nmax-a**e)/m-Math.abs(z)**e]);bb.push(Obj-Math.log(y))}
 for(let i=0;i<5;i++){const s=Array(5).fill(0);s[i]=1;aa.push(s);bb.push(i===0?15:4)}
 const t=maximize(aa,bb,[1,0,0,0,0]);const gridx=2**16,snap=x=>Math.round(x*gridx)/gridx,c=snap(t[1]-t[2]),k=snap(t[3]),l=snap(t[4]);let C=-100;
 for(const sg of [1,-1]){const test=y=>{const z=Math.max(A,Math.min(B,sg*y+Math.sign(c)*(Math.abs(c)/(l*e))**(1/(e-1))))-sg*y;return Math.log(y)-k*sg/y+c*z-l*Math.abs(z)**e;}; let old=ds,prev=test(ds);C=Math.max(C,prev);for(let i=1;i<=1200;i++){const y=ds*(R/ds)**(i/1200),v=test(y);if(i>1 && v<=prev){let lo=old/(R/ds)**(1/1200),hi=y;for(let x=0;x<12;x++){let u=(lo*2+hi)/3,vv=(lo+2*hi)/3;if(test(u)<test(vv))lo=u;else hi=vv;}C=Math.max(C,test((hi+lo)/2));}C=Math.max(C,v);old=y;prev=v;}}
 block.push([C+.0003,c,k,l,e]);}rows.push(block)}
 writeFileSync('.lake/UniformLp'+nmax+'g'+grid+'.json',JSON.stringify(rows));

