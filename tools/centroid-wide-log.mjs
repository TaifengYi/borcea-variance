import {writeFileSync} from 'node:fs';

const q=11/7, grid=256, scale=1048576;
function peak(a,c,L,sg){
  let lo=0,hi=8;
  for(let j=0;j<37;j++) {
    const y=(lo+hi)/2,u=a-sg*y;
    if(1/y-sg*c+sg*L*q*Math.sign(u)*Math.abs(u)**(q-1)>0)lo=y;else hi=y;
  }
  const y=(lo+hi)/2;
  return [Math.log(y)+c*(a-sg*y)-L*Math.abs(a-sg*y)**q,y];
}
function fixedLambda(a,L){
  let lo=0,hi=4;
  for(let j=0;j<30;j++){
    const c=(lo+hi)/2,p=peak(a,c,L,1),n=peak(a,c,L,-1);
    if(p[0]>n[0])lo=c;else hi=c;
  }
  const c=(lo+hi)/2,p=peak(a,c,L,1),n=peak(a,c,L,-1);
  return [L+Math.max(p[0],n[0]),c,L,p[1],n[1]];
}
let prevCap=0;const rows=[],preview=[];
for(let i=0;i<2*grid;i++){
  const A=i/grid,B=(i+1)/grid,a=(A+B)/2;
  let l=.02,h=.8;
  for(let j=0;j<16;j++){
    const x=(2*l+h)/3,y=(l+2*h)/3;
    if(fixedLambda(a,x)[0]<fixedLambda(a,y)[0])h=y;else l=x;
  }
  const raw=fixedLambda(a,(l+h)/2), round=x=>Math.round(x*scale)/scale, up=x=>Math.ceil(x*scale+1e-8)/scale;
  const c=round(raw[1]),L=round(raw[2]),dp=round(raw[3]),dn=round(raw[4]);
  const hp=up((Math.abs(c-1/dp)/(L*q))**.25),hn=up((Math.abs(c+1/dn)/(L*q))**.25);
  const lp=up(64*Math.expm1(Math.log(dp)/64)),ln=up(64*Math.expm1(Math.log(dn)/64));
  const cap=Math.max(prevCap,up(L+Math.max(lp-1+B/dp+4/7*L*hp**11,ln-1-A/dn+4/7*L*hn**11)));
  prevCap=cap;
  rows.push('  ⟨'+[c,L,dp,dn,hp,hn,lp,ln,cap].map(x=>Math.round(x*scale)+'/1048576').join(',')+'⟩');
  preview.push([cap,c*B+L]);
}
writeFileSync('Borcea/CentroidWideLogData.lean',['import Borcea.RootLogData','',
  'namespace Borcea.FiniteExclusions.WideLog','','set_option maxRecDepth 20000 in',
  'def witnesses : Array RootLog.Witness := #[',rows.join(',\n'),' ]','','end Borcea.FiniteExclusions.WideLog',''].join('\n'));
writeFileSync('.lake/CentroidWideLog.json',JSON.stringify(preview));
