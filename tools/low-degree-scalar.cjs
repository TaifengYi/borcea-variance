// Propose rational bounds for the degree-five scalar checker.
// All endpoint bounds and arithmetic decisions are verified again in Lean.
const {decode}=require('./low-degree-cover.cjs');
const {sexticMesh}=require('./sextic-quadrature.cjs');
const {supportPicker,degreeCap}=require('./low-degree-support-path.cjs');
const fs=require('node:fs');
const scale=2**36, epsilon=2e-10;
const up=x=>Math.ceil((x+epsilon)*scale)/scale;
const down=x=>Math.floor((x-epsilon)*scale)/scale;
function makeProposer(prefix,n,options={}) {
const m=n-1, t=11/7, logN=down(Math.log(n));
const U0=degreeCap(n);
if(!U0)throw new Error('No scalar energy cap for degree '+n);
const higherPick=n>=7?supportPicker(prefix,n,options):null;
const cached=new Map(), allRows=fs.readFileSync(prefix+'.rows','utf8').trim().split('\n').map(line=>{
  const [id,kind,i,j,C,c,k,L,ell]=line.trim().split(',');
  return {id:+id,kind,i:+i,j:+j,C:+C,c:+c,k:+k,L:+L,ell:+ell};
});
function slab(low){
  if(low===0)return U0;
  if(cached.has(low))return cached.get(low);
  let x=1.25;
  while(x<n && x*Math.exp(1-x)>=low*low)x+=.25;
  x=Math.min(x,n);
  const a=2/t-1;
  const u=Math.min(U0,up(1+t*(x*(x**a-1)-a*(x-1))/(x-1-Math.log(x))*Math.log(1/low)/n));
  cached.set(low,u);
  return u;
}
// Only degree-dependent binomial coefficients occur in the scalar rules.
const binomial = Array.from({length:n+1}, (_,i) => {
  const row = [1];
  for (let j=1; j<=i; j++) row.push(row[j-1]*(i-j+1)/j);
  return row;
});
function choose(n,k){return binomial[n][k];}
function beta(k,nt,d){
  let v=0;
  for(let j=0;j<=nt;j++)v+=choose(k+j,k)*d**j;
  return v;
}
function integral(k,nt,d){return beta(k,nt,d)/((k+nt+1)*choose(k+nt,k));}
function root(x){return Math.sqrt(Math.max(0,x))+2**-40;}
function proposal(byte,box,ids,selectedSupport){
  const code=byte%32;
  const [al,ah,rl,rh,sl,sh,ml,mh]=box, U=slab(ml);
  const tm=1-m*(1-sl);
  let V=U*(m-1)/m;
  if(tm>0)V=Math.min(V,1+(1-sl)/tm-al*al);
  const Y=n/m*(U+ah*ah), logY=up(Math.log(Y)), logS=sh===1?0:up(Math.log(sh));
  const power=al===0?0:Math.max(0,down(al**t));
  let J=logY/2-logN/m, id=-1;
  for(const i of higherPick?[]:ids){
    const r=allRows[i];
    if(r.kind!=='o' && r.kind!=='l')throw new Error('Unexpected used support type '+r.kind);
    const v=Math.ceil(r.C*1e10)/1e10+r.c*ah/m+r.k*rh/2+r.L*(n-power)/m-logN/m;
    if(v<J){J=v;id=i;}
  }
  J=up(J);
  const selected=selectedSupport??(higherPick?higherPick(byte,box,ids):null);
  if(selected)J=selected.J;
  const R=selected?selected.R:al-(ah*ah+V-1)/12-11*J/6, v=sh-rl*rl;
  const H=Math.max(rl*rl+Math.min((1-V)*(1-sh),(1-V)*(1-sl)),
    1-(ah*ah+V)*v,2*Math.min(al*R,ah*R)-ah*ah*sh);
  const d=root(Math.min(V*v,1-H-al*al*Math.max(0,sl-rh*rh)));
  const core=mh*rh*root(sh)**m;
  const dk=k=>root(ah*ah*v*(k-1)/(m-1))**k;
  let score=core+d**n, higher=0;
  if(code===11||code===16){
    for(let k=2;k<=m;k++){
      const term=dk(k)*beta(k,m-k,d);
      score+=ah*rh*term;
      if(k>=3)higher+=term;
    }
  }
  const dist=Math.max(0,al-rh,rl-ah), pg=Math.max(0,1-ah*rh,al*rl-1);
  const gap=Math.max(rl*rl-sh,1-sh*(ah*ah+V),dist*dist-(ah*ah+V-1)*(1-sl),pg*pg-V*v);
  let margin,panels=0;
  switch(code){
  case 1: margin=Math.max(al*al-m*U,gap);break;
  case 2: margin=Math.max(1-(ah*ah+V),1-sh*(ah*ah+V));break;
  case 3: margin=Math.max(-J,-2*J-logS);break;
  case 4:case 5:margin=gap;break;
  case 7:case 8:margin=R-rh;break;
  case 11:margin=1-score;break;
  case 13:{
    const aa=al*al*sl;
    const at=aa===0?(H>0?1:0):Math.min(1,Math.max(0,(H+aa)/(2*aa)));
    const arg=Math.round(64*at)/64;
    panels=Math.round(64*arg);margin=-(1-H*arg-aa*arg*(1-arg));break;
  }
  case 14:{
    const A=al*al*sl;
    let kap=Math.min(root(V*sh),root(1-H));
    const flags=process.env.BORCEA_PANEL_EXTRAS??'';
    if(flags.includes('g'))kap=Math.min(kap,1-A/(4*al+2));
    if(flags.includes('e')){
      const theta=(t-1)/(2*n**((2-t)/t));
      kap=Math.min(kap,(1-theta/m)*(1-(1-1/t)*(1-sh)));
    }
    let left=kap**m+m*core/n;
    if(flags.includes('2'))left=Math.min(left,root(sh)**m*root(Math.exp(2/t)/n+(m*rh/n)**2));
    if(flags.includes('3'))left=Math.min(left,root(sh)**m/n*(Math.exp(1/t)*(1+t/(t+1)*m*mh)+m*rh*mh));
    const cb=Math.min(root(sh),sh*(m/(m-1))**((m-1)/2));
    const ce=Math.min(1,sh*(m/(m-1))**(m-1));
    for(const N of [1,2,4,8,16,32,64]){
      let total=left;
      for(let j=0;j<N;j++){
        const l=j/N,u=(j+1)/N,dx=Math.max(0,1-ah*u);
        let v0=0,v1=0,v2=0,v3=0;
        for(const [x,w] of [[l,(2*l+u)/(6*N)],[u,(l+2*u)/(6*N)]]){
          const b=Math.max(0,1-H*x-A*x*(1-x)), e=1-x*(1-kap);
          const a=(m-1)/2;
          v0+=w*b**a;v1+=w*e**(m-1);
          v2+=w*Math.max(0,(m*b-dx*dx)/(m-1))**a;
          v3+=w*Math.max(0,(m*e-dx)/(m-1))**(m-1);
        }
        total+=m*ah*ah*Math.min(cb*v0,ce*v1,sh*v2,sh*v3);
      }
      margin=1-total;
      if(margin>1e-9){panels=N;break;}
    }
    if(n===6){
      panels=sexticMesh(box,V,H);
      if(!panels)throw new Error('Could not certify a sextic mesh');
    }
    break;
  }
  case 15:margin=tm>0?Math.max(-V,gap):-1;break;
  case 16:{
    const minRe=Math.max(-1,m*rl-(m-1),(m*m*rl*rl+Math.max(0,tm)-(m-1)**2)/(2*m*rl));
    const realVar=Math.min((m-1)*(1-rl)**2,(1-rl)*(rh-minRe));
    const L2=m/2*(sl-rh*rh-2*realVar), Haa=H+al*al*sl;
    const ep=root(2*(1-Haa/(2*ah*rh)));
    const K=n*al*rl*integral(2,m-2,1-ah*rh);
    const kd=n*ah*rh*ep*(3*integral(2,m-2,d)+(m-2)*ah*rh*integral(3,m-3,d));
    const signed=core+d**n+ah*ah*m/2*v*kd+ah*rh*higher-al*al*K*L2;
    margin=Math.min(L2,Haa,1-signed);break;
  }
  case 17:{
    const disp=Math.max(0,al*sl-rh,rl-ah*sh);
    const loss=V>0?m*disp*disp/(2*sh*V):0;
    const df=1-sl, lower=tm>0?Math.max(0,al-rh-df)*Math.sqrt(tm)*(1+Math.sqrt(tm)):0;
    const better=Math.max(loss,m/2*Math.max(0,lower-df*df));
    const gap=Math.max(0,al-(U+ah*ah)*rh/2,(1+al*al)*rl/2-ah);
    const C=n/(m*m)*Math.max(0,m*U-al*al),arg=Math.min(1,36/(n*n*Y))-1;
    const herm=1/2+arg/6+arg*arg/24+arg**3/120;
    const gamma=C>0?m*herm*(n/m)**2*gap*gap/C:0;
    let sum=1,term=1;
    for(let j=0;j<=32;j++){
      margin=n*n*(1+gamma)*sum-(Y*sh)**m;
      if(margin>1e-8){panels=j;break;}
      term*=better/(j+1);sum+=term;
    }
    break;
  }
  case 20:margin=Math.max(-J,-2*J-logS);break;
  case 22:{
    const u=al>1?Math.min(n-1/scale,down(al**t)):ah<1?up(ah**t):1;
    margin=ml**11-(u*((n-u)/m)**m)**7;
    break;
  }
  case 23:margin=rl-(n<=13?99999/100000:999999/1000000);break;
  default:
    if(!options.allowFallback)throw new Error('Unsupported scalar rule '+code);
    margin=-Infinity;
  }
  const req=[3,7,8,9,11,13,14,16,20].includes(code);
  return {code,U,logY,logS,power,J,id,panels,margin,
    ...(selected?{path:req?selected.path.map(([k,i])=>2*i+(k==='d'?1:0)):[]}: {})};
}
const domainRows=new Map();
function fullCatalogue(b){
  const key=b[0]+','+b[1];
  if(!domainRows.has(key)){
    const ids=allRows.filter(r=>{
      const scale=['d','D','o'].includes(r.kind)?64:128;
      return r.i/scale<=b[0] && b[1]<=r.j/scale;
    }).map(r=>r.id);
    domainRows.set(key,ids);
  }
  return domainRows.get(key);
}
return {proposal,support:higherPick,fullCatalogue,U0,logN};
}

function main() {
const [prefix,out,degree='5']=process.argv.slice(2);
if(!prefix)throw new Error('Expected a completed source register');
const n=Number(degree),{proposal,fullCatalogue,U0,logN}=makeProposer(prefix,n);
const result=[], stats={}, worst={}, failed=[];
const rescue=Number(process.env.BORCEA_RESCUE_DEPTH??0), rescued=[];
function repair(b,depth,metadata){
  if(++metadata.nodes>250000)return false;
  const ids=fullCatalogue(b);
  for(const code of [22,1,2,3,7,11,13,15,16,17,14]){
    const candidate=proposal(code,b,ids);
    // Rule 16 requires a positive marked lower bound and positive radial lower bound.
    if(code===16 && !(b[0]>0&&b[2]>0&&b[1]*b[3]<=1))continue;
    if(candidate.margin>1e-10){metadata.leaves++;return true;}
  }
  if(depth===0)return false;
  const [al,ah,rl,rh,sl,sh,ml,mh]=b;
  const widths=[ah-al,2*(rh-rl),2*(sh-sl)],wm=mh-ml;
  const axis=wm>2*Math.min(...widths)&&wm>.0003?3:widths.indexOf(Math.max(...widths));
  const midpoint=(b[axis*2+1]+b[axis*2])/2,lo=b.slice(),hi=b.slice();
  lo[axis*2+1]=midpoint;hi[axis*2]=midpoint;
  return repair(lo,depth-1,metadata)&&repair(hi,depth-1,metadata);
}
decode(prefix,(byte,box,ids,leafIndex)=>{
  const p=proposal(byte,box,ids);
  stats[p.code]=(stats[p.code]||0)+1;
  if(!(p.code in worst)||p.margin<worst[p.code])worst[p.code]=p.margin;
  if(!(p.margin>0)){
    const metadata={nodes:0,leaves:0};
    if(rescue && repair(box,rescue,metadata))rescued.push({leafIndex,...metadata});
    else failed.push({box,...p});
  }
  result.push(p);
});
console.log(JSON.stringify({stats,worst,errors:failed.length,first:failed.slice(0,2),
  ...(rescue?{rescued:rescued.length,extraLeaves:rescued.reduce((s,x)=>s+x.leaves-1,0)}:{})}));
if(out)fs.writeFileSync(out,JSON.stringify({degree:n,scale,U0,logN,leaves:result.map(({margin,...p})=>p)}));
if(failed.length)process.exitCode=1;
}
module.exports={makeProposer,scale};
if(require.main===module)main();
