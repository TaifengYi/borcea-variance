import {compress,integer} from './cover-boxes.mjs';
import fs from 'node:fs';
import {panelLeaf} from './centroid-panel-leaf.mjs';
const argv=process.argv.slice(2),n=+argv[0],m=n-1,k=+(argv[1]||0);
const tol=1e-6, dy=65536;
const up=x=>Math.ceil((x+2e-9)*dy)/dy, down=x=>Math.floor((x-2e-9)*dy)/dy;
const logs=x=>up(Math.log(x));
const band=[24,30,39].find(x=>n<=x);
const rn=[8,32,64].map(g=>({g,rows:JSON.parse(fs.readFileSync('.lake/UniformLp'+band+'g'+g+'.json','utf8'))}));
const rc=name=>[...fs.readFileSync('Borcea/'+name+'.lean','utf8').matchAll(/⟨([-\d.]+), ([-\d.]+), ([-\d.]+), ([-\d.]+)⟩/g)].map(x=>x.slice(1).map(Number));
const cri=rc('CriticalRayUniformCoeffs').concat(rc('CriticalRayUniformTailCoeffs'),rc('CriticalRayUniformHighCoeffs'));
const readCaps = name=>[...fs.readFileSync('Borcea/'+name+'.lean','utf8').matchAll(/,(\d+)\/1048576⟩/g)].map(w=>+w[1]/1048576);
const fl=readCaps('SeventeenFineLogData'),wl=readCaps('CentroidWideLogData'),fo=readCaps('SeventeenFineOffsetData'),wo=readCaps('CentroidWideOffsetData');
const q=17/7, u0=up((((n-1)**(q/2)+(n-1)**(1-q/2))/n)**(2/q)+.00102), massLo=k ? 2**(-k) : 0, massHi=k ? 2**(1-k) : 1/32;
const slabData=[...fs.readFileSync('Borcea/Sextic1710SlabData.lean','utf8').matchAll(/row (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)/g)].map(w=>w.slice(1).map(Number));
const row=slabData.filter(w=>w[0]/65536<=massLo).at(-1);
const U=row?Math.min(u0,up(1+row[5]/1000000000/n)):u0;
const F=1-22/49*(9/25)/m, V=up((m-1)/m*U), logN=down(Math.log(n));
const stat={};const used={};let depth=0;
function test(b){
  const [al,ah,rl,rh,sl,sh]=b,v=sh-rl*rl;
  if(v< -tol||sh*(ah*ah+V)<1-tol||(ah*ah+V-1)*(1-sl)<Math.max(0,al-rh,rl-ah)**2-tol||V*v<Math.max(0,1-ah*rh,al*rl-1)**2-tol)return {mode:'feas'};
  const vv=Math.max(0,v),dd=Math.sqrt(V*vv)+2**(-39),bb=ah*Math.sqrt(vv)+2**(-39);
  if(dd<1 && bb/(1-dd)<1 && 2*V*dd**(m-1)+2*ah**3/((m-1)*(1-dd)**3*(1-bb/(1-dd))**2)<1-tol)return {mode:'feas'};
  const p=Math.min(massHi,2*ah),lc=logs(sh),y=n/m*(U+ah**2);
  let jx=up(y),J=logs(jx)/2-logN/m,js='jen',xi=0;
  if(!process.env.NOWIDE && ah<=2){
    const i=ah<=.5?Math.max(0,Math.ceil(ah*1024)-1):Math.max(0,Math.ceil(ah*256)-1);
    const candidate=ah<=.5?fl[i]+(fo[i]-logN)/m:wl[i]+(wo[i]-logN)/m;
    if(candidate<J){J=candidate;js='wide';}
  }
  if(!process.env.NOORD)for(const {g,rows} of rn){
    const i=Math.floor(g*al+1e-10);
    if(ah*g>i+1+1e-12 || i>=rows.length) continue;
    for(let j=0;j<1;j++){const [C,d,k,L,e]=rows[i][j]; if(d<0 || k<0 || L<0)continue; const cap= Math.max(0,up(C+.00025)+d*ah/m+k*rh/2+L*(n-Math.max(0,down((i/g)**e)))/m-logN/m);
      if(cap<J){J=cap;js='ordinary';xi=g*10000+i;}
    }
  }
  J=up(J);
  const diff=J*m, loss=Math.max(0,al*sl-rh,rl-ah*sh)**2/(2*sh*V);
  if((lc+2*J)<loss-tol)return {mode:'loss',js,xi,J,lc,jx};
  const D=2*sh*Math.max(0,lc+2*J);
  const nGeom=Math.max(al*al+rl*rl-Math.max(0,ah**2+V-1)*(1-sl),1+al*al*rl*rl-V*v);
  const nRad=rl**2+(al*sl)**2-V*D;
  const Rlog=al-(ah**2+V-1)/12-11/6*J;
  const RG=nGeom>0?nGeom/(2*ah):-1;
  const RS=nRad>0 && ah*sh>0?nRad/(2*ah*sh):-1;
  let E=-1,cid=-1,side=0;
  if(!process.env.NOCRIT && al>=.25 && ah<=2){
    let start,finish;
    if(ah<=2){start=Math.floor(al*128+1e-10);finish=Math.ceil(ah*128-1e-10)-1;}
    else if(al>=2){start=256+Math.floor(al*16+1e-10)-32;finish=256+Math.ceil(ah*16-1e-10)-1-32;}
    if(start===finish && start!==undefined)for(let j=0;j<2;j++){
      const [C,d,e,l]=cri[2*start+j-64];const f=C+Math.min(d*al,d*ah)+Math.min(e*sl,e*sh)-l*(1.01-(328/625)*(.4)/m);
      if(f>E){E=f;cid=start;side=j;}
    }
  }
  const R=Math.max(-1,Rlog,RG,RS,E);
  const block={js,xi,J,lc,jx,cid:R===E?cid:-1,side};
  if(rh<R-tol) return {mode:'signed',...block};
  const H=Math.max(rl*rl+Math.min((1-V)*(1-sl),(1-V)*(1-sh)),1-(ah*ah+V)*v,2*Math.min(al*R,ah*R)-ah*ah*sh);
  const power=(5/8)*sh+(3/8)*(sh**2+D);
  const K=up(Math.min(Math.sqrt(V*sh),Math.sqrt(Math.max(0,1-H)),F**(7/11)*Math.min(power,sh)**(4/11)));
  if(K>=1)return;
  const diffK=1-K, base=K**m+ m/n*p*rh*Math.sqrt(sh)**m;
  
  const pan=panelLeaf({L:m,H:m,P:p,al,ah,rh,sl,sh,curvature:H,K,id:0,bCode:0});
  if(pan!==undefined)return {mode:'pan',...block,K,N:4*2**((pan-2147483648)/33554432)};
}
function split(b,j){const i=j*2,l=b.slice(),r=b.slice();l[i+1]=r[i]=(b[i]+b[i+1])/2;return [l,r]}
const cache=new Map();
const T=b=>{const key=b.join(',');let v=cache.get(key);if(v===undefined){v=test(b)||null;cache.set(key,v);}return v;};
function merit(b,d){if(T(b))return 1;if(!d)return 0;return .5*Math.max(...[0,1,2].map(i=>split(b,i).reduce((q,s)=>q+merit(s,d-1),0)))}
function go(b,d){
  const t=T(b);depth=Math.max(depth,d);
  if(t){const q=t.mode;stat[q]=(stat[q]||0)+1;if(t.xi)used[t.xi]=true;return {t};}
  if(d>=50)throw Error('Uncovered '+JSON.stringify(b));
  const widths=[b[1]-b[0],.22*(b[3]-b[2]),2.1*(b[5]-b[4])], w=Math.max(...widths);
  const v=widths.map((x,i)=>x<w/64?-1:split(b,i).reduce((s,c)=>s+merit(c,1),0)+.16*x/w), axis=v.indexOf(Math.max(...v)), [l,r]=split(b,axis);
  return {axis,l:go(l,d+1),r:go(r,d+1)};
}
try{
 const tree=go([0,8,0,1,0,1],0);console.log('PASS',n,k,U,V,depth,stat,Object.keys(used).length);
 if(argv.includes('--pack')){
    const tokens=[];
    function flatten(node){if(node.t){tokens.push('0');return;}flatten(node.l);flatten(node.r);tokens.push(['a','r','s'][node.axis]);}
    flatten(tree);
    const {regions,words}=compress(tokens,[0,8,0,1,0,1],b=>test(b)?0:undefined);
    const cells=regions.map(({b})=>({b:b.map(integer),w:test(b)}));
    const output={n,k,U,V,u0,massLo,massHi,logN,cells,words};
    const file='.lake/middle-packed-'+n+'-'+k+'.json';
    fs.writeFileSync(file,JSON.stringify(output));console.log(file,cells.length);
  }
  if(argv.includes('--write'))fs.writeFileSync('.lake/middle-panel-'+n+'-'+k+'.json',JSON.stringify({n,k,U,V,u0,massLo,massHi,logN,tree}));
}catch(e){console.log('FAIL',n,k,U,V,stat,e.message);}



