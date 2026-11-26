// Search for certificates of the ordinary support on a permitted angular sector.
const fs=require('node:fs');
const [source,nText,loText,destination]=process.argv.slice(2);
const n=Number(nText),m=n-2,lower=Number(loText),scale=2**24;
const snap=x=>Math.round(x*scale)/scale;
const down=x=>Math.floor(x*scale)/scale;
const up=x=>Math.ceil(x*scale)/scale;
const clamp=(x,l,h)=>Math.min(h,Math.max(l,x));
function minimum(l,h,A,B,w) {
  const points=[[A,clamp(A*w,l,h)],[B,clamp(B*w,l,h)],[clamp(l*w,A,B),l],[clamp(h*w,A,B),h]];
  const val=([a,y])=>Math.max(0,(a-y*w)**2+y*y*(1-w*w));
  return points.reduce((p,q)=>val(p)<val(q)?p:q);
}
function propose(row) {
  const {A,B,k,d,L,ell,C,p,q}=row, e=p/q, budget=p===41?1.01*n:n;
  function cost(a,y,w){return Math.max(0,(a-y*w)**2+y*y*(1-w*w))**(e/2);}
  function radialFloor(l,h,w,c){
    const [a,y]=minimum(l,h,c*A,c*B,w).map(snap);
    const s1=2*(a-y*w),s2=2*(y-a*w);
    const sq0=Math.min(s1*c*A,s1*c*B)+Math.min(s2*l,s2*h)-(a*a+y*y-2*a*y*w);
    return {a,y,power:Math.max(0,down((Math.sqrt(Math.max(0,sq0))/(c===1?1:m))**e-1e-11))};
  }
  function bad(l,h,w){
    const t1=radialFloor(l,h,w,1),t2=radialFloor(l,h,w,2),aPower=Math.max(0,down(A**e-1e-11));
    return aPower+t1.power+m*t2.power>budget+1e-9?{t1,t2,aPower,w}:null;
  }
  function endpoint(l,h,v) {
    function opts(y){
      // Optimize the physical mark just to choose the tangent direction.
      let al=A,ah=B;
      for(let i=0;i<14;i++){
        const a=(al+ah)/2,sq=Math.max(1e-24,a*a+y*y-2*a*y*v);
        if(d-L*e*(a-y*v)*sq**(e/2-1)>0)al=a;else ah=a;
      }
      const a=(al+ah)/2;
      return {a,value: Math.log(y)-k*v/y+ell*(1-2*v*v)/y**2+d*(a-y*v)-L*cost(a,y,v)};
    }
    let l0=l,h0=h;
    for(let i=0;i<13;i++){
      const y1=(2*l0+h0)/3,y2=(l0+2*h0)/3;
      if(opts(y1).value>opts(y2).value)h0=y2;else l0=y1;
    }
    let best;
    for(const y0 of [l,h,(l0+h0)/2]){
      const y=snap(y0),a=opts(y0).a,rootSq=Math.max(1e-24,a*a+y*y-2*a*y*v),rad=Math.sqrt(rootSq);
      const α=Math.trunc(clamp((a-y*v)/rad,-1,1)*(scale-2))/scale;
      const γ=down(Math.max(0,y*(1-v*v)/rad)*(1-3/scale));
      const rt=Math.max(1/scale,snap(rad**(1/q))),log=up(Math.log(y)+1e-10);
      const d1=-k*v,d2=ell*(1-2*v*v);
      const invY=d1>=0?-d1/(l*h):-d1/y**2;
      const invC=d1>=0?d1*(l+h)/(l*h):2*d1/y;
      const sqY=d2>=0?-d2*(l+h)/(l*l*h*h):-2*d2/y**3;
      const sqC=d2>=0?d2*(l*l+l*h+h*h)/(l*l*h*h):3*d2/y**2;
      const t=L*e*rt**(p-q);
      const va=d-t*α,vy=1/y+invY+sqY-d*v-t*(γ-α*v);
      const cap=log-1+invC+sqC+L*(e-1)*rt**p+Math.max(va*A,va*B)+Math.max(vy*l,vy*h);
      if(!best||cap<best.cap)best={cap,h:y,log,rt,α,γ};
    }
    return best;
  }
  let nodes=0,tests=0;
  function search(l,h,depth){
    const empty=bad(l,h,1);
    if(empty){nodes++;return {empty};}
    let guard=null,ss=-1,tt=1;
    if(bad(l,h,-1)){
      for(let i=0;i<18;i++){const w=(ss+tt)/2;if(bad(l,h,w))ss=w;else tt=w;}
      guard=bad(l,h,ss);
    }
    function angular(u,v,eu,ev,level){
      const err=ell*(v-u)**2/(2*l*l);
      if(Math.max(eu.cap,ev.cap)+err < C-2e-9)return [u,v,eu,ev];
      if(level>6 || Math.max(eu.cap,ev.cap)>=C-2e-9)return null;
      const mid=(u+v)/2,em=endpoint(l,h,mid);
      const a=angular(u,mid,eu,em,level+1);
      if(!a)return null;
      const b=angular(mid,v,em,ev,level+1);
      return b?[a,b]:null;
    }
    const ang=angular(ss,1,endpoint(l,h,ss),endpoint(l,h,1),0);
    if(ang){nodes++;tests+=JSON.stringify(ang).match(/"cap"/g).length;return {guard,ang};}
    if(depth>=28)throw new Error('uncovered '+JSON.stringify({row:row.id,l,h,ss}));
    const mid=(l+h)/2;
    return {lo:search(l,mid,depth+1),hi:search(mid,h,depth+1)};
  }
  const tree=search(lower,45,0);
  return {tree,nodes,tests};
}
const out=[];let nodes=0,tests=0,failed=[];
for(const line of fs.readFileSync(source,'utf8').trim().split(/\r?\n/)){
  const [id,kind,l,r,C,d,k,L,ell]=line.split(',');
  if(!['l','t','T'].includes(kind))continue;
  const capped=Math.ceil(Number(C)*1e10)/1e10;
  const row={id:+id,kind,A:+l/128,B:+r/128,C:capped,d:+d,k:+k,L:+L,ell:+ell,p:kind==='T'?41:11,q:kind==='T'?25:7};
  try{const result=propose(row);nodes+=result.nodes;tests+=result.tests;out.push({row,tree:result.tree});}
  catch(e){failed.push(String(e));}
}
if(destination)fs.writeFileSync(destination,JSON.stringify(out));
if(failed.length)process.exitCode=1;
process.stdout.write(JSON.stringify({rows:out.length,nodes,angularTests:tests,failed:failed.length,examples:failed.slice(0,5)})+'\n');
