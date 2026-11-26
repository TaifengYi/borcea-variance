// Export the dyadic rectangle bank and its ordinary-ray and log witnesses.
// All generated accepts, cover and support assertions are replayed by Lean.
const fs = require('node:fs');
const {generate} = require('./ordinary-ray-cover.cjs');
const n = Number(process.argv[2]);
const runtimeOnly=process.argv.includes('--runtime-only');
const supportOnly=process.argv.includes('--support-only');
const providerFlag=process.argv.find(x=>x.startsWith('--providers='));
const providerSet=providerFlag?new Set(providerFlag.slice(12).split(',').map(Number)):null;
if (!Number.isInteger(n) || n<24 || n>39) throw Error('Expected degree 24–39');
const prefix='MiddlePanels'+n;
const ns='Borcea.LowDegreeCover.MiddlePanels.Degree'+n;
const dir='Borcea/'+prefix;
fs.mkdirSync(dir,{recursive:true});
function readStage(degree,k){
  const smaller='.lake/middle-pruned-'+degree+'-'+k+'.json';
  const file=process.argv.includes('--pruned')&&fs.existsSync(smaller)?smaller:'.lake/middle-packed-'+degree+'-'+k+'.json';
  return JSON.parse(fs.readFileSync(file));
}
const stages=Array.from({length:6},(_,k)=>readStage(n,k));
const band=n===24?24:n<=30?30:39;
const rowsByG=Object.fromEntries([8,32,64].map(g=>[g,JSON.parse(fs.readFileSync('.lake/UniformLp'+band+'g'+g+'.json'))]));
const scale=2**16, grid=2**32;
const up=x=>Math.ceil((x+2e-9)*scale)/scale;
const down=x=>Math.floor((x-2e-9)*scale)/scale;
const rat=(x,d=scale)=>'('+Math.round(x*d)+'/'+d+')';
const read=stages.flatMap(s=>s.cells.map(c=>c.w));
const ordIDs=[...new Set(read.filter(w=>w.js==='ordinary').map(w=>w.xi))].sort((a,b)=>a-b);
const ordMap=new Map(ordIDs.map((x,i)=>[x,i]));
const providers=new Map();
for(let d=n+1;d<=Math.min(37,band);d++){
  if(providerSet&&!providerSet.has(d))continue;
  const source=Array.from({length:6},(_,k)=>readStage(d,k).cells);
  const ids=[...new Set(source.flat().filter(c=>c.w.js==='ordinary').map(c=>c.w.xi))].sort((a,b)=>a-b);
  ids.forEach((id,i)=>{if(ordMap.has(id)&&!providers.has(id))providers.set(id,[d,i]);});
}
if (!ordIDs.length) throw Error('Expected at least one ordinary support');
const lower=Math.floor((6/band)*2**20)/2**20;
const input='.lake/MiddleOrd'+n+'.csv', output='.lake/MiddleOrd'+n+'.json';
fs.writeFileSync(input,ordIDs.map(id=>{
  const g=Math.floor(id/10000), i=id%10000;
  const [C,d,k,L]=rowsByG[g][i][0];
  return [id,'o',64*i/g,64*(i+1)/g,up(C+.00025),d,k,L].join(',');
}).join('\n'));
const run=generate(input,lower,output);
if(run.failed)throw Error(JSON.stringify(run));
const rays=JSON.parse(fs.readFileSync(output));
function rayTree(t) {
  if (!t.t) return rayTree(t.left)+' '+rayTree(t.right)+' *';
  const [h,l,r,p]=t.t;
  return [h,l,r].map(x=>Math.round(x*2**20)).concat(p?1:0).join(',');
}
const ordLines=[],ordNames=[],runtimeOrd=[],runtimeStages=[];
for(const item of rays){
  const r=item.row,g=Math.floor(r.id/10000),k=r.id%10000;
  const mass=Math.max(0,down((k/g)**(11/7)));
  const name='ord'+ordMap.get(r.id);
  const vec=[r.k,r.d,r.L].map(x=>Math.round(x*scale)).concat(Math.round(r.C*1e10),
    ...[r.A,r.B].map(x=>Math.round(x*scale)),Math.round(lower*2**20),Math.round(mass*scale));
  ordLines.push('private def '+name+' : UniformInverseRows.Row := middleOrdinary% "'+vec.join(',')+
    '" "'+rayTree(item.positive)+'" "'+rayTree(item.negative)+'"');
  runtimeOrd.push('O|'+vec.join(',')+'|'+rayTree(item.positive)+'|'+rayTree(item.negative));
  ordNames.push(name);
}
if(ordNames.length!==ordIDs.length)throw Error('Missing ordinary support witness');
const logIDs=new Map(),logLines=[];
function logIndex(x,l){
  const key=x+','+l;
  if(!logIDs.has(key)){logIDs.set(key,logIDs.size);logLines.push(Math.round(x*grid)+','+Math.round(l*scale));}
  return logIDs.get(key);
}
const chunks=(x,n)=>Array.from({length:Math.ceil(x.length/n)},(_,j)=>x.slice(j*n,j*n+n));
const join=(xs,f)=>xs.length===1?xs[0]:f(join(xs.slice(0,Math.floor(xs.length/2)),f),join(xs.slice(Math.floor(xs.length/2)),f),Math.floor(xs.length/2));
const head=(name,imports)=>imports.map(i=>'import Borcea.'+i).concat('','namespace '+ns+name,
  'open FiniteExclusions FiniteCells UniformBoxes FastCover','set_option maxRecDepth 200000','set_option maxHeartbeats 0','');
const array=(xs,k)=>'#[\n'+chunks(xs,k).map(g=>'  '+g.join(',')).join(',\n')+'\n]';
function geometryProof(s){
  const stack=[],axes=['a','r','s'],out=[];
  for(const word of s.words){
    const axis=axes.indexOf(word);
    if(axis<0){stack.push({row:word,count:1});continue;}
    const high=stack.pop(),low=stack.pop();stack.push({axis,low,high,count:low.count+high.count});
  }
  if(stack.length!==1)throw Error('Incomplete geometry');
  let serial=0;
  function tokens(t,xs){if(t.row!==undefined){xs.push(t.row);return;}tokens(t.low,xs);tokens(t.high,xs);xs.push(axes[t.axis]);}
  function cover(t,box){
    if(t.count<=40){
      const i=serial++,xs=[];tokens(t,xs);
      const root='⟨⟨'+box[0]+','+box[1]+'⟩,⟨'+box[2]+','+box[3]+'⟩,⟨'+box[4]+','+box[5]+'⟩,⟨0,'+Math.round(s.massHi*grid)+'⟩⟩';
      out.push('private noncomputable def tile'+i+' : Tree := centroidTree% "'+xs.join(' ')+'"',
        'private theorem cover'+i+' : FastCover.check (fun j=>(boxes.get j).region) tile'+i+' '+root+'=true := by decide +kernel');
      return 'cover'+i;
    }
    const j=2*t.axis, l=[...box],r=[...box];l[j+1]=r[j]=Math.floor((box[j]+box[j+1])/2);
    return '(Bool.and_eq_true_iff.mpr ⟨'+cover(t.low,l)+','+cover(t.high,r)+'⟩)';
  }
  const proof=cover(stack[0],[0,8*grid,0,grid,0,grid]);
  out.push('private theorem geometry : stage.geometry=true := '+proof);
  return out;
}
const generated=new Map();
function write(file,s,where=''){
  const text=s.concat('','end '+ns+where,'').join('\n');
  const data=file==='Precheck'?text:text.replace(/^(private )?def /gm,'$1noncomputable def ');
  generated.set(file,data);
  if(runtimeOnly||n<37||!['SupportData','SupportChecked','Stage0'].includes(file))return;
  const target=dir+'/'+file+'.lean';
  if(!fs.existsSync(target)||fs.readFileSync(target,'utf8')!==data)fs.writeFileSync(target,data);
}
const U0=stages[0].u0;
const sumEnabled=process.argv.includes('--sums');
const sumDefinitions=[],sumNames=stages.map(()=>[]),sumGroup=(j)=>'MiddleSums'+n+'Part'+Math.floor(j/300);
function packRow(raw){
  const [r,k,i,l,c,side,j,f,...grid]=raw.split(',').map(BigInt);
  let word=0n;
  function put(value,offset,width){
    if(value<0n||value>=(1n<<BigInt(width)))throw Error('Packed field outside range: '+raw);
    word|=value<<BigInt(offset);
  }
  const zig=x=>x>=0n?2n*x:-2n*x-1n;
  put(r,0,2);put(k,2,2);put(i,4,16);put(l,20,16);put(c,36,8);put(side,44,1);
  put(zig(j),45,32);put(zig(f),77,32);
  if(r===3n){
    const [N,mask,...coeff]=grid;
    put(N,110,10);put(mask,120,512);
    coeff.forEach((x,i)=>put(i<3?zig(x):x,632+64*i,64));
  }
  return word.toString();
}
const criticalRows=['CriticalRayUniformCoeffs','CriticalRayUniformTailCoeffs','CriticalRayUniformHighCoeffs']
  .flatMap(name=>[...fs.readFileSync('Borcea/'+name+'.lean','utf8').matchAll(/⟨([-\d.]+), ([-\d.]+), ([-\d.]+), ([-\d.]+)⟩/g)].map(x=>x.slice(1).map(Number)));
function panelWitness(s,b,w,N=w.N){
  const [al,ah,rl,rh,sl,sh]=b.map(x=>x/grid), V=s.V, m=n-1, e=m-1, K=w.K;
  const variance=sh-rl*rl, scatter=2*sh*Math.max(0,w.lc+2*w.J);
  const geom=Math.max(al*al+rl*rl-Math.max(0,ah*ah+V-1)*(1-sl),1+al*al*rl*rl-V*variance);
  const radial=rl*rl+(al*sl)**2-V*scatter;
  const log=al-(ah*ah+V-1)/12-11*w.J/6;
  let critical=-1;
  if (w.cid>=0){
    const [C,d,f,L]=criticalRows[2*w.cid+w.side-64];
    critical=C+Math.min(d*al,d*ah)+Math.min(f*sl,f*sh)-L*(1.01-(328/625)*.4/m);
  }
  const R=Math.max(-1,log,geom>0&&ah>0?geom/(2*ah):-1,
    radial>0&&ah*sh>0?radial/(2*ah*sh):-1,critical);
  const H=Math.max(rl*rl+Math.min((1-V)*(1-sl),(1-V)*(1-sh)),
    1-(ah*ah+V)*variance,2*Math.min(al*R,ah*R)-ah*ah*sh);
  const A=al*al*sl, beta=Math.min(Math.sqrt(sh),(m/e)**(e/2)*sh), linear=Math.min(1,(m/e)**e*sh);
  const unit=2**40;
  const coefficients=[-(H+A)/N,A/(N*N),(K-1)/N,ah/N,m*beta,m*linear,m*sh]
    .map((x,i)=>Math.ceil(x*unit)+(i<4?1:2048));
  const [ga,gb,gl,gd,wb,wl,wr]=coefficients.map(BigInt);
  const S=1n<<40n,M=BigInt(m),E=BigInt(e),clip=x=>x>0n?x:0n;
  const mul=(x,y)=>x*y/S+1n;
  function pow(x,k){
    if(k===0)return S;
    const half=pow(x,k>>1),sq=mul(half,half);
    return k%2===0?sq:mul(sq,x);
  }
  function sqrt(x){
    if(x<2n)return x;
    let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));
    for(;;){const b=(a+x/a)>>1n;if(b>=a)return a;a=b;}
  }
  let mask=0n;
  let total=0n;
  for(let j=0;j<N;j++){
    const end=(j+1)/N,d=Math.max(0,1-ah*end);
    function point(t){
      const q=1-H*t-A*t*(1-t), l=1-(1-K)*t;
      return [beta*Math.max(0,q)**(e/2),linear*Math.max(0,l)**e,
        sh*Math.max(0,(m*q-d*d)/e)**(e/2),sh*Math.max(0,(m*l-d)/e)**e];
    }
    const left=point(j/N),right=point(end);
    const values=left.map((x,k)=>(3*j+1)*x+(3*j+2)*right[k]);
    const best=values.indexOf(Math.min(...values));
    mask |= BigInt(best) << BigInt(2*j);
    const dist=clip(S-gd*BigInt(j+1));
    function val(i){
      const I=BigInt(i);
      let x=best%2===0?clip(S+ga*I+gb*I*I):clip(S+gl*I);
      if(best===2)x=clip(M*x*S-dist*dist)/(E*S)+1n;
      if(best===3)x=clip(M*x-dist)/E+1n;
      if(best%2===1)return pow(x,e);
      const q=pow(x,e>>1);
      return e%2===0?q:mul(q,sqrt(x*S)+1n);
    }
    total+=(best===0?wb:best===1?wl:wr)*(BigInt(3*j+1)*val(j)+BigInt(3*j+2)*val(j+1));
  }
  const score=K**m+m/(m+1)*Math.min(s.massHi,2*ah)*rh*(Math.sqrt(sh)+2e-12)**m+
    ah*ah*Number(total)/Number(6n*BigInt(N*N)*S*S);
  if(score>=1-1e-10){
    if(N>=256)throw Error('quad refinement exhausted '+JSON.stringify({b,w,score,H,N}));
    return panelWitness(s,b,w,2*N);
  }
  return {witness:[N,mask,...coefficients],total};
}
for(const s of stages){
  const path='.Stage'+s.k, name='Stage'+s.k, src=head(path,[prefix+'.SupportData']);
  const witnessEntries=s.cells.map(({b,w},i)=>{
    if(w.mode==='feas')return '0,0,0,0,0,0,0,0';
    const sh=b[5]/grid, ilog=logIndex(sh,w.lc);
    const kind=w.js==='jen'?1:w.js==='wide'?0:2;
    const idx=kind===1?logIndex(w.jx,up(Math.log(w.jx))):kind===2?ordMap.get(w.xi):0;
    const cid=w.cid??-1,critical=cid<0?0:cid-31;
    const rule={loss:1,signed:2,pan:3}[w.mode];
    const sum=rule===3?panelWitness(s,b,w):null;
    if(sum&&sumEnabled){
      const [N,mask,...g]=sum.witness, key='s'+s.k+'r'+i;
      sumNames[s.k][i]='Borcea.PanelSum.Middle'+n+'.'+key;
      sumDefinitions.push('def '+key+' : Verified := ⟨⟨⟨'+g.join(',')+'⟩,'+(n-1)+','+N+','+mask+','+sum.total+'⟩,by decide +kernel⟩');
    }
    return [rule,kind,idx,ilog,critical,w.side??0,Math.round(w.J*scale),Math.round((w.K||0)*scale),
      ...(sum?sum.witness:[])].join(',');
  });
  const banks=[],parts=chunks(s.cells,12);
  runtimeStages.push('S|'+[n,...[s.U,s.V,s.logN,s.massLo,s.massHi,U0].map(x=>Math.round(x*scale))].join(','),
    ...s.cells.map((c,i)=>'C|'+c.b.join(',')+'|'+witnessEntries[i]),'T|'+s.words.join(' '));
  for(const [j,cells] of parts.entries()){
    const start=12*j, data=cells.map(({b},i)=>[packRow(witnessEntries[start+i]),...b,0,Math.round(s.massHi*grid)].join(','));
    src.push('def bank'+j+' : Bank := fastCoverBank% '+start,...chunks(data,3).map(row=>'  "'+row.join(' ')+'"'));
    banks.push({start,key:'bank'+j});
  }
  const bank=join(banks,(l,r)=>({key:'(.join '+r.start+' '+l.key+' '+r.key+')',start:l.start}));
  src.push('def boxes : Bank := '+bank.key);
  src.push('def witness := packedWitness',
    'def subdivision : Tree := centroidTree%',...chunks(s.words,40).map(c=>'  "'+c.join(' ')+'"'),
    'def stage : Stage := ⟨'+[n,rat(s.U),rat(s.V),rat(s.logN),rat(s.massLo),rat(s.massHi),
      '⟨⟨0,'+8*grid+'⟩,⟨0,'+grid+'⟩,⟨0,'+grid+'⟩,⟨0,'+Math.round(s.massHi*grid)+'⟩⟩','boxes','subdivision','witness'].join(',')+'⟩');
  write(name,src,path);
}
if(runtimeOnly){
  fs.writeFileSync('.lake/MiddleOriginal'+n+'.txt',runtimeOrd.concat(logLines.map(x=>'L|'+x),runtimeStages).join('\n'));
  process.exit(0);
}
const data=head('',['MiddlePanelSyntax']);
const fresh=ordNames.map((name,i)=>({name,i})).filter(v=>!providers.has(ordIDs[v.i]));
const freshIndex=new Map(fresh.map((r,j)=>[r.i,j]));
const ordinaryGroups=chunks(fresh.map(r=>r.name),8),logGroups=chunks(logLines,24);
data.push(...fresh.map(r=>ordLines[r.i]));
for(const [j,g] of ordinaryGroups.entries())data.push('def ordinaryGroup'+j+' : Array UniformInverseRows.Row := '+array(g,8));
for(const [j,g] of logGroups.entries())data.push('def logGroup'+j+' : Array LogEntry := middleLogs% "'+g.join(' ')+'"');
for(const [name,type,groups] of [['ordinary','UniformInverseRows.Row',ordinaryGroups],['log','LogEntry',logGroups]]){
  if(!groups.length)continue;
  const expression=join(groups.map((_,i)=>name+'Group'+i),(l,r)=>'('+l+' ++ '+r+')');
  data.push('def '+(name==='log'?'logs':name)+' : Array '+type+' := '+expression);
}
data.push('def U₀ : ℚ := '+rat(U0));
write('SupportData',data);
const shared=[...new Set([...providers.values()].map(x=>x[0]))].sort((a,b)=>a-b);
const support=head('',[prefix+'.SupportData',...shared.map(d=>'MiddlePanels'+d+'.SupportChecked')]);
for(const [name,ctor,type,groups,span] of [['ordinary','ordBank','RowBank',ordinaryGroups,8],['log','logBank','ℕ→LogRow',logGroups,24]]){
  for(const j of groups.keys())support.push('private def '+name+'Checked'+j+' : '+type+' := '+
    ctor+' '+name+'Group'+j+' (by decide +kernel) (by decide +kernel)');
  const leaves=name==='ordinary'&&providers.size?ordIDs.map((id,i)=>{
    const source=providers.get(id),j=freshIndex.get(i);
    return {start:i,expr:source?'Degree'+source[0]+'.ordinaryRows '+source[1]:
      'ordinaryChecked'+Math.floor(j/8)+' '+j%8};
  }):groups.map((_,j)=>({start:j*span,expr:name+'Checked'+j+' (i-'+j*span+')'}));
  const tree=join(leaves,
    (l,r)=>({start:l.start,expr:'(if i<'+r.start+' then '+l.expr+' else '+r.expr+')'}));
  support.push('def '+name+'Rows : '+type+' := fun i => '+tree.expr);
}
write('SupportChecked',support);
if(supportOnly){
  if(n>=37)throw Error('Support-only overrides apply below degree 37');
  const erase=s=>s.replace(/^import [^\r\n]+\r?\n/gm,'');
  const checked=['import Borcea.MiddlePanelSyntax',...shared.map(d=>'import Borcea.MiddlePanels'+d+'.SupportChecked'),
    erase(generated.get('SupportData')),erase(generated.get('SupportChecked'))].join('\n');
  const target=dir+'/SupportChecked.lean';
  if(!fs.existsSync(target)||fs.readFileSync(target,'utf8')!==checked)fs.writeFileSync(target,checked);
  process.exit(0);
}
for(const s of stages){
  const namespace='.Stage'+s.k;
  const src=head(namespace,[prefix+'.Stage'+s.k,prefix+'.SupportChecked']);
  const parts=chunks(s.cells,12);
  src.push('private def criterion := leaf '+(n-1)+' '+rat(s.U)+' '+rat(s.V)+' '+rat(s.logN)+' ordinaryRows logRows witness');
  for(const [j,part] of parts.entries()){
    let proof='by decide +kernel';
    if(sumEnabled){
      const witness=join(part.map((_,i)=>sumNames[s.k][12*j+i]?'(.quadrature '+sumNames[s.k][12*j+i]+')':'.plain'),
        (l,r)=>'(.join '+l+' '+r+')');
      proof='verifyBank bank'+j+' '+witness+' (by decide +kernel)';
    }
    src.push('private theorem valid'+j+' : bank'+j+'.test criterion=true := '+proof);
  }
  const all=join(parts.map((_,j)=>'valid'+j),(l,r)=>'(Bool.and_eq_true_iff.mpr ⟨'+l+','+r+'⟩)');
  src.push('private theorem numeric : stage.numeric ordinaryRows logRows=true := '+all);
  src.push(...geometryProof(s));
  src.push('theorem verified : SlabExcludes '+(n-1)+' U₀ '+rat(s.massLo)+' '+rat(s.massHi)+' :=',
    '  stage.excludes U₀ ordinaryRows logRows (by decide +kernel) geometry numeric');
  write('Proof'+s.k,src,namespace);
}
const complete=head('',[...stages.map(s=>prefix+'.Proof'+s.k),'MiddleVarianceScanData']);
const smallRat=x=>x===0?'0':x===1?'1':'1/'+(1/x);
const normalized=(s)=>'(by simpa only ['+[s.massLo,s.massHi].map(x=>
  'show ('+Math.round(x*scale)+':ℚ)/65536='+smallRat(x)+' by norm_num').join(', ')+'] using Stage'+s.k+'.verified)';
complete.push('theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound '+n+' p := by',
  '  apply degreeBound_of_slabs '+(n-1)+' (by decide) (by decide) U₀ _',
  '    '+stages.map(normalized).join(' ')+' hp',
  '  intro z hz hv',
  '  norm_num only [Nat.cast_ofNat,show ('+(n-1)+':ℝ)+1='+n+' by norm_num]',
  '  exact (VarianceScan.variance_cap_'+n+' z hz hv).trans (by norm_num [U₀])');
write('Complete',complete);
if(n<37){
  const erase=s=>s.replace(/^import [^\r\n]+\r?\n/gm,'');
  const source=name=>erase(generated.get(name));
  const preserve=(name,text)=>{
    const path=dir+'/'+name+'.lean';
    if(!fs.existsSync(path)||fs.readFileSync(path,'utf8')!==text)fs.writeFileSync(path,text);
  };
  const checked=['import Borcea.MiddlePanelSyntax',...shared.map(d=>'import Borcea.MiddlePanels'+d+'.SupportChecked'),
    source('SupportData'),source('SupportChecked')].join('\n');
  const first=['import Borcea.'+prefix+'.SupportChecked',source('Stage0')].join('\n');
  const rest=['import Borcea.'+prefix+'.Proof0','import Borcea.MiddleVarianceScanData',
    ...stages.slice(1).flatMap(s=>[source('Stage'+s.k),source('Proof'+s.k)]),source('Complete')].join('\n');
  preserve('SupportChecked',checked);preserve('Stage0',first);preserve('Complete',rest);
}else{
  const erase=s=>s.replace(/^import [^\r\n]+\r?\n/gm,'');
  const rest=['import Borcea.'+prefix+'.Proof0','import Borcea.MiddleVarianceScanData',
    ...stages.slice(1).flatMap(s=>[erase(generated.get('Stage'+s.k)),erase(generated.get('Proof'+s.k))]),
    erase(generated.get('Complete'))].join('\n');
  fs.writeFileSync(dir+'/Complete.lean',rest);
}
{
  const raw=generated.get('Proof0');
  const a=raw.indexOf('private noncomputable def criterion'),b=raw.indexOf('private noncomputable def tile0'),
    c=raw.indexOf('theorem verified');
  if(a<0||b<a||c<b)throw Error('Unable to split first slab proof');
  const ns0=ns+'.Stage0',footer='\nend '+ns0+'\n';
  const header=imports=>imports.map(x=>'import Borcea.'+x).concat('namespace '+ns0,
    'open FiniteExclusions FiniteCells UniformBoxes FastCover','set_option maxRecDepth 200000','set_option maxHeartbeats 0','').join('\n');
  const save=(name,content)=>{const path=dir+'/'+name+'.lean';if(!fs.existsSync(path)||fs.readFileSync(path,'utf8')!==content)fs.writeFileSync(path,content);};
  save('Arithmetic0',header([prefix+'.Stage0',prefix+'.SupportChecked',...(sumEnabled?['MiddlePanelSum','MiddleSums'+n]:[])])+
    raw.slice(a,b).replace('private theorem numeric','theorem numericOK')+footer);
  save('Coverage0',header([prefix+'.Stage0'])+
    raw.slice(b,c).replace('private theorem geometry','theorem geometryOK')+footer);
  save('Proof0',header([prefix+'.Arithmetic0',prefix+'.Coverage0'])+raw.slice(c).replace('geometry numeric','geometryOK numericOK'));
}
if(sumEnabled){
  const imports=[];
  for(const [j,lines] of chunks(sumDefinitions,300).entries()){
    const name=sumGroup(j*300);
    const target='Borcea/'+name+'.lean';
    const content=['import Borcea.PanelSum','namespace Borcea.PanelSum.Middle'+n,'set_option Elab.async true',
      'set_option maxHeartbeats 0',...lines,'end Borcea.PanelSum.Middle'+n,''].join('\n');
    if(!fs.existsSync(target)||fs.readFileSync(target,'utf8')!==content)fs.writeFileSync(target,content);
    imports.push('import Borcea.'+name);
  }
  fs.writeFileSync('Borcea/MiddleSums'+n+'.lean',imports.join('\n')+'\n');
}
fs.writeFileSync('.lake/MiddleRuntime'+n+'.txt',runtimeOrd.concat(logLines.map(x=>'L|'+x),runtimeStages).join('\n'));
{
  const complete=fs.readFileSync(dir+'/Complete.lean','utf8');
  const at=complete.lastIndexOf('namespace '+ns+'\n');
  if(at<0)throw Error('Missing final degree theorem');
  fs.writeFileSync(dir+'/Remaining.lean',complete.slice(0,at));
  fs.writeFileSync(dir+'/Complete.lean','import Borcea.'+prefix+'.Remaining\nimport Borcea.MiddleVarianceScanData\n\n'+complete.slice(at));
}
fs.writeFileSync('Borcea/'+prefix+'.lean','import Borcea.'+prefix+'.Complete\n');
console.log('degree',n,'ordinary',ordNames.length,'logs',logLines.length,'boxes',stages.map(s=>s.cells.length));
