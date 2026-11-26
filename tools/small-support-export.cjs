const fs = require('node:fs');
const path = require('node:path');
const {decode} = require('./low-degree-cover.cjs');
const {makePanelChoices} = require('./small-panel-choices.cjs');

const [prefix, valueFile, destination] = process.argv.slice(2);
if (!destination) throw new Error('Expected register prefix, scalar proposals JSON, and a Lean module directory');
const pack = JSON.parse(fs.readFileSync(valueFile, 'utf8'));
const n = pack.degree, m = n-1, scale = pack.scale;
const useChoices = process.env.BORCEA_SMALL_PANEL_CHOICES === '1';
const panelChoices = useChoices ? makePanelChoices(prefix,n) : null;
const words = ['Zero','One','Two','Three','Four','Five','Six','Seven','Eight','Nine','Ten','Eleven',
  'Twelve','Thirteen','Fourteen','Fifteen','Sixteen','Seventeen','Eighteen','Nineteen','Twenty',
  'TwentyOne','TwentyTwo','TwentyThree'];
const family = path.basename(destination), ns = 'Borcea.LowDegreeCover.'+family, moduleStem='Borcea.'+family;
const head = (imports=[]) => [...imports.map(s=>'import '+s),'','namespace '+ns,'',
  'open FiniteCells FiniteExclusions','set_option maxRecDepth 32768','set_option maxHeartbeats 0',
  'set_option Elab.async false',''];
const end = ['', 'end '+ns, ''];
const write = (name,lines) => fs.writeFileSync(path.join(destination,name+'.lean'),lines.join('\n'));
fs.mkdirSync(destination,{recursive:true});

function rational(x) {
  if (!Number.isFinite(x)) throw new Error('Unrepresentable rational '+x);
  let d=1n, v=x;
  while (!Number.isInteger(v)) {d*=2n; v*=2;}
  if (!Number.isSafeInteger(v)) throw new Error('Representation too large '+x);
  if (d===1n) return v<0?'('+v+')':String(v);
  return '('+v+'/'+d+')';
}
function dict() {
  const values=[], idx=new Map();
  return {values, add(value) {
    const key=JSON.stringify(value);
    if (!idx.has(key)) {idx.set(key,values.length); values.push(value);}
    return idx.get(key);
  }};
}
const es=dict(), logs=dict(), powers=dict(), paths=dict(), masses=dict(), factors=dict();
const up=x=>Math.ceil((x+2e-10)*scale)/scale, down=x=>Math.floor((x-2e-10)*scale)/scale;
const addLog=x=>logs.add([x,x===1?0:up(Math.log(x))]);
const emptyPath=paths.add([]), unitLog=addLog(1), globalLog=addLog(40);
const sIndexes=new Map();
function visitTree(visit) {
  if(pack.regions) {
    if(pack.regions.length!==pack.leaves.length) throw Error('Region/proposal length mismatch');
    return pack.regions.map((b,j)=>visit(pack.leaves[j].code,b,[],j));
  }
  if (!pack.tree) return decode(prefix,visit).inner;
  const stack=[];
  for (const token of pack.tree) {
    if (Number.isSafeInteger(token)&&token>=0&&token<pack.leaves.length) {
      stack.push({index:token,count:1});
    } else if (typeof token==='string'&&token.length===1&&'arsm'.includes(token)&&stack.length>=2) {
      const r=stack.pop(),l=stack.pop();
      stack.push({l,r,count:l.count+r.count,axis:token});
    } else throw Error('Invalid repair tree token '+token);
  }
  if (stack.length!==1||stack[0].count!==pack.leaves.length) throw Error('Invalid repair tree coverage');
  function walk(node,b) {
    if (!node.axis) {
      node.code=visit(pack.leaves[node.index].code,b,[],node.index);
      return;
    }
    const j='arsm'.indexOf(node.axis)*2,mid=(b[j]+b[j+1])/2,lo=b.slice(),hi=b.slice();
    lo[j+1]=hi[j]=mid;
    walk(node.l,lo);walk(node.r,hi);
  }
  walk(stack[0],[0,5,0,1,0,1,0,1]);
  return stack[0];
}
visitTree((byte,b)=>{
  if([3,20].includes(byte%32))sIndexes.set(b[5],addLog(b[5]));
});
if (logs.values.length>=1024) throw new Error('Too many s-log indices');
let i=0;
const inner=visitTree((byte,b,ids,index)=>{
  const p=pack.leaves[index];
  let code=byte%32;
  i++;
  if(p.code!==code) throw new Error('Proposal mismatch');
  const [al,ah,,,sl,sh,ml]=b;
  // The ordinary reciprocal inequalities require a nonnegative variance
  // cap. A negative radial cap is already a contradiction by rule 15.
  const radialDen=1-m*(1-sl);
  if([1,4,5].includes(code) && radialDen>0 && 1+(1-sl)/radialDen-al*al<0) code=15;
  if (code===22) {
    const u=al>1?Math.min(n-1/scale,down(al**(11/7))):ah<1?up(ah**(11/7)):1;
    return String(22n+4398046511104n*BigInt(masses.add(u)));
  }
  const en=es.add([p.mass??ml,p.U]), N=p.panels;
  if(!Number.isSafeInteger(N)||N<0||N>=128||en>=1024) throw new Error('Overflow in small proposal');
  const signed=[3,7,8,9,11,13,14,16,20].includes(code);
  const Y=n/m*(p.U+ah*ah);
  const jl=signed?addLog((Math.ceil(Y*scale)+1)/scale):globalLog;
  const sId=[3,20].includes(code)?sIndexes.get(sh):unitLog;
  const pow=powers.add(signed?[al,al===0?0:Math.max(0,down(al**(11/7)))]:[0,0]);
  const pi=signed?paths.add(p.path??[]):emptyPath;
  const f=code===14?up(Math.max(0,1-22/49*(n**(-3/11))/m)**(7/11)*sh**(4/11)):1;
  const fi=factors.add(f);
  if (pow>=4096||jl>=1048576||pi>=1048576) throw new Error('Overflow in support references');
  const sec=masses.add(signed&&n>=11?Math.max(0,down(al**(41/25))):0);
  if(fi>=4096) throw new Error('Overflow in factor-mean cap index');
  const extra=BigInt(sId)+1024n*BigInt(pow)+4194304n*(BigInt(pi)+1048576n*(BigInt(fi)+4096n*BigInt(sec)));
  const hint = BigInt(code+32*N+4096*en)+4194304n*BigInt(jl)+4398046511104n*extra;
  if (!useChoices) return String(hint);
  if (hint>=2n**128n) throw Error('Scalar hint exceeds 128 bits');
  return String(hint + (panelChoices(b,p) << 128n));
});
if (i!==pack.leaves.length) throw new Error('Tree/proposal length mismatch');
const lk = (type,kind,entries,render) => {
  const rows=entries.map((v,i)=>'private def '+kind+i+' : '+type+' := '+render(v));
  function tree(lo,hi) {
    if(hi-lo<=1)return kind+lo;
    const mid=(lo+hi)>>1;
    return '(if k<'+mid+' then '+tree(lo,mid)+' else '+tree(mid,hi)+')';
  }
  rows.push('def '+kind+'At (k : ℕ) : '+type+' := '+tree(0,entries.length),'');
  return rows;
};
if(!masses.values.length)masses.add(1);
const tables=[
  ...head(['Borcea.SmallSupportTables']),
  ...lk('DegreeEnergyRow '+n,'energy',es.values,([a,b])=>'⟨'+rational(a)+','+
    (b===pack.U0?'('+Math.round(b*100000)+'/100000)':rational(b))+',by decide +kernel⟩'),
  ...lk('LogRow','log',logs.values,([a,b])=>'⟨'+rational(a)+','+rational(b)+',by decide +kernel⟩'),
  ...lk('PowerRow','power',powers.values,([a,b])=>'⟨'+rational(a)+','+rational(b)+',by decide +kernel,by decide +kernel⟩'),
  ...lk('List ℕ','path',paths.values,v=>'['+v.join(',')+']'),
  ...lk('ℚ','mass',masses.values,rational),...lk('ℚ','factor',factors.values,rational),
  'def tables : SmallTables '+n+' := ⟨⟨energyAt,logAt,powerAt,'+rational(pack.logN)+',by decide +kernel⟩,pathAt,massAt,factorAt⟩',
  ...end];
write('Tables',tables);
const deps=[moduleStem+'.Tables',useChoices?'Borcea.SmallPanelChoices':'Borcea.SmallFiniteChecks','Borcea.CriticalRayDegree'+words[n],'Borcea.Degree'+n+'Ordinary.Table'];
const small=(useChoices?'SmallPanelChoices.leaf':'smallFiniteChecks')+' tables Degree'+n+'Ordinary.table CriticalRayCertificate.Degree'+words[n]+'.lookup';
const physical=(useChoices?'SmallPanelChoices.covered':'SmallCovered.of_finiteChecks')+' (by decide) (by decide) tables Degree'+n+
  'Ordinary.table CriticalRayCertificate.Degree'+words[n]+'.lookup';
if(pack.regions) {
  require('./small-region-bank-export.cjs')({pack,hints:inner,ns,moduleStem,head,end,write,deps,small,physical,destination});
  process.exit(0);
}
const cell=b=>'⟨'+[0,2,4,6].map(j=>'⟨'+rational(b[j])+','+rational(b[j+1])+'⟩').join(',')+'⟩';
const blocks=[],joins=[],precheck=[],groupImports=[],groupRows=[];
const groupLimit=Number(process.env.BORCEA_SMALL_GROUP??0);
let groupLeaves=0;
function flushGroup() {
  if (!groupRows.length) return;
  const name='Group'+String(groupImports.length).padStart(3,'0');
  write(name,[...head(deps),...groupRows,...end]);
  groupImports.push(name);
  groupRows.length=0;
  groupLeaves=0;
}
function postfix(t,a) {
  if(t.axis){postfix(t.l,a);postfix(t.r,a);a.push(t.axis);}
  else a.push(t.code);
}
const maxLeaves=Number(process.env.BORCEA_SMALL_BLOCK??500);
function emit(t,b) {
  if(t.count<=maxLeaves) {
    const i=blocks.length, name='Tile'+String(i).padStart(4,'0'), code=[];
    blocks.push(name);
    postfix(t,code);
    const lines=['private def tree'+i+' : Tree := lowDegreeTree%'];
    for (let k=0;k<code.length;k+=60)lines.push('  "'+code.slice(k,k+60).join(' ')+'"');
    const box=cell(b);
    precheck.push(...lines,'private def box'+i+' : Cell := '+box);
    const proof=[...lines,'theorem tile'+i+' : SmallCovered '+m+' '+box+' :=',
      '  '+physical+' tree'+i+' _ (by decide +kernel)',''];
    if(groupLimit>0) {
      if(groupLeaves+t.count>groupLimit) flushGroup();
      groupRows.push(...proof);
      groupLeaves+=t.count;
    } else write(name,[...head(deps),...proof,...end]);
    return 'tile'+i;
  }
  const ax='arsm'.indexOf(t.axis), lo=b.slice(),hi=b.slice(),c=(b[2*ax]+b[2*ax+1])/2;
  lo[2*ax+1]=c;hi[2*ax]=c;
  const l=emit(t.l,lo),r=emit(t.r,hi), name='join'+joins.length;
  joins.push('private theorem '+name+' : SmallCovered '+m+' '+cell(b)+' := SmallCovered.checkedJoin _ .'+
    t.axis+' '+l+' '+r+' (by decide +kernel) (by decide +kernel)');
  return name;
}
const last=emit(inner,[0,5,0,1,0,1,0,1]);
flushGroup();
write('Complete',[...head((groupLimit>0?groupImports:blocks).map(x=>moduleStem+'.'+x)),...joins,'',
  'theorem covered : SmallCovered '+m+' inner := '+last,'',
  'theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound '+n+' p := covered.degreeBound (by decide) (by decide) hp',...end]);
const checks = blocks.map((_,i)=>'  test '+i+' tree'+i+' box'+i);
const report=[...head(deps),...precheck,'def test (i : ℕ) (tree : Tree) (b : Cell) : IO Unit := do',
  '  let bad := remaining ('+small+') tree b','  if !bad.isEmpty then',
  '    IO.println s!"tile {i} failures {bad.length}, first rules {(bad.take 2).map (fun x => x.1.rule)}"',
  '#eval show IO Unit from do',...checks,'  IO.println "executable replay complete"',...end];
fs.writeFileSync(path.join('.lake','low-degree-cover','small-n'+n+'-precheck.lean'),report.join('\n'));
console.log(JSON.stringify({n,tiles:blocks.length,energy:es.values.length,logs:logs.values.length,powers:powers.values.length,
  masses:masses.values.length,paths:paths.values.length,factors:factors.values.length}));
