// Emit the scalar-only quartic certificate and a VM replay of the same trees.
const fs = require('node:fs');
const path = require('node:path');
const {decode} = require('./low-degree-cover.cjs');
const [prefix, target, precheck] = process.argv.slice(2);
if (!precheck) throw new Error('Expected register prefix, output directory, and VM replay path');
fs.mkdirSync(target, {recursive:true});
const stem = 'Borcea.QuarticScalarData', namespace = 'Borcea.LowDegreeCover.QuarticScalar';
const header = imports => [...imports.map(i => 'import '+i), '', 'namespace '+namespace, '',
  'open FiniteCells', 'set_option Elab.async false', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 16000',''];
const finish = lines => [...lines, '', 'end '+namespace, ''].join('\n');
const write = (name, lines) => fs.writeFileSync(path.join(target,name+'.lean'), finish(lines));
function rat(x) {
  let k=0;
  while (!Number.isInteger(x)) { x*=2; k++; }
  if (!Number.isSafeInteger(x)) throw new Error('Not an exact dyadic numerator');
  return k?'('+x+'/'+(1n<<BigInt(k))+')':String(x);
}
const cell = b => '⟨'+[0,2,4,6].map(i=>'⟨'+rat(b[i])+','+rat(b[i+1])+'⟩').join(',')+'⟩';
const log = x => x===1? '0':rat(Math.ceil((Math.log(x)+2e-10)*2**36)/2**36);
const rows=[], indices=new Map();
function add(x,cap) {
  const key=x+','+cap;
  if (!indices.has(key)) { indices.set(key,rows.length); rows.push([x,cap]); }
  return indices.get(key);
}
const unit = add('1','0'), coarse = add('40','4'), critical=new Map();
decode(prefix,(byte,b)=>{
  if (byte%32===3 && !critical.has(b[5])) critical.set(b[5], add(rat(b[5]),log(b[5])));
});
if (rows.length>128) throw new Error('Critical log index exceeds packed field');
const {inner} = decode(prefix,(byte,b)=>{
  const rule=byte%32;
  if (![1,3,4,5,7,11,15,16,23].includes(rule)) throw new Error('Unsupported rule '+rule);
  const source=[3,7,11,16].includes(rule)?add('yBound '+rat(b[1]),log((4/3)*(1.13020+b[1]**2))):coarse;
  return rule+32*(rule===3?critical.get(b[5]):unit)+4096*source;
});
const tableFiles=[];
for(let start=0;start<rows.length;start+=32){
  const name='Log'+String(start/32).padStart(3,'0'), lines=header(['Borcea.QuarticScalar']);
  tableFiles.push(stem+'.'+name);
  rows.slice(start,start+32).forEach(([x,cap],j)=>lines.push('def row'+(start+j)+' : LogRow := ⟨'+x+','+cap+',by decide +kernel⟩'));
  write(name,lines);
}
function pick(lo,hi){if(hi-lo===1)return 'row'+lo; const mid=(lo+hi)>>1; return '(if k<'+mid+' then '+pick(lo,mid)+' else '+pick(mid,hi)+')';}
write('Tables',[...header(tableFiles),'def logs (k : ℕ) : LogRow := '+pick(0,rows.length)]);
const blocks=[],joins=[],probe=header([stem+'.Tables']), batches=[];
function postfix(t,words){if(t.axis){postfix(t.l,words);postfix(t.r,words);words.push(t.axis);}else words.push(String(t.code));}
function emit(t,b){
  if(t.count<=256){
    const id=blocks.length, words=[];
    let batch=batches.at(-1);
    if(!batch || batch.count+t.count>850) {batch={count:0,lines:header([stem+'.Tables'])};batches.push(batch);}
    batch.count+=t.count;blocks.push(id);postfix(t,words);
    const definition=['private def tree'+id+' : Tree := lowDegreeTree%'];
    for(let j=0;j<words.length;j+=85)definition.push('  "'+words.slice(j,j+85).join(' ')+'"');
    batch.lines.push(...definition,'','theorem tile'+id+' : Covered '+cell(b)+' :=',
      '  of_checks logs tree'+id+' _ (by decide +kernel)','');
    probe.push(...definition,'#eval (('+id+':ℕ), checks (accepts logs) tree'+id+' '+cell(b)+')','');
    return 'tile'+id;
  }
  const i=2*'arsm'.indexOf(t.axis), mid=(b[i]+b[i+1])/2, low=b.slice(), high=b.slice();
  low[i+1]=mid;high[i]=mid;
  const l=emit(t.l,low), r=emit(t.r,high), name='joined'+joins.length;
  joins.push('private theorem '+name+' : Covered '+cell(b)+' := checkedJoin _ .'+t.axis+' '+l+' '+r+' (by decide +kernel) (by decide +kernel)');
  return name;
}
const root=emit(inner,[0,5,0,1,0,1,0,1]);
const imports=batches.map((batch,i)=>{const name='Batch'+String(i).padStart(3,'0');write(name,batch.lines);return stem+'.'+name;});
write('Complete',[...header(imports),
  'private theorem checkedJoin (b : Cell) (ax : Axis) {l r : Cell}',
  '    (hl : Covered l) (hr : Covered r)',
  '    (el : b.halve Interval.left ax = l) (er : b.halve Interval.right ax = r) : Covered b :=',
  '  join b ax (el.symm ▸ hl) (er.symm ▸ hr)', '', ...joins,'','theorem covered : Covered inner := '+root,'',
  'theorem degree_four {p : ℝ} (hp : 17/10≤p) : Borcea.DegreeBound 4 p := degreeBound_of_cover covered hp']);
fs.writeFileSync(precheck,finish(probe));
console.log(JSON.stringify({leaves:inner.count,rows:rows.length,blocks:blocks.length}));
