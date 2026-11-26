// Export the four-coordinate source subdivision as a binary prefix tree.
// A byte below 32 is an ordinary leaf. Bit 5 requests refined leaf bounds.
// The four split bytes 128–131 denote a, r, s, and M, respectively.
const fs = require('node:fs');
const path = require('node:path');
const zlib = require('node:zlib');

const formalization = path.resolve(__dirname, '..');
const sourceDir = path.resolve(formalization, '..', 'Borcea_Lean', 'modules',
  'baseline_aca7e05183', 'endpoint_continuation_20261124', 'common_17_10');
const out = path.resolve(formalization, '.lake', 'low-degree-cover');

function replaceOnce(input, target, replacement) {
  if (input.split(target).length !== 2) throw new Error('Unexpected source at ' + target);
  return input.replace(target, replacement);
}

function prepare() {
  let src = fs.readFileSync(path.join(sourceDir, 'two_moments.cpp'), 'utf8').replaceAll('\r\n','\n');
  src = replaceOnce(src, '#include "dyadic.hpp"', `#include "dyadic.hpp"
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <tuple>
#include <map>
#include <vector>
#include <limits>
static std::FILE *tree_file;
static std::FILE *rows_file;
static std::FILE *links_file;
using Row = std::tuple<char,int,int,double,double,double,double,double>;
static std::vector<Row> active_rows;
static std::map<Row,unsigned> row_id;
static double midpoint(I x){return (x.lo+x.hi)*.5;}
static bool restrict_rows;
static bool permitted(Row row){return !restrict_rows || row_id.count(row);}
static unsigned long long blocked;
static bool enabled(int rule) { return !(blocked & (1ULL << rule)); }
static bool guard_constant;
static void emit_byte(unsigned value) {
 if (tree_file && std::fputc(value,tree_file)==EOF) std::abort();
}
static void leaf(unsigned value){
 emit_byte(value);
 if(!rows_file)return;
 for(auto row : active_rows){
   auto it=row_id.find(row);
   if(it==row_id.end()){
     unsigned id=(unsigned)row_id.size();
     auto [kind,i,j,C,c,k,lambda,ell]=row;
     if(std::fprintf(rows_file,"%u,%c,%d,%d,%.17g,%.17g,%.17g,%.17g,%.17g\\n",id,kind,i,j,C,c,k,lambda,ell)<0)std::abort();
     it=row_id.emplace(row,id).first;
   }
   if(std::fprintf(links_file,"%u ",it->second)<0)std::abort();
 }
 if(std::fputc('\\n',links_file)==EOF)std::abort();
}
`);
  src = replaceOnce(src, 'atoi(argv[3])<13 || atoi(argv[4])>15', 'atoi(argv[3])<5 || atoi(argv[4])>23');
  src = replaceOnce(src, 'atoi(argv[3])<7 || atoi(argv[4])>399', 'atoi(argv[3])<5 || atoi(argv[4])!=atoi(argv[3])');
  // The historical six-over-n separation holds from degree seven.
  // Degrees five and six instead use 2 sin(pi/n) >= 1.
  const oldDist = '(6144/n)/1024.';
  if (src.split(oldDist).length !== 4) throw new Error('Unexpected number of ray starts');
  src = src.replaceAll(oldDist, '(n<7?1.:(6144/n)/1024.)');
  src = replaceOnce(src,'I(36)/(n*n*Y)','(n<7?I(1)/Y:I(36)/(n*n*Y))');
  src=replaceOnce(src,'I root_log_cap(int ii,int jj){','I root_log_cap(int ii,int jj){if(!enabled(24))return I(1000);');
  src=replaceOnce(src,'I single_root_log(double al,double ah,double rh){','I single_root_log(double al,double ah,double rh){if(!enabled(25))return I(1000);');
  src=replaceOnce(src,'I trace_bound(double al,double ah,double rh,I W2,bool alternate=false){','I trace_bound(double al,double ah,double rh,I W2,bool alternate=false){if(!enabled(26) || (alternate && !enabled(27)))return I(1000);');
  src=replaceOnce(src,'I inverse_root_log(double al,double ah,double rh){','I inverse_root_log(double al,double ah,double rh){if(!enabled(28))return I(1000);');
  src=replaceOnce(src,'I critical_lower(double al,double ah,double sl,double sh,I J,bool alternate=false) {','I critical_lower(double al,double ah,double sl,double sh,I J,bool alternate=false) {if(!enabled(29) || (alternate && !enabled(27)))return I(-100);');
  src=replaceOnce(src,'if(Ml>.5)U=imin','if(enabled(31) && Ml>.5)U=imin');
  src=replaceOnce(src,'I U=cap(Ml);','I U=enabled(32)?cap(Ml):U0;');
  src=replaceOnce(src,'{double x=b.ah<1?b.ah:(b.al>1?b.al:1.);','if(enabled(33)){double x=b.ah<1?b.ah:(b.al>1?b.al:1.);');
  src=replaceOnce(src,'M=imin(M,prodM);','if(enabled(33))M=imin(M,prodM);');
  src=replaceOnce(src,'if(cscore>0)rr=imax(rr,cscore);','if(enabled(34) && cscore>0)rr=imax(rr,cscore);');
  src=replaceOnce(src,'if(1+al*al*rl*rl-V*v>0)','if(enabled(34) && 1+al*al*rl*rl-V*v>0)');
  src=replaceOnce(src,'if(m*(1-sl)<1){rr=imax','if(enabled(34) && m*(1-sl)<1){rr=imax');
  src=replaceOnce(src,'if(n==8){','if(n==8 || std::getenv("BORCEA_ALL_MARKED_PRODUCT")){');
  src=replaceOnce(src,'I g=1-kap,gam=g-(1-g)/(m-1);','if(!enabled(35))end=ipow(kap,m)+m*core/n; I g=1-kap,gam=g-(1-g)/(m-1);');
  src=replaceOnce(src,'U0=imin(U0,rpow(largest,2/q));',`I simple=U0;U0=imin(U0,rpow(largest,2/q));
   const char *relax=std::getenv("BORCEA_GLOBAL_CAP");
   if(relax)U0=imax(U0,I(std::strtod(relax,nullptr)));
   if(std::getenv("BORCEA_PRINT_CAPS"))std::fprintf(stderr,"n=%d U0=%.17g elementary=%.17g\\n",n,U0.hi,simple.hi);`);
  src=replaceOnce(src,'I best(-100);','I best(-100);Dual winner;bool has=false;');
  src=replaceOnce(src,'best=imax(best,d.C+imin(d.c1*al,d.c1*ah)+imin(d.c2*sl,d.c2*sh)-d.lam*(alternate?secondary_fractional_budget:(1-T*theta/m))-d.h*J);',
    "if(restrict_rows && !permitted(Row{alternate?'D':'d',ii,jj,d.C.lo,midpoint(d.c1),midpoint(d.c2),midpoint(d.lam),midpoint(d.h)}))continue; I next=d.C+imin(d.c1*al,d.c1*ah)+imin(d.c2*sl,d.c2*sh)-d.lam*(alternate?secondary_fractional_budget:(1-T*theta/m))-d.h*J; if(guard_constant) next=next-I(2e-10); if(next.lo>best.lo){winner=d;has=true;} best=imax(best,next);");
  src=replaceOnce(src,'return best;',`if(rows_file && has)active_rows.emplace_back(alternate?'D':'d',ii,jj,winner.C.lo,midpoint(winner.c1),midpoint(winner.c2),midpoint(winner.lam),midpoint(winner.h));
 return best;`);
  for(const [cache,key] of [['ordinary_cache','o'],['local_cache','l'],['trace_cache','t']]){
    const re=new RegExp('I J\\(1000\\);\\s*for\\(auto d:'+cache+'\\[key\\]\\)\\s*J=imin\\(J,([^;]+)\\);\\s*return J;');
    const hit=src.match(re);
    if(!hit)throw new Error('Missing '+cache);
    const expr=hit[1];
    const trace=key==='t';
    const kind=trace?"(alternate?'T':'t')":"'"+key+"'";
    src=replaceOnce(src,hit[0],`I J(1000);${trace?'TraceRow':'RootDual'} winner;bool has=false;
 for(auto d:${cache}[key]){
   if(restrict_rows && !permitted(Row{${kind},ii,jj,d.C.hi,midpoint(d.c),midpoint(d.k),midpoint(d.${trace?'lambda':'lam'}),${trace?'midpoint(d.ell)':'0.'}})) continue;
   I next=${expr};if(guard_constant) next+=I(2e-10);if(next.hi<J.hi){winner=d;has=true;}J=imin(J,next);
 }
 if(rows_file && has)active_rows.emplace_back(${kind},ii,jj,winner.C.hi,midpoint(winner.c),midpoint(winner.k),midpoint(winner.${trace?'lambda':'lam'}),${trace?'midpoint(winner.ell)':'0.'});
 return J;`);
  }
  src=replaceOnce(src,'const I al=b.al,ah=b.ah,rl=b.rl,rh=b.rh;','active_rows.clear();const I al=b.al,ah=b.ah,rl=b.rl,rh=b.rh;');
  const start = src.indexOf('int check(Box');
  const end = src.indexOf('I cap(double');
  if (start<0 || end<=start) throw new Error('Missing leaf evaluator');
  const body = src.slice(start,end).replace(/return (\d+);/g, (s,q) =>
    +q===0 ? s : '{ if(enabled('+q+')) return '+q+'; }');
  src = src.slice(0,start)+body+src.slice(end);
  src = replaceOnce(src, 'leaves++;reason[22]++;return true;', 'active_rows.clear();leaf(22);leaves++;reason[22]++;return true;');
  src = replaceOnce(src,'nodes++;maxd=max(maxd,depth);',`nodes++;maxd=max(maxd,depth);
 if(n<=13 && enabled(23) && I(b.rl)>=I(99999)/100000){active_rows.clear();leaf(23);leaves++;reason[23]++;return true;}`);
  src = replaceOnce(src, 'if((b.ah<=5 && U<I(2001)/2000) || (w=check(b,U,Mh))){++leaves;reason[(b.ah<=5 && U<I(2001)/2000)?19:w]++;return true;}',
    'active_rows.clear();w=(enabled(19) && b.ah<=5 && U<I(2001)/2000)?19:check(b,U,Mh); if(w){leaf(w);++leaves;reason[w]++;return true;}');
  src = replaceOnce(src,'if(depth>14 && (w=check(b,U,Mh,1))){leaves++;reason[w]++;return true;}',
    'if(depth>14 && (w=check(b,U,Mh,1))){leaf(w+32);leaves++;reason[w]++;return true;}');
  src = replaceOnce(src,'double mm=(Ml+Mh)/2;return go', 'emit_byte(131);double mm=(Ml+Mh)/2;return go');
  src = replaceOnce(src,'return go(l,depth+1,Ml,Mh)&&go(h,depth+1,Ml,Mh);',
    'emit_byte(l.ah!=b.ah?128:l.rh!=b.rh?129:130);return go(l,depth+1,Ml,Mh)&&go(h,depth+1,Ml,Mh);');
  src = replaceOnce(src,'if((!extra || go({5,7,0,1,0,1},0,0,1)) && go({0,5,0,1,0,1},0,0,1)){',
    `guard_constant=std::getenv("BORCEA_GUARD_CONSTANTS")!=nullptr;
  const char *disabled=std::getenv("BORCEA_DISABLE_RULES");
  if(disabled) while(*disabled) {
    char* end; long j=std::strtol(disabled,&end,10);
    if(end==disabled || j<1 || j>35 || (*end && *end!=',')) return 2;
    blocked |= 1ULL << j; disabled=*end?end+1:end;
  }
  const char *filename=std::getenv("BORCEA_COVER_PATH");
  if(filename){tree_file=std::fopen(filename,"wb");if(!tree_file)return 2;}
  const char *rowpath=std::getenv("BORCEA_ROW_PATH"),*linkpath=std::getenv("BORCEA_LINK_PATH");
  if(rowpath && linkpath){
    rows_file=std::fopen(rowpath,"wb");links_file=std::fopen(linkpath,"wb");if(!rows_file || !links_file)return 2;
  }
  if(const char* allowed=std::getenv("BORCEA_ALLOWED_ROWS")){
    restrict_rows=true;
    std::FILE *f=std::fopen(allowed,"rb");if(!f)return 2;
    unsigned id;char kind;int i,j;double C,c,k,L,ell;
    while(std::fscanf(f,"%u,%c,%d,%d,%lf,%lf,%lf,%lf,%lf ",&id,&kind,&i,&j,&C,&c,&k,&L,&ell)==9){
      if(id!=row_id.size() || !row_id.emplace(Row{kind,i,j,C,c,k,L,ell},id).second)return 2;
      if(rows_file)std::fprintf(rows_file,"%u,%c,%d,%d,%.17g,%.17g,%.17g,%.17g,%.17g\\n",id,kind,i,j,C,c,k,L,ell);
    }
    if(!std::feof(f))return 2;std::fclose(f);
  }
  emit_byte(extra?2:1);
  if((!extra || go({5,7,0,1,0,1},0,0,1)) && go({0,5,0,1,0,1},0,0,1)){
    if(tree_file && std::fclose(tree_file)!=0)return 2;`);
  fs.mkdirSync(out,{recursive:true});
  fs.writeFileSync(path.join(out,'low-degree.cpp'),src);
  console.log(path.join(out,'low-degree.cpp'));
  console.log(sourceDir);
}

function decode(prefix, visit) {
  const bytes=fs.readFileSync(prefix+'.bin');
  const links=fs.readFileSync(prefix+'.leafrows','utf8').trimEnd().split('\n');
  const rowCount=fs.readFileSync(prefix+'.rows','utf8').trimEnd().split('\n').length;
  let pos=1, leafIndex=0;
  const rows=[], index=new Map();
  const examples=new Map();
  function read(box) {
    if(pos===bytes.length)throw new Error('Incomplete tree at byte '+pos);
    const byte=bytes[pos++];
    if(byte<64) {
      if ((byte%32)<1 || (byte%32)>23)throw new Error('Invalid reason '+byte);
      const line=links[leafIndex++] ?? '';
      const ids=[...new Set(line.trim().split(/ +/).filter(Boolean).map(Number))].sort((a,b)=>a-b);
      if(ids.some(id=>!Number.isInteger(id)||id<0||id>=rowCount))throw new Error('Invalid row ID');
      const key=ids.join(',');
      if(!index.has(key)){ index.set(key,rows.length); rows.push(ids); }
      if(!examples.has(byte%32))examples.set(byte%32,box);
      const override=visit?.(byte,box,ids,leafIndex-1);
      return {code:override??64*index.get(key)+byte,count:1};
    }
    if(byte<128||byte>131)throw new Error('Invalid split '+byte);
    const i=byte-128, axis='arsm'[i], mid=(box[2*i]+box[2*i+1])/2;
    const low=box.slice(),high=box.slice();
    low[2*i+1]=mid;high[2*i]=mid;
    const l=read(low),r=read(high);
    return {l,r,axis,count:l.count+r.count};
  }
  const rootN=bytes[0];
  if(rootN!==1 && rootN!==2)throw new Error('Invalid root count');
  const outer=rootN===2 ? read([5,7,0,1,0,1,0,1]) : null;
  const inner=read([0,5,0,1,0,1,0,1]);
  if(pos!==bytes.length)throw new Error('Trailing tree data');
  // An empty row list at the last leaf is still a line in the source.
  if(fs.readFileSync(prefix+'.leafrows','utf8').split('\n').length-1!==leafIndex)
    throw new Error('Leaf-to-row table length mismatch');
  return {outer,inner,rows,examples,leafIndex};
}

function exportLean(prefix,n,target,suffix='') {
  if(!Number.isSafeInteger(n)||n<5||n>23)throw new Error('Expected degree between 5 and 23');
  if(!/^[a-zA-Z]*$/.test(suffix))throw new Error('Invalid module suffix');
  const {inner,outer,rows,examples,leafIndex}=decode(prefix);
  if(!target){console.log(JSON.stringify({n,leafIndex,rowSets:rows.length,examples:Object.fromEntries(examples)}));return;}
  const ns='Borcea.LowDegreeCover.Degree'+n+suffix;
  const lines=['import Borcea.LowDegreeCover','','namespace '+ns,'','open FiniteCells',''];
  let parts=0;
  function postfix(t,arr) {
    if(t.axis){postfix(t.l,arr);postfix(t.r,arr);arr.push(t.axis);}
    else arr.push(String(t.code));
  }
  function emit(t) {
    const name='part'+(parts++);
    if(t.count<=512){
      const arr=[]; postfix(t,arr);
      lines.push('private def '+name+' : Tree := lowDegreeTree%');
      for(let i=0;i<arr.length;i+=120)lines.push('  "'+arr.slice(i,i+120).join(' ')+'"');
    }else {
      const l=emit(t.l), r=emit(t.r);
      lines.push('private def '+name+' : Tree := .split .'+t.axis+' '+l+' '+r);
    }
    lines.push('');
    return name;
  }
  if(outer)lines.push('def outerTree : Tree := '+emit(outer),'');
  lines.push('def innerTree : Tree := '+emit(inner),'');
  // Keep array elaboration bounded even for thousands of distinct row sets.
  const groups=[];
  for(let i=0;i<rows.length;i+=64){
    const name='rows'+i;
    groups.push(name);
    lines.push('private def '+name+' : Array (Array ℕ) := #['+rows.slice(i,i+64).map(s=>'#['+s.join(',')+']').join(',')+']');
  }
  lines.push('','def supportRows (id : ℕ) : Array ℕ :=', '  let groups : Array (Array (Array ℕ)) := #['+groups.join(',')+']',
    '  (groups[id/64]?.getD #[])[id%64]?.getD #[]','','end '+ns,'');
  fs.writeFileSync(target,lines.join('\n'));
  console.log('Exported '+leafIndex+' leaves, '+rows.length+' support-row sets and '+parts+' tree pieces');
}

function saveReceipt(prefix,target,rules) {
  const info=decode(prefix);
  const receipt={version:1,exponent:[17,10],disabledRules:rules.split(',').map(Number),
    supportConstantGuard:'0.0000000002',leaves:info.leafIndex,
    tree:fs.readFileSync(prefix+'.bin').toString('base64'),rows:fs.readFileSync(prefix+'.rows','utf8'),
    leafRows:fs.readFileSync(prefix+'.leafrows','utf8')};
  fs.writeFileSync(target,zlib.gzipSync(JSON.stringify(receipt),{level:9}));
}
function restoreReceipt(target,prefix) {
  const src=JSON.parse(zlib.gunzipSync(fs.readFileSync(target)));
  if(src.version!==1)throw new Error('Unsupported receipt');
  fs.writeFileSync(prefix+'.bin',Buffer.from(src.tree,'base64'));
  fs.writeFileSync(prefix+'.rows',src.rows);
  fs.writeFileSync(prefix+'.leafrows',src.leafRows);
  if(decode(prefix).leafIndex!==src.leaves)throw new Error('Receipt leaf count mismatch');
}

module.exports={decode,exportLean,restoreReceipt};
if(require.main!==module) {}
else if (process.argv[2]==='prepare') prepare();
else if(process.argv[2]==='archive')saveReceipt(process.argv[3],process.argv[4],process.argv[5]);
else if(process.argv[2]==='restore')restoreReceipt(process.argv[3],process.argv[4]);
else if(process.argv[2]==='inspect'||process.argv[2]==='export') {
  exportLean(path.resolve(process.argv[3]),Number(process.argv[4]),process.argv[5],process.argv[6]);
}else throw new Error('Expected prepare, inspect, export, archive or restore');
