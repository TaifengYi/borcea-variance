// Re-index an existing certified table, proving only the new rows in a
// repaired certificate. Each lookup still returns the typed Lean evidence.
const fs=require('node:fs');
const [original,repaired,output,scope]=process.argv.slice(2);
if(!output)throw new Error('Expected the old and repaired Tables.lean, and the output module');
const old=fs.readFileSync(original,'utf8'), next=fs.readFileSync(repaired,'utf8');
const name=old.match(/^namespace (\S+)$/m)[1].trim();
const target=next.match(/^namespace (\S+)$/m)[1].trim()+(scope==='original'?'':'.Repaired');
const moduleName=original.replace(/\\/g,'/').match(/(?:^|\/)(Borcea\/[^/]+\/Tables)\.lean$/)[1].replaceAll('/','.');
const out=['import '+moduleName,'','namespace '+target,'open FiniteCells',
  'set_option maxHeartbeats 0','set_option maxRecDepth 32768',''];
for(const kind of ['energy','log','power','path','mass','factor']){
  const rows=s=>[...s.matchAll(new RegExp('^private def '+kind+'(\\d+) : (.*?) := (.*?)\\r?$','gm'))]
    .map(([,i,type,v])=>({i:+i,type,v}));
  const orig=rows(old), now=rows(next), ids=new Map(orig.map(x=>[x.v,x.i]));
  const regions=[];
  for(const {i,type,v} of now){
    const from=ids.get(v);
    if(from===undefined){out.push('private def '+kind+i+' : '+type+' := '+v);regions.push({lo:i,hi:i,name:kind+i});}
    else {
      const d=from-i,last=regions.at(-1);
      if(last && last.d===d)last.hi=i;
      else regions.push({lo:i,hi:i,d});
    }
  }
  function tree(lo,hi){
    if(hi-lo===1){
      const {d,name:f}=regions[lo];return f??(name+'.'+kind+'At '+(d===0?'k':d>0?'(k+'+d+')':'(k-'+(-d)+')'));
    }
    const mid=(hi+lo)>>1;
    return '(if k<'+regions[mid].lo+' then '+tree(lo,mid)+' else '+tree(mid,hi)+')';
  }
  out.push('def '+kind+'At (k : ℕ) : '+now[0].type+' := '+tree(0,regions.length),'');
  console.log(kind,now.length,'rows;',regions.filter(r=>r.name).length,'new');
}
out.push(next.match(/^def tables : .*$/m)[0].trim(),'','end '+target,'');
fs.writeFileSync(output,out.join('\n'));
