// Reuse proved pure-mesh shards in the canonical bank's final imports.
const fs=require('node:fs'),path=require('node:path');
const args=process.argv.slice(2), inline=args[0]==='--inline';
const [family,...ids]=inline?args.slice(1):args;
if(!/^[A-Z][A-Za-z0-9]*SmallBank\d+$/.test(family??'')||!ids.length)throw Error('Expected a family and a list of shard numbers');
for(const s of ids) {
  if(!/^\d+$/.test(s))throw Error('Invalid shard '+s);
  const group='Proof'+String(Number(s)).padStart(3,'0'), from='Sum'+family;
  const file=path.join('Borcea',family,group+'.lean');
  const module=path.join('Borcea',from,group+'.lean');
  const external=fs.readFileSync(module,'utf8'), old=fs.readFileSync(file,'utf8');
  const partsOf=src=>[...src.matchAll(/^theorem (part\d+)_ok\b/gm)].map(m=>m[1]);
  const names=partsOf(old);
  if(!names.length||names.join()!==partsOf(external).join())throw Error('Different shard parts in '+file);
  if(inline) {
    const originalNS='Borcea.LowDegreeCover.'+family, sumNS='Borcea.LowDegreeCover.'+from;
    // The bridge proof refers to the canonical bank's data and checker already.
    // Keep the immutable pure records in their own imported arithmetic module.
    if(!external.includes('import Borcea.'+from+'.Pure')||!external.includes('namespace '+sumNS+'\n'))
      throw Error('Expected a non-streamed physical mesh proof in '+module);
    let direct=external.replace('namespace '+sumNS+'\n','namespace '+originalNS+'\n')
      .replace('end '+sumNS+'\n','end '+originalNS+'\n');
    if(old.includes('set_option Elab.async true'))direct=direct.replace('set_option Elab.async false','set_option Elab.async true');
    if(direct!==old)fs.writeFileSync(file,direct);
    continue;
  }
  const out=['import Borcea.'+from+'.'+group,'','namespace Borcea.LowDegreeCover.'+family,''];
  for(const p of names)out.push('theorem '+p+'_ok : '+p+'.test checkLeaf=true := '+from+'.'+p+'_ok','');
  out.push('end Borcea.LowDegreeCover.'+family,'');
  const result=out.join('\n');
  if(old!==result)fs.writeFileSync(file,result);
}
