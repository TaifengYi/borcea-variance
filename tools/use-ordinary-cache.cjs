// Keep the existing shard proposition while checking its arithmetic with an equal table.
const fs=require('node:fs'),path=require('node:path');
const [family,cache,...parts]=process.argv.slice(2);
if(!/^[A-Z][A-Za-z0-9]*$/.test(family??'')||!/^[A-Z][A-Za-z0-9]*$/.test(cache??'')||
   !parts.length||parts.some(p=>!/^Stream\d+$/.test(p)))throw Error('Expected bank, cached table, and stream modules');
for(const part of parts) {
  const file=path.join('Borcea',family,part+'.lean');
  const source=fs.readFileSync(file,'utf8');
  if(source.includes('import Borcea.'+cache+'\n'))continue;
  const prior=source.match(/^  congrArg \(fun ord : OrdinaryTable \d+ => [^\n]+\) ([A-Z][A-Za-z0-9]*)\.table_eq$/m)?.[1];
  if(prior&&source.includes('import Borcea.'+prior+'\n')){
    fs.writeFileSync(file,source.replaceAll(prior+'.table',cache+'.table').replace('import Borcea.'+prior+'\n','import Borcea.'+cache+'\n'));
    console.log(family+'.'+part,'upgraded certified cache');continue;
  }
  const start=source.match(/^def checkLeaf : Hint → Cell → Bool := ([^\n]+)/m);
  const ordinary=start?.[1].match(/\bDeferredOrdinary(\d+)\.table\b/);
  if(!ordinary)throw Error('Expected a deferred ordinary checker in '+file);
  const term=start[1].trim(),n=ordinary[1],old=ordinary[0];
  const defs=[start[0],'','private def cachedCheckLeaf : Hint → Cell → Bool := '+term.replace(old,cache+'.table'),
    '','private theorem cache_eq : cachedCheckLeaf = checkLeaf :=',
    '  congrArg (fun ord : OrdinaryTable '+n+' => '+term.replace(old,'ord')+') '+cache+'.table_eq'].join('\n');
  let changed=0;
  const lift=(p,proof)=>'theorem '+p+'_ok : '+p+'.test checkLeaf=true :=\n'+
    '  Eq.mp (congrArg (fun f : Hint → Cell → Bool => '+p+'.test f = true) cache_eq)\n    ('+proof+')';
  const result=source.replace(start[0],defs).replace(
    /^theorem (part\d+)_ok : \1\.test checkLeaf=true := by decide \+kernel$/gm,
    (_,p)=>{changed++;return lift(p,'by decide +kernel')}).replace(
    /^theorem (part\d+)_ok : \1\.test checkLeaf=true :=\r?\n  (SmallSumReplay\.verify_sound [^\r\n]*)$/gm,
    (_,p,proof)=>{changed++;return lift(p,proof.replaceAll(old,cache+'.table'))});
  if(!changed)throw Error('Missing arithmetic assertions in '+file);
  fs.writeFileSync(file,'import Borcea.'+cache+'\n'+result);
  console.log(family+'.'+part,changed+' exact shard propositions retained');
}
