// For expensive banks, kernel-check each leaf independently and combine those
// exact propositions in the same balanced order as the bank-data elaborator.
const fs=require('node:fs');
const path=require('node:path');
const args=process.argv.slice(2);
const streamed=args[0]==='--stream'||args[0]==='--mesh-stream';
const useMesh=args[0]==='--mesh'||args[0]==='--mesh-stream';
const [family,groupText,...partTexts]=streamed||useMesh?args.slice(1):args;
if(!/^[A-Z][A-Za-z0-9]*(?:Small|Pruned)Bank\d+$/.test(family??'') || !/^\d+$/.test(groupText??'') ||
   !partTexts.length || partTexts.some(text=>!/^\d+$/.test(text)))throw Error('Expected a bank, shard and part numbers');
const folder=path.join('Borcea',family), file=path.join(folder,(streamed?'Stream':'Proof')+groupText.padStart(3,'0')+'.lean');
let source=fs.readFileSync(file,'utf8');
const data=streamed?source:fs.readFileSync(path.join(folder,'Data.lean'),'utf8');
const cached=streamed&&source.includes('private theorem cache_eq : cachedCheckLeaf = checkLeaf');
const check=cached?'cachedCheckLeaf':'checkLeaf';
let meshSound,meshParameters,meshNamespace,meshRows;
if(useMesh){
  const importName=source.match(/^import (Borcea\.\w+\.Pure\d+)$/m)?.[1];
  if(!importName)throw Error('The source must import its verified pure panel records');
  const pure=fs.readFileSync(importName.replaceAll('.','/')+'.lean','utf8');
  meshNamespace=pure.match(/^namespace (Borcea\.PanelSum\.\w+)$/m)?.[1];
  if(!meshNamespace)throw Error('Could not locate pure panel namespace');
  meshRows=new Set([...pure.matchAll(/^def r(\d+) : Verified :=/gm)].map(row=>Number(row[1])));
  const physical=streamed?source:fs.readFileSync(path.join(folder,'Physical.lean'),'utf8');
  const predicate=physical.match(new RegExp('^(?:private )?def '+check+' : Hint → Cell → Bool := (FastReplay|Staged)\\.leaf ([^\\r\\n]+)','m'));
  if(!predicate)throw Error('Could not locate the checker for the physical rows');
  meshSound=predicate[1]==='FastReplay'?'SmallFastSumReplay.mesh_fast':'SmallSumReplay.mesh_staged';
  meshParameters=predicate[2];
}
for(const text of partTexts){
  const name='part'+text.padStart(3,'0');
  const priorRows=source.includes('private theorem '+name+'Row');
  if(priorRows&&!useMesh)continue;
  const payload=data.match(new RegExp('^def '+name+' : Bank := fastCoverBank% (\\d+)\\s+((?:"[\\d, ]+"\\s*)+)','m'));
  if(!payload)throw Error('Missing '+name+' geometry');
  const lo=Number(payload[1]),count=(payload[2].match(/\b\d+(?:,\d+){8}\b/g)||[]).length;
  if(count<1)throw Error('Empty '+name);
  const lines=[];
  const bank=streamed?name:'bank';
  for(let i=lo;i<lo+count;i++){
    const hint='⟨('+bank+'.get '+i+').hint⟩',region='('+bank+'.get '+i+').region.val';
    const proof=useMesh&&meshRows.has(i)
      ? meshSound+' '+meshParameters+' '+hint+' '+region+' '+meshNamespace+'.r'+i+' (by decide +kernel)'
      : 'by decide +kernel';
    lines.push('private theorem '+name+'Row'+i+' : '+check+' '+hint+' '+region+' = true := '+proof);
  }
  function combine(start,stop){
    if(stop===start+1)return name+'Row'+start;
    const mid=Math.floor((start+stop)/2);
    return '(Bool.and_eq_true_iff.mpr ⟨'+combine(start,mid)+','+combine(mid,stop)+'⟩)';
  }
  const joined=combine(lo,lo+count);
  const proof=cached?'Eq.mp (congrArg (fun f : Hint → Cell → Bool => '+name+'.test f = true) cache_eq) '+joined:joined;
  lines.push('','set_option exponentiation.threshold 1024 in','theorem '+name+'_ok : '+name+'.test checkLeaf = true :=',
    '  '+proof,'');
  if(priorRows){
    const start=source.indexOf('private theorem '+name+'Row'),end=source.indexOf('theorem '+name+'_ok',start);
    if(end<start)throw Error('Could not locate the conclusion of '+name);
    source=source.slice(0,start)+source.slice(end);
  }
  const leaf=new RegExp('^theorem '+name+'_ok\\b[\\s\\S]*?(?=^def part\\d+\\b|^private theorem part\\d+Row|^theorem part\\d+_ok\\b|^end \\S+)','m');
  if(!leaf.test(source))throw Error(name+' not found in '+file);
  source=source.replace(leaf,lines.join('\n')+'\n');
}
fs.writeFileSync(file,source);
