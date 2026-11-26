// A separate arithmetic proof may verify identical bank literals with the same checker.
const fs=require('node:fs'),path=require('node:path');
const [bank,verified,...streams]=process.argv.slice(2);
if(![bank,verified].every(s=>/^[A-Z][A-Za-z0-9]*$/.test(s??''))||!streams.length)throw Error('Expected receiving bank, verified bank, and streams');
for(const stream of streams) {
  if(!/^Stream\d+$/.test(stream))throw Error('Invalid proof stream');
  const file=path.join('Borcea',bank,stream+'.lean'), source=fs.readFileSync(file,'utf8');
  const mod='Borcea.'+verified+'.'+stream,ns='Borcea.LowDegreeCover.'+verified+'.'+stream;
  if(source.includes('import '+mod+'\n'))continue;
  const other=fs.readFileSync(path.join('Borcea',verified,stream+'.lean'),'utf8');
  let count=0;
  const result=source.replace(/^theorem (part\d+)_ok : \1\.test checkLeaf=true := by decide \+kernel$/gm,
    (_,p)=>{
      const otherProof=new RegExp('^theorem '+p+'_ok\\s*:\\s*'+p+'\\.test\\s+checkLeaf\\s*=\\s*true\\b','m');
      if(!otherProof.test(other))throw Error('Missing proof for '+p);
      count++;
      return 'theorem '+p+'_ok : '+p+'.test checkLeaf=true :=\n'+
        '  Eq.mpr (congrArg (fun b : FastCover.Bank => b.test checkLeaf = true)\n'+
        '    (show '+p+' = '+ns+'.'+p+' from rfl)) '+ns+'.'+p+'_ok';
    });
  if(!count)throw Error('No original arithmetic proofs found in '+file);
  fs.writeFileSync(file,'import '+mod+'\n'+result);
  console.log(bank+'.'+stream,count+' verified parts identified by equality');
}
