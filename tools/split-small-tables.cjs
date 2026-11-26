// Split the independent scalar lookup tables so each kernel run releases its memory.
const fs = require('node:fs');
const [name,mode] = process.argv.slice(2);
if (!/^(?:Small|Pruned|RefinedSmall)Bank\d+$/.test(name??'')) throw Error('Expected a small degree bank name');
const dir='Borcea/'+name, file=dir+'/Tables.lean';
const text=fs.readFileSync(file,'utf8').replaceAll('\r','');
const checkedLog='private theorem logChecked {x v : ℚ} (h : Support.fastLogUpperOK x v = true) : Support.logUpperOK x v = true := by\n'+
  '  rwa [Support.fastLogUpperOK_eq] at h\n\n';
const useFastLogs=src=>src.replace(/^(private def log\d+ : LogRow := .*),by decide \+kernel⟩$/gm,
  '$1,logChecked (by decide +kernel)⟩');
if(mode==='--inline') {
  if(text.includes(checkedLog))process.exit(0);
  const updated=useFastLogs(text);
  if(updated===text)throw Error('Missing ordinary logarithm declarations in '+file);
  fs.writeFileSync(file,'import Borcea.SmallFastLog\n'+updated.replace('private def log0 : LogRow',checkedLog+'private def log0 : LogRow'));
  process.exit(0);
}
if (!text.includes('private def energy0 ')) throw Error('Input tables have already been split');
const start=text.indexOf('private def energy0 '), head=text.slice(0,start);
const ns='Borcea.LowDegreeCover.'+name, footer='\nend '+ns+'\n';
const clauses=['energy','log','power','path','mass','factor'];
const getPos=k=>text.indexOf('private def '+k+'0 ',start);
const tables=text.indexOf('def tables :',start);
const modules=[];
for(const [i,key] of clauses.entries()) {
  const lo=getPos(key), hi=i+1<clauses.length?getPos(clauses[i+1]):tables;
  if(lo<0||hi<=lo)throw Error('Cannot locate '+key);
  const dest='Input'+key[0].toUpperCase()+key.slice(1);
  let body=text.slice(lo,hi);
  let header=head;
  if(key==='log') {
    header='import Borcea.SmallFastLog\n'+head;
    body=checkedLog+useFastLogs(body);
  }
  fs.writeFileSync(dir+'/'+dest+'.lean',header+body+footer);
  modules.push('Borcea.'+name+'.'+dest);
}
fs.writeFileSync(file,modules.map(m=>'import '+m).join('\n')+'\n'+
  head.slice(head.indexOf('namespace '))+text.slice(tables));
console.log(modules.join(' '));
