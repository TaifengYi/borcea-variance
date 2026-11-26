// Replace verbose Lean constructor syntax with a compact elaborator on unbuilt parts.
const fs=require('node:fs'),path=require('node:path');
const [folder,input,...parts]=process.argv.slice(2);
if(!/^DeferredOrdinary\d+$/.test(folder??'')||!input||!parts.length)throw Error('Expected a deferred table, a runtime .rows file, and one or more PartNN names');
const rows=new Map(fs.readFileSync(input,'utf8').trim().split(/\r?\n/).map(row=>[Number(row.split(' ',1)[0]),row]));
for(const part of parts) {
  if(!/^Part\d+$/.test(part))throw Error('Invalid ordinary part');
  const file=path.join('Borcea',folder,part+'.lean'),source=fs.readFileSync(file,'utf8');
  if(source.includes('import Borcea.OrdinaryRowLiteral'))continue;
  const ids=[...source.matchAll(/^private def row(\d+) : Option \(OrdinaryRow domain\)/gm)].map(m=>Number(m[1]));
  const start=source.indexOf('private def p'), end=source.indexOf('def rowsPart');
  if(start<0||end<start||!ids.length||ids.some(id=>!rows.has(id)))throw Error('Incomplete ordinary group '+part);
  const defs=ids.map(id=>'private def row'+id+' : Option (OrdinaryRow domain) := ordinaryRow% domain "'+rows.get(id)+'"');
  fs.writeFileSync(file,['import Borcea.OrdinaryRowLiteral',source.slice(0,start),...defs,'',source.slice(end)].join('\n'));
}
