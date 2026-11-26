// Serialize existing exact Lean literals for the typed runtime ordinary-row checker.
const fs=require('node:fs'),path=require('node:path');
module.exports=function writeOrdinary(pack,file) {
  const dir=path.join('Borcea','Degree'+pack.degree+'Ordinary');
  const ids=new Set(pack.leaves.flatMap(x=>x.path??[]).filter(i=>i%2===0).map(i=>i/2));
  const rows=new Map();
  function tokens(s) {
    return [...s.matchAll(/\.(?:split|terminal|guarded|full|empty|ends)\b|\b(?:true|false)\b|-?\d+(?:\/\d+)?/g)]
      .map(m=>m[0].replace(/^\./,'')).join(' ');
  }
  for(const p of fs.readdirSync(dir).filter(f=>/^Part\d+\.lean$/.test(f))) {
    const text=fs.readFileSync(path.join(dir,p),'utf8');
    for(const m of text.matchAll(/^private def p(\d+) : TraceProfile := ([^\n]+)\n([\s\S]*?)(?=^private theorem checked\1\b)/gm)) {
      const id=Number(m[1]); if(!ids.has(id))continue;
      const cert=[...m[3].matchAll(/^private def (pos|neg|cover)\d+ : [^\n]+? := ([^\n]+)$/gm)];
      const rays=cert.length===2&&cert[0][1]==='pos'&&cert[1][1]==='neg';
      if(!rays&&(cert.length!==1||cert[0][1]!=='cover'))throw Error('Invalid certificate for ordinary '+id);
      rows.set(id,[id,tokens(m[2]),rays?'rays':'angular',...cert.map(v=>tokens(v[2]))].join(' '));
    }
  }
  if(rows.size!==ids.size)throw Error('Missing ordinary row source');
  fs.writeFileSync(file,[...rows.values()].join('\n')+'\n');
  const domain=fs.readFileSync(path.join(dir,'Rows.lean'),'utf8').match(/^def domain : Interval := ([^\n]+)/m)?.[1].trim();
  if(!domain)throw Error('Missing ordinary domain');
  return domain;
};
