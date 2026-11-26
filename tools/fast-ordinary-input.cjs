// Select the algebraically equivalent integer logarithm test for unbuilt row parts.
const fs=require('node:fs');
for(const name of process.argv.slice(2)) {
  const text=fs.readFileSync(name,'utf8');
  if(text.includes('import Borcea.SmallFastOrdinary'))continue;
  if(!text.includes('import Borcea.OrdinaryRowData'))throw Error('Expected an ordinary row module: '+name);
  const result=text.replace('import Borcea.OrdinaryRowData','import Borcea.SmallFastOrdinary')
    .replace(/^(\s*\.rays .*?)\(by decide \+kernel\) \(by decide \+kernel\)$/gm,
      '$1(OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))')
    .replace(/^(\s*\.angular \S+) \(by decide \+kernel\)$/gm,
      '$1 (RadialCover.of_fast (by decide +kernel))');
  fs.writeFileSync(name,result);
}
