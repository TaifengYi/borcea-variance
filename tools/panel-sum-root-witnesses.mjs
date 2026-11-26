// Supply bounding squares for the half-integral powers in an existing file
// of integer mesh statements. Each generated term has its original type.
import fs from 'node:fs';
import {panelSum} from './panel-sums.mjs';

const [input,output,limit]=process.argv.slice(2);
if(!input||!output) throw Error('Expected input and output Lean source paths');
let count=0,converted=0;
const src=fs.readFileSync(input,'utf8').replaceAll('\r\n','\n');
const transformed=src.replace(/^import Borcea\.PanelSum$/m,'import Borcea.PanelSumRoots')
  .replace(/^def (\w+) : Verified := ⟨(⟨⟨([-\d,]+)⟩,(\d+),(\d+),(\d+),(\d+)⟩),by decide \+kernel⟩$/gm,
    (decl,name,record,coeff,m,N,mask,bound)=>{
      if(count++>=Number(limit??Infinity)) return '';
      if(BigInt(m)%2n!==0n) return decl;
      let roots=0n;
      const actual=panelSum(coeff.split(','),m,N,mask,(j,side,q)=>{
        if(q>=1n<<48n) throw Error('Square root exceeds packed width');
        roots|=q<<(96n*j+48n*side);
      });
      if(actual!==BigInt(bound)) throw Error('Witness coefficient mismatch at '+name);
      if(!roots) return decl;
      converted++;
      return 'def '+name+' : Verified := withRoots '+record+' '+roots+' (by decide +kernel)';
    });
if(!count) throw Error('No mesh records found');
fs.writeFileSync(output,transformed);
console.log('Wrote '+converted+' square-root witnesses in '+Math.min(count,Number(limit??Infinity))+' mesh records');
