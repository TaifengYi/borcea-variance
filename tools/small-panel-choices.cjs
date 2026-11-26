const {supportPicker} = require('./low-degree-support-path.cjs');

// Each two-bit digit chooses one proved panel bound. Lean recomputes the
// selected bound and accepts the leaf only when the exact score is below one.
function makePanelChoices(prefix, n) {
  const pick = supportPicker(prefix, n, {geometric:true});
  const m = n-1;
  const omission = (m/(m-1))**((m-1)/2);
  return (b, leaf) => {
    if (leaf.code !== 14) return 0n;
    const [al,ah,rl,rh,sl,sh] = b;
    const ids = [...new Set((leaf.path??[]).map(token=>Math.floor(token/2)))];
    const {V,R} = pick(14,b,ids);
    const H = Math.max(rl*rl+Math.min((1-V)*(1-sh),(1-V)*(1-sl)),
      1-(ah*ah+V)*(sh-rl*rl),2*Math.min(al*R,ah*R)-ah*ah*sh);
    const A = al*al*sl;
    const f = (1-22/49*n**(-3/11)/m)**(7/11)*sh**(4/11);
    const K = Math.min(Math.sqrt(Math.max(0,V*sh)),Math.sqrt(Math.max(0,1-H)),1-A/(4*al+2),f);
    const cb = Math.min(Math.sqrt(sh),omission*sh);
    const cl = Math.min(1,omission*omission*sh);
    let mask = 0n;
    for (let j=0; j<leaf.panels; j++) {
      const l=j/leaf.panels, u=(j+1)/leaf.panels, d=Math.max(0,1-ah*u);
      const values=[0,0,0,0];
      for (const [x,w] of [[l,2*l+u],[u,l+2*u]]) {
        const v=Math.max(0,1-H*x-A*x*(1-x)), e=Math.max(0,1-x*(1-K));
        values[0]+=w*cb*v**((m-1)/2);
        values[1]+=w*cl*e**(m-1);
        values[2]+=w*sh*Math.max(0,(m*v-d*d)/(m-1))**((m-1)/2);
        values[3]+=w*sh*Math.max(0,(m*e-d)/(m-1))**(m-1);
      }
      const best=values.indexOf(Math.min(...values));
      mask |= BigInt(best) << BigInt(2*j);
    }
    return mask;
  };
}

module.exports = {makePanelChoices};
