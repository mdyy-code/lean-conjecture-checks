// Exact, finite cross-checks for the selection lemma and sharpness.
// Run with node verify-naive.mjs. No packages or input files are needed.
import assert from "node:assert/strict";
function* multisets(n, max) {
  if (n===0) { yield []; return; }
  for (let a=0; a<=max; a++)
    for (const tail of multisets(n-1,a)) yield [a,...tail];
}
function* compositions(n, degree) {
  if (n===1) { yield [degree]; return; }
  for (let a=0; a<=degree; a++)
    for (const tail of compositions(n-1,degree-a)) yield [a,...tail];
}
function sum(a) {return a.reduce((x,y)=>x+y,0);}
function gcd(a,b) {return b===0?a:gcd(b,a%b);}
function lcmThrough(a) {
  let v=1;
  for(let i=1;i<=a;i++)v=v/gcd(v,i)*i;
  return v;
}
function check(z,e,d,tie) {
  const r=d%e, k=(d-r)/e;
  // H=P/Q. Denominators in all rows are scaled by the common factor e.
  const P=e*(k+1)*(k+2), Q=e*(k+2)-r;
  const scores=[];
  for (let i=0;i<z.length;i++) for (let j=1;j<=k+1;j++)
    scores.push({i,j,den:j<=k?e*j:Q});
  scores.sort((a,b)=>z[b.i]*a.den-z[a.i]*b.den || tie*(a.i-b.i) || a.j-b.j);
  const beta=z.map(()=>0);
  for(const item of scores.slice(0,d)) {
    beta[item.i]++;
    assert.equal(beta[item.i],item.j);
  }
  assert.equal(sum(beta),d);
  const last=scores[d-1];
  const tauP=e*z[last.i], tauQ=last.den;
  const L=lcmThrough(k+2);
  const v=z.map((w,i)=>w*(L/(beta[i]+1)));
  for (let i=0;i<z.length;i++) {
    const b=beta[i];
    assert(z[i]*tauQ>=tauP*b);
    // Multiply the component inequality by Q*L*e*tauQ.
    const left=(P-Q*(1+b))*v[i]*e*tauQ;
    const right=(d-e*b)*tauP*Q*L;
    assert(Number.isSafeInteger(left) && Number.isSafeInteger(right));
    assert(left<=right);
  }
  // Nonnegative terms: the sum of the e largest is maximal over all |F|<=e.
  v.sort((a,b)=>b-a);
  assert(P*sum(v.slice(0,e))<=Q*L*sum(z));
}
let selections=0, equalityCases=0, components=0;
for (let n=1;n<=8;n++) for(const z of multisets(n,5))
  for(let e=1;e<=n;e++) for(let d=1;d<4*e;d++) for(const tie of [-1,1]) {
    check(z,e,d,tie);
    selections++;
  }
for(let e=1;e<=7;e++) for(let a=1;a<=13;a++){
  const r=(a-1)%e, k=(a-1-r)/e, L=lcmThrough(a);
  const Hnum=e*(k+1)*(k+2), Hden=e*(k+2)-r;
  let min=Infinity;
  for(const gamma of compositions(e,a-1)){
    const q=sum(gamma.map(g=>L/(g+1)));
    assert(Number.isSafeInteger(q));
    min=Math.min(min,q);
    components++;
  }
  assert.equal(min*Hnum,L*e*Hden);
  assert(Hnum>=Math.ceil(a/e)*Hden);
  assert.equal(Hnum===Math.ceil(a/e)*Hden,r===0);
  equalityCases++;
}
console.log(JSON.stringify({selections,equalityCases,components},null,2));
