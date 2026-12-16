"use strict";
function naturalAudit(){
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k},p=[1,3,3,1],rules=[3,12,5,10];
 const J=Array.from({length:4},()=>Array(4).fill(0));
 for(let x=0;x<8;x++)for(let y=0;y<8;y++)J[pop(x)][pop(y)]+=3**(3-pop(x^y));
 const J2=Array.from({length:4},()=>Array(4).fill(0));
 for(let x=0;x<8;x++){J2[pop(x)][pop(x)]+=3;for(let i=0;i<3;i++)J2[pop(x)][pop(x^(1<<i))]++}
 const perm=[0,2,1,3],out=[];
 for(const [name,K,den] of [["independent bit flips",J,512],["one selected bit flip",J2,48]])for(let arm=0;arm<2;arm++){
  let A=arm===0?K:perm.map(i=>perm.map(j=>K[i][j]));
  if(A.some((r,i)=>r.reduce((s,x)=>s+x,0)*8!==p[i]*den||r[i]!==K[i][i]))throw Error("marginal");
  const L=rules.map(r=>Array.from({length:4},(_,z)=>[A.reduce((s,row,x)=>s+row[z]*(1-((r>>x)&1)),0),A.reduce((s,row,x)=>s+row[z]*((r>>x)&1),0)]).flat());
  const X=Array.from({length:4},()=>Array(4).fill(0n));function rec(l,k){if(k){for(let z=0;z<8;z++)rec(l.map((u,i)=>u*BigInt(L[i][z])),k-1);return}let mx=l.reduce((a,b)=>a>b?a:b);if(mx===0n)return;let w=l.map((v,i)=>v===mx?i:-1).filter(i=>i>=0);for(let i=0;i<4;i++)for(let j of w)X[i][j]+=l[i]*(12n/BigInt(w.length))}
  rec(Array(4).fill(1n),4);let d=12n*BigInt(den)**4n;if(X.some(r=>r.reduce((a,b)=>a+b,0n)!==d))throw Error("row");
  const a=X[0][2]+X[0][3],b=X[2][0]+X[2][1];if(a!==X[1][2]+X[1][3]||b!==X[3][0]+X[3][1]||a<=0n||b<=0n)throw Error("lumping");
  const gcd=(a,b)=>b?gcd(b,a%b):a,g=gcd(b,a+b);
  out.push({name,arm,joint:A,jointDen:den,ruleMasks:rules,prevalence:rules.map(r=>p.reduce((s,v,i)=>s+v*((r>>i)&1),0)/8),knownRuleAccuracy:L.map(l=>l.reduce((s,x,i)=>i%2===0?s+Math.max(x,l[i+1]):s,0)/den),stationaryMonotone:Number(b)/Number(a+b),stationaryExact:[String(b/g),String((a+b)/g)],classOffDiagonalNumerators:[String(a),String(b)],transitionDenominator:String(d)});
 }
 return out;
}
console.log(JSON.stringify(naturalAudit(),null,2));
