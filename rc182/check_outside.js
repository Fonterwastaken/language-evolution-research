"use strict";
function outsideAudit(){
const pop=x=>{let k=0;while(x){x&=x-1;k++}return k},gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const n=16,D=256,groups=[2,6,6,2],common=144,den=BigInt(n*n*D*D*common),rows=[];
for(let f=0;f<65536;f++){
 let k=pop(f),sq=0,sums=[0,0,0,0];
 for(let y=0;y<n;y++){let h=0;for(let x=0;x<n;x++)if(f>>x&1)h+=3**(4-pop(x^y));sq+=h*h;sums[pop(y&7)]+=h}
 let full=BigInt((n*sq-k*k*D*D)*common),count=BigInt(n*sums.reduce((s,v,i)=>s+v*v*(common/groups[i]),0)-k*k*D*D*common);
 if(count>full)throw Error("DPI");rows.push({f,full,count,conservative:(f&255)===(f>>>8)});
}
const knots=[[0n,1n],[83n,128n],[1n,1n]],bestAt=(u,v)=>{const a=den*49n*v/1024n,b=den*(v+2n*u)/48n;return a>b?a:b};
let checks=0,at=[];
for(let i=0;i<knots.length;i++){
 let [u,v]=knots[i],vals=rows.map(x=>v*x.count+u*(x.full-x.count)),best=vals.reduce((a,b)=>a>b?a:b);
 if(best!==bestAt(u,v))throw Error("envelope");let opts=rows.filter((x,j)=>vals[j]===best);checks+=rows.length;at.push({eta:knots[i].map(String),optima:opts.map(x=>x.f),conservative:opts.filter(x=>x.conservative).length});
 if(i){let [s,t]=knots[i-1],U=u*t+s*v,V=2n*v*t,mid=rows.map(x=>V*x.count+U*(x.full-x.count)),mx=mid.reduce((a,b)=>a>b?a:b);if(mx!==bestAt(U,V))throw Error("midpoint");let opt=rows.filter((x,j)=>mid[j]===mx);if(opt.some(x=>!x.conservative))throw Error("nonconservative optimum inside interval");checks+=rows.length;at.push({eta:[U,V].map(String),optima:opt.map(x=>x.f),conservative:opt.length});}
}
return {predicates:rows.length,denominator:String(den),checks,points:at};
}
function classifyFour(){
const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};let triples=[],ties=[];
for(let i=0;i<4;i++){let f=0,g=0;for(let x=0;x<16;x++){if(pop(x&~(1<<i))>=2)f+=2**x;if(pop(x)>=3||(pop(x)===2&&(x>>i&1)))g+=2**x}triples.push(f,65535-f);ties.push(g,65535-g)}
let all=[...triples,...ties].sort((a,b)=>a-b);if(new Set(all).size!==16)throw Error("class");return {threePersonMajorities:triples.sort((a,b)=>a-b),fourPersonWithDistinguishedTieBreaker:ties.sort((a,b)=>a-b),all};
}
console.log(JSON.stringify({outside:outsideAudit(),four:classifyFour()},null,2));
