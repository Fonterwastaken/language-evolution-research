"use strict";
function createAnalysis(){
function choose(n,k){if(k<0||k>n)return 0n;k=Math.min(k,n-k);let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a}
function distribution(values,n){
let counts=Array(9).fill(0);for(let v of values){if(!Number.isInteger(v)||v<0||v>8)throw Error("score");counts[v]++}
let D=Array.from({length:n+1},()=>new Map());D[0].set(0,1n);
for(let s=0;s<=8;s++){let B=Array.from({length:n+1},()=>new Map());for(let i=0;i<=n;i++)for(let [z,w] of D[i])for(let k=0;k<=Math.min(counts[s],n-i);k++){let m=B[i+k],x=z+k*s;m.set(x,(m.get(x)||0n)+w*choose(counts[s],k))}D=B}
let den=choose(values.length,n);if([...D[n].values()].reduce((s,w)=>s+w,0n)!==den)throw Error("distribution mass");return {counts:D[n],den}
}
function analyze(rows){
let cells=Array.from({length:2},()=>Array.from({length:2},()=>[]));let ids=new Set();
for(let row of rows){let {id,target,channel,score}=row;if(typeof id!=="string"||!id||ids.has(id)||![0,1].includes(target)||![0,1].includes(channel)||!(score===null||Number.isInteger(score)&&score>=0&&score<=8))throw Error("invalid row");ids.add(id);cells[target][channel].push(score)}
let sizes=cells.flat().map(x=>x.length),n=sizes[0];if(n===0||sizes.some(x=>x!==n))throw Error("requires equal fixed allocation across all four cells");
const stats=cells.map(a=>a.map(v=>({assigned:v.length,missing:v.filter(x=>x===null).length,observedSum:v.reduce((s,x)=>s+(x??0),0)})));
let low=0,high=0;for(let t=0;t<2;t++){let [a,b]=stats[t];low+=b.observedSum-a.observedSum-8*a.missing;high+=b.observedSum-a.observedSum+8*b.missing}
let bounds=[low/(16*n),high/(16*n)];
if(stats.flat().some(x=>x.missing))return {nPerCell:n,stats,ittBounds:bounds,estimate:null,exactRandomizationP:null,reason:"missing outcomes; complete-case permutation is not an ITT test"};
let total=rows.reduce((s,x)=>s+x.score,0),treated=rows.filter(x=>x.channel===1).reduce((s,x)=>s+x.score,0),T=2*treated-total;
let [A,B]=cells.map(c=>distribution(c.flat(),n)),numer=0n,den=A.den*B.den;
for(let [a,v] of A.counts)for(let [b,w] of B.counts)if(Math.abs(2*(a+b)-total)>=Math.abs(T))numer+=v*w;
const gcd=(a,b)=>b?gcd(b,a%b):a,g=gcd(numer,den),pn=numer/g,pd=den/g,scale=10n**15n;
return {nPerCell:n,stats,ittBounds:bounds,estimate:T/(16*n),exactRandomizationP:{numerator:String(pn),denominator:String(pd),decimal:Number(pn*scale/pd)/Number(scale)},hoeffding95HalfWidth:Math.min(1,Math.sqrt(Math.log(40)/(2*n)))};
}
function check(){
const rows=(v)=>v.flatMap((a,t)=>a.flatMap((b,c)=>b.map((score,i)=>({id:`${t}-${c}-${i}`,target:t,channel:c,score}))));
let separated=analyze(rows([[[0,0],[8,8]],[[0,0],[8,8]]])),zero=analyze(rows([[[4,4],[4,4]],[[4,4],[4,4]]])),missing=analyze(rows([[[0,null],[8,8]],[[0,0],[8,null]]]));
if(separated.estimate!==1||separated.exactRandomizationP.numerator!=="1"||separated.exactRandomizationP.denominator!=="18"||zero.estimate!==0||zero.exactRandomizationP.decimal!==1||JSON.stringify(missing.ittBounds)!==JSON.stringify([.5,1])||missing.exactRandomizationP!==null)throw Error("fixtures");
let checks=0;for(let a=0;a<9;a+=2)for(let b=0;b<9;b+=2)for(let c=0;c<9;c+=2)for(let d=0;d<9;d+=2){
let vals=[a,b,c,d],D=distribution(vals,2),brute=new Map();for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)brute.set(vals[i]+vals[j],(brute.get(vals[i]+vals[j])||0n)+1n);if(D.counts.size!==brute.size||[...brute].some(([k,w])=>D.counts.get(k)!==w))throw Error("brute");checks++}
return {syntheticOnly:true,bruteDistributionChecks:checks,separated,zero,missing}
}
return {analyze,check};
}
const api=createAnalysis();
module.exports=api;
if(require.main===module) console.log(JSON.stringify(api.check(),null,2));
