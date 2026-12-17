"use strict";
function audit(){
const masks=[3,5,6,9,10,12],K0=[[4,4,4,4],[0,0,8,8],[4,4,4,4],[8,8,0,0]],K1=[[3,1,9,3],[1,3,3,9],[3,9,1,3],[9,3,3,1]],F=3,G=6;
function hist(rows){let M=new Map([["0,0,0,0",1n]]);for(const row of rows){let B=new Map();for(const [k,v] of M){let a=k.split(",").map(Number);for(let z=0;z<4;z++){if(!row[z])continue;let b=a.slice();b[z]++;let s=b.join(",");B.set(s,(B.get(s)||0n)+v*BigInt(row[z]));}}M=B;}return M}
function calc(K,r,prior){
let laws=prior.map(m=>{let pos=[],neg=[];for(let i=0;i<4;i++)for(let j=0;j<r;j++)((m>>i)&1?pos:neg).push(K[i]);let p=hist(pos),q=hist(neg),M=new Map();for(const [a,v] of p)for(const [b,w] of q)M.set(a+"|"+b,v*w);return M});
let keys=new Set(laws.flatMap(M=>[...M.keys()]));let den=16n**BigInt(4*r);
for(const M of laws)if([...M.values()].reduce((s,v)=>s+v,0n)!==den)throw Error("mass");
let tvNum=0n,cor=0n,one=0n,three=0n,fa=prior.indexOf(F),ga=prior.indexOf(G),miss=0n;
const iid=Array.from({length:16},(_,m)=>[1,0].flatMap(y=>Array.from({length:4},(_,z)=>K.reduce((s,row,i)=>s+(((m>>i)&1)===y?row[z]:0),0))));
for(const k of keys){let a=laws.map(M=>M.get(k)||0n);tvNum+=a[fa]>a[ga]?a[fa]-a[ga]:a[ga]-a[fa];let counts=k.split("|").flatMap(s=>s.split(",").map(BigInt));let ip=iid.map(row=>row.reduce((p,v,j)=>p*BigInt(v)**counts[j],1n));
for(const c of [0,2]){let yes=a.reduce((s,v,i)=>s+((prior[i]>>c&1)?v:0n),0n),no=a.reduce((s,v,i)=>s+((prior[i]>>c&1)?0n:v),0n);let correct=0n;for(let j of [fa,ga]){let d=(prior[j]>>c&1)?yes-no:no-yes;correct+=a[j]*(d>0n?2n:d===0n?1n:0n)}cor+=correct;if(c===0)one+=correct;else three+=correct;
let y=ip.reduce((s,v,m)=>s+((m>>c&1)?v:0n),0n),n=ip.reduce((s,v,m)=>s+((m>>c&1)?0n:v),0n);for(let j of [fa,ga]){let d=(prior[j]>>c&1)?y-n:n-y;miss+=a[j]*(d>0n?2n:d===0n?1n:0n)}
}}
if(prior.length===2&&cor!==4n*den+2n*tvNum)throw Error("bayes");
return {r,N:4*r,prior,states:keys.size,denominator:String(8n*den),numerator:String(cor),accuracy:Number(cor)/Number(8n*den),byCount:[Number(one)/Number(4n*den),Number(three)/Number(4n*den)],targetTV:Number(tvNum)/Number(2n*den),targetTVnumerator:String(tvNum),targetTVdenominator:String(2n*den),iidAll16PredictorAccuracy:Number(miss)/Number(8n*den),iidAll16Numerator:String(miss)};
}
let res=[];for(let [channel,K] of [[0,K0],[1,K1]])for(let r=1;r<=4;r++)for(let prior of [[F,G],masks]){let x=calc(K,r,prior);if(channel===0&&(x.accuracy!==.5||x.targetTV!==0||x.iidAll16PredictorAccuracy!==.5))throw Error("symmetry");res.push({channel,...x})}return res;
}
console.log(JSON.stringify(audit(),null,2));
