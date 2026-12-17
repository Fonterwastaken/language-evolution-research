"use strict";
function createProtocol(){
const K=[[[4,4,4,4],[0,0,8,8],[4,4,4,4],[8,8,0,0]],[[3,1,9,3],[1,3,3,9],[3,9,1,3],[9,3,3,1]]];
const F=3,G=6,truth=(m,k)=>Boolean((m>>(k-1))&1);
function shuffle(a,rng){a=a.slice();for(let i=a.length-1;i>0;i--){let j=rng(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}
function cue(k,channel,u){let a=K[channel][k-1];for(let z=0;z<4;z++){if(u<a[z])return z;u-=a[z]}throw Error("bad draw")}
const swap=k=>k===1?3:k===3?1:k;
function packet({channel,target,r,counts,draws,layoutOrder,cueOrder,flips}){
if(![0,1].includes(channel)||![F,G].includes(target)||!Number.isInteger(r)||r<1||counts.length!==4*r||draws.length!==4*r||[1,2,3,4].some(k=>counts.filter(x=>x===k).length!==r)||draws.some(x=>!Number.isInteger(x)||x<0||x>=16))throw Error("bad input");
if(![0,1].includes(cueOrder)||flips.length!==2||flips.some(x=>![0,1].includes(x))||layoutOrder.length!==16||new Set(layoutOrder).size!==16||layoutOrder.some(x=>!Number.isInteger(x)||x<0||x>=16))throw Error("bad metadata");
const raw=counts.map((k,i)=>cue(k,channel,draws[i]));
const encode=z=>{let v=[z>>1,z&1];if(cueOrder)v.reverse();return v.map((x,j)=>x^flips[j]);};
const train=counts.map((k,i)=>({trial:i+1,signals:encode(raw[i]),sentence:"Dax of the circles are blue.",label:truth(target,k)}));
const templates=Array.from({length:16},(_,i)=>{let k=1+Math.floor(i/4),j=i%4;return {count:k,blue:Array.from({length:5},(_,t)=>((t+j)%5)<k)}});
const test=layoutOrder.map((ix,i)=>({trial:train.length+i+1,sentence:"Dax of the circles are blue.",blue:templates[ix].blue}));
return {participant:{version:"rc195-qa",train,test},researcher:{version:"rc195-qa",channel,target,r,cueOrder,flips,counts,draws,raw,layoutOrder,test:test.map((t,i)=>({trial:t.trial,count:templates[layoutOrder[i]].count,correct:truth(target,templates[layoutOrder[i]].count),conflict:[1,3].includes(templates[layoutOrder[i]].count)}))}};
}
function randomPacket(channel,target,r,rng){return packet({channel,target,r,counts:shuffle(Array.from({length:4*r},(_,i)=>1+Math.floor(i/r)),rng),draws:Array.from({length:4*r},()=>rng(16)),layoutOrder:shuffle(Array.from({length:16},(_,i)=>i),rng),cueOrder:rng(2),flips:[rng(2),rng(2)]})}
function check(){
let n=0,coupled=0,distinct=0;
for(let seed=1;seed<=64;seed++){let s=seed,rng=m=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return Math.floor(s/4294967296*m)};
for(let r of [2,4])for(let ch of [0,1]){
const {researcher:a,participant:P}=randomPacket(ch,F,r,rng);let b=packet({...a,target:G,counts:a.counts.map(swap)});
if(ch===0){if(JSON.stringify(P)!==JSON.stringify(b.participant))throw Error("whole participant packet mismatch");coupled++;}else if(JSON.stringify(P)!==JSON.stringify(b.participant))distinct++;
for(const x of [{researcher:a,participant:P},b]){
let q=x.participant,key=x.researcher;if(Object.keys(q).sort().join(",")!=="test,train,version"||q.train.some(t=>Object.keys(t).sort().join(",")!=="label,sentence,signals,trial")||q.test.some(t=>Object.keys(t).sort().join(",")!=="blue,sentence,trial"))throw Error("schema");
if(q.train.filter(t=>t.label).length!==2*r||q.test.length!==16||key.test.filter(t=>t.conflict).length!==8)throw Error("quota");
for(let k=1;k<=4;k++){let layouts=q.test.filter(t=>t.blue.filter(Boolean).length===k);if(layouts.length!==4||new Set(layouts.map(t=>t.blue.join(","))).size!==4)throw Error("layouts")}
if(q.test.some((t,i)=>truth(key.target,t.blue.filter(Boolean).length)!==key.test[i].correct))throw Error("key");n++;
}
}
}
if(distinct===0)throw Error("separated fixtures all equal");
return {packetChecks:n,exactCoupledPacketEqualities:coupled,separatedCoupledFixturesDiffer:distinct,warning:"Synthetic QA only; not a deployed participant study."};
}
return {packet,randomPacket,check};
}
const api=createProtocol();
module.exports=api;
if(require.main===module) console.log(JSON.stringify(api.check(),null,2));
