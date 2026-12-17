"use strict";
function createSessionApi({makePacket,randomInt,makeId}){
const sessions=new Map(),K=[[[4,4,4,4],[0,0,8,8],[4,4,4,4],[8,8,0,0]],[[3,1,9,3],[1,3,3,9],[3,9,1,3],[9,3,3,1]]];
const copy=x=>JSON.parse(JSON.stringify(x));
function shuffle(a){for(let i=a.length-1;i>0;i--){let j=randomInt(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}
function create(ch,target,r){
if(![0,1].includes(ch)||![3,6].includes(target)||![2,4].includes(r)||sessions.size>=100)throw Error("configuration or capacity");
const {participant:p,researcher:k}=makePacket(ch,target,r,randomInt);
const calibration=shuffle(Array.from({length:16},(_,i)=>1+(i%4))).map(count=>{
let u=randomInt(16),z=0;while(u>=K[ch][count-1][z])u-=K[ch][count-1][z++];
let bits=[z>>1,z&1];if(k.cueOrder)bits.reverse();bits=bits.map((x,j)=>x^k.flips[j]);
return {signals:bits,count};
});
const id=makeId();if(sessions.has(id))throw Error("id collision");
sessions.set(id,{p,k,calibration,phase:"familiarize",i:0,answers:[]});return id;
}
function state(id){
let s=sessions.get(id);if(!s)throw Error("unknown session");
if(s.phase==="done")return {phase:"done"};
if(s.phase==="familiarize"){let a=s.calibration[s.i];return copy({phase:s.phase,index:s.i+1,total:16,signals:a.signals,count:a.count})}
let a=s.phase==="train"?s.p.train[s.i]:s.p.test[s.i];return copy({phase:s.phase,index:s.i+1,total:s.phase==="train"?s.p.train.length:16,...(s.phase==="train"?{signals:a.signals,label:a.label}:{blue:a.blue}),sentence:a.sentence});
}
function submit(id,body){
const s=sessions.get(id);if(!s)throw Error("unknown session");
if(!body||typeof body!=="object"||Array.isArray(body)||body.phase!==s.phase||body.index!==s.i+1||s.phase==="done")throw Error("stale or invalid step");
const fields=Object.keys(body).sort().join(",");
if(s.phase==="test"){if(fields!=="answer,index,phase"||typeof body.answer!=="boolean")throw Error("bad answer");s.answers.push(body.answer)}
else if(fields!=="index,phase")throw Error("bad fields");
s.i++;
const total=s.phase==="familiarize"?16:s.phase==="train"?s.p.train.length:16;
if(s.i===total){s.phase=s.phase==="familiarize"?"train":s.phase==="train"?"test":"done";s.i=0}
return state(id);
}
function researcherResult(id){
let s=sessions.get(id);if(!s||s.phase!=="done")throw Error("incomplete");
let score=0,agreement=0;for(let i=0;i<16;i++){let t=s.k.test[i];if(s.answers[i]===t.correct){if(t.conflict)score++;else agreement++}}
return {target:s.k.target,channel:s.k.channel,score,agreement};
}
return {create,state,submit,researcherResult,remove:id=>sessions.delete(id)};
}
module.exports={createSessionApi};
