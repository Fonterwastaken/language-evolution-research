"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto"),{once}=require("node:events");
const {makeServer}=require("./server.js");
const {createSessionApi}=require("./controller.js");
const {randomPacket}=require("../rc195/stimulus_protocol.js");
const fields={familiarize:"count,index,phase,signals,total",train:"index,label,phase,sentence,signals,total",test:"blue,index,phase,sentence,total",done:"phase"};
let states=0,rejected=0;
function check(s){assert.equal(Object.keys(s).sort().join(","),fields[s.phase]);states++}
async function main(){
 let key;let api=createSessionApi({makePacket:(...a)=>{const p=randomPacket(...a);key=p.researcher;return p},randomInt:crypto.randomInt,makeId:()=>crypto.randomBytes(24).toString("hex")});
 for(const c of [0,1])for(const t of [3,6])for(const r of [2,4]){
  const id=api.create(c,t,r);let prev;
  for(;;){let s=api.state(id);check(s);
   if(prev){assert.throws(()=>api.submit(id,prev));rejected++}
   if(s.phase==="done"){assert.deepEqual(api.researcherResult(id),{channel:c,target:t,score:8,agreement:8});break}
   const data={phase:s.phase,index:s.index,...(s.phase==="test"?{answer:key.test[s.index-1].correct}:{})};
   assert.throws(()=>api.submit(id,{...data,target:t}));rejected++;api.submit(id,data);prev=data;
  }
 }
 const server=makeServer().listen(0,"127.0.0.1");await once(server,"listening");
 const base="http://127.0.0.1:"+server.address().port;
 try{
  const request=(p,body,cookie,origin=base)=>fetch(base+p,{method:"POST",headers:{"Content-Type":"application/json",Origin:origin,...(cookie?{Cookie:cookie}:{})},body:JSON.stringify(body)});
  assert.equal((await fetch(base+"/controller.js")).status,404);
  assert.equal((await fetch(base+"/result")).status,404);
  assert.equal((await fetch(base+"/state")).status,400);
  assert.equal((await request("/start",{},null,"http://elsewhere.test")).status,403);
  let start=await request("/start",{});assert.equal(start.status,200);
  let header=start.headers.get("set-cookie");assert.match(header,/HttpOnly; SameSite=Strict/);
  let cookie=header.split(";")[0],s=await start.json();
  let httpStates=0,httpRejections=0,prev;
  for(;;){check(s);httpStates++;
   if(prev){assert.equal((await request("/step",prev,cookie)).status,400);httpRejections++}
   if(s.phase==="done")break;
   let d={phase:s.phase,index:s.index,...(s.phase==="test"?{answer:true}:{})};
   assert.equal((await request("/step",{...d,target:3},cookie)).status,400);httpRejections++;
   let res=await request("/step",d,cookie);assert.equal(res.status,200);s=await res.json();prev=d;
  }
  assert.equal((await fetch(base+"/result",{headers:{Cookie:cookie}})).status,404);
  assert.equal(httpStates,41);assert.equal(httpRejections,80);
  console.log(JSON.stringify({controllerSessions:8,controllerStateChecks:states-httpStates,controllerRejected:rejected,httpSessionStates:httpStates,httpRejected:httpRejections,privateRoutesBlocked:true,scope:"synthetic HTTP QA; no browser rendering or human data"},null,2));
 }finally{server.closeAllConnections();server.close()}
}
main().catch(e=>{console.error(e);process.exitCode=1});
