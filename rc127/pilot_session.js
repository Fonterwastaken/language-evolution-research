function createStudy(randomInt,makeId){
 const matrices=[[[4,4,4,4],[0,8,0,8],[4,4,4,4],[8,0,8,0]],[[3,9,1,3],[1,3,3,9],[3,1,9,3],[9,3,3,1]]],sessions=new Map();
 const truth=(target,k)=>+(target===0?k<=2:k===2||k===3);
 function shuffle(xs){let a=xs.slice();for(let j=a.length-1;j>0;j--){let i=randomInt(j+1);[a[j],a[i]]=[a[i],a[j]]}return a;}
 // Complete blocks of eight target×order×arm assignments. A real study needs
 // concealed server-controlled enrollment and durable, transactional allocation.
 let block=[],blockId=0;
 function alloc(){if(!block.length){blockId++;block=shuffle(Array.from({length:8},(_,i)=>({arm:i&1,target:(i>>1)&1,order:i>>2,block:blockId})));}return block.pop()}
 function draw(s){let k=1+randomInt(4),v=randomInt(16),z=0,Q=matrices[s.arm][k-1];while(v>=Q[z])v-=Q[z++];let cues=[z&1,z>>1];if(s.order)cues.reverse();return {k,cues,label:truth(s.target,k)};}
 function build(s){
  const familiarization=Array.from({length:24},()=>{let x=draw(s);return {phase:"familiarization",dots:shuffle(Array.from({length:5},(_,i)=>+(i<x.k))),cues:x.cues}});
  const acquisition=Array.from({length:24},()=>{let x=draw(s);return {phase:"acquisition",cues:x.cues,label:x.label}});
  const tests=[];for(let k of [1,2,3,4])for(let n of [6,7])for(let rep=0;rep<4;rep++)tests.push({phase:"test",dots:shuffle(Array.from({length:n},(_,i)=>+(i<k))),conflict:k===1||k===3,truth:truth(s.target,k)});
  return [...familiarization,...acquisition,...shuffle(tests)];
 }
 function view(s){
  const t=s.trials[s.index];
  if(!t)return {id:s.id,done:true};
  const item={id:s.id,index:s.index,phase:t.phase};
  if(t.phase==="familiarization"){item.dots=t.dots.slice();item.cues=t.cues.slice()}
  else if(t.phase==="acquisition"){item.cues=t.cues.slice();item.example_label=t.label}
  else item.dots=t.dots.slice();
  return item;
 }
 function start(){
  const id=makeId();if(typeof id!=="string"||!id||sessions.has(id))throw Error("session identity");
  let s={id,...alloc(),index:0,observed:0,correct:0,withdrawn:false};s.trials=build(s);sessions.set(id,s);return view(s);
 }
 function get(id){let s=sessions.get(id);if(!s||s.withdrawn)throw Error("invalid session");return s}
 function next(id,index,response){
  let s=get(id);if(index!==s.index||s.index>=s.trials.length)throw Error("stale or invalid trial");
  let t=s.trials[s.index];
  if(t.phase==="test"){if(![0,1].includes(response))throw Error("binary response required");if(t.conflict){s.observed++;s.correct+=+(response===t.truth)}}
  else if(response!==null)throw Error("no response expected");
  s.index++;return view(s);
 }
 function withdraw(id){let s=get(id);s.withdrawn=true;s.trials=[];s.observed=0;s.correct=0;return {id,done:true}}
 // Researcher-only function. Never expose this over a participant-facing endpoint.
 function aggregates(){return [...sessions.values()].map(({id,arm,target,order,block,observed,correct})=>({id,arm,target,order,block,observed,correct}))}
 return {start,next,view:id=>view(get(id)),withdraw,aggregates};
}
function qa(){
 let seed=1272026,id=0;
 function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n)}
 let study=createStudy(rand,()=>`synthetic-${++id}`),checks=0;
 function assert(h,m){if(!h)throw Error(m);checks++}
 function rejects(fn){let pass=false;try{fn()}catch{pass=true}return pass}
 for(let i=0;i<256;i++){
  let t=study.start(),sid=t.id;
  assert(rejects(()=>study.next(sid,-1,null)),"stale request accepted");
  let phase=[0,0,0];
  while(!t.done){
   assert(!["arm","target","order","truth","conflict","answer_key","trials","seed","block"].some(k=>k in t),"key leak");
   assert(Object.keys(t).sort().join(",")===(t.phase==="familiarization"?"cues,dots,id,index,phase":t.phase==="acquisition"?"cues,example_label,id,index,phase":"dots,id,index,phase"),"payload whitelist");
   let prev=t.index,p=t.phase;phase[["familiarization","acquisition","test"].indexOf(p)]++;
   let response=p==="test"?rand(2):null;t=study.next(sid,prev,response);
   assert(rejects(()=>study.next(sid,prev,response)),"duplicate accepted");
  }
  assert(phase.join(",")==="24,24,32","phase counts");
 }
 let agg=study.aggregates(),count={};for(let s of agg){assert(s.observed===16&&s.correct>=0&&s.correct<=16,"invalid score");let k=`${s.arm}|${s.target}|${s.order}`;count[k]=(count[k]||0)+1;}
 assert(Object.keys(count).length===8&&Object.values(count).every(n=>n===32),"unbalanced allocations");
 let w=study.start();study.withdraw(w.id);assert(rejects(()=>study.view(w.id)),"withdrawal failed");assert(study.aggregates().find(s=>s.id===w.id).observed===0,"withdrawal data");
 return {status:"pass",synthetic_completed_sessions:256,synthetic_withdrawals:1,checks,allocation:count,scope:"In-memory server-side state machine only. No human data, HTTP deployment, approved consent or persistence."};
}
if(require.main===module)console.log(JSON.stringify(qa(),null,2));
module.exports={createStudy,qa,createLocalQAStudy:()=>{const {randomInt,randomUUID}=require("node:crypto");return createStudy(randomInt,randomUUID)}};
