function engine(){
 const tables=[[4,4,4,4],[0,8,0,8],[4,4,4,4],[8,0,8,0]],other=[[3,9,1,3],[1,3,3,9],[3,1,9,3],[9,3,3,1]],truth=(target,k)=>+(target===0?k<=2:k===2||k===3);
 function rng(seed){let s=seed>>>0;return ()=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s/4294967296};}
 function shuffle(a,r){a=a.slice();for(let i=a.length-1;i>0;i--){let j=Math.floor(r()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;}
 function session(seed,arm,target,swap){
  if(![0,1].includes(arm)||![0,1].includes(target)||![0,1].includes(swap))throw Error("factor values");
  let random=rng(seed),Q=arm?other:tables;
  function sample(){let k=1+Math.floor(random()*4),v=Math.floor(random()*16),z=0;while(v>=Q[k-1][z])v-=Q[k-1][z++];let bits=[z&1,z>>1];if(swap)bits.reverse();return {k,cues:bits,y:truth(target,k)};}
  // Separate calibration is target-independent: both visible counts and cues.
  let calibration=Array.from({length:24},()=>{let {k,cues}=sample();return {k,cues};});
  let acquisition=Array.from({length:24},()=>{let {cues,y}=sample();return {cues,example_label:y};});
  let tests=[];for(let k of [1,2,3,4])for(let n of [6,7])for(let rep=0;rep<4;rep++){let dots=shuffle(Array.from({length:n},(_,i)=>+(i<k)),random);tests.push({dots,conflict:k===1||k===3,truth:truth(target,k)});}
  tests=shuffle(tests,random);
  return {calibration,acquisition,tests:tests.map(({dots})=>({dots})),answer_key:tests.map(({conflict,truth})=>({conflict,truth})),metadata:{seed,arm,target,swap}};
 }
 return {session,tables,other,truth};
}
function qa(){
 const E=engine();let sessions=0,trials=0,tests=0;for(let seed=1;seed<=256;seed++)for(let a of [0,1])for(let t of [0,1])for(let s of [0,1]){
 let x=E.session(seed,a,t,s),y=E.session(seed,a,1-t,s);
 if(JSON.stringify(x.calibration)!==JSON.stringify(y.calibration)||JSON.stringify(x.tests)!==JSON.stringify(y.tests))throw Error("target leakage outside labels");
 if(x.acquisition.length!==24||x.tests.length!==32||x.answer_key.filter(z=>z.conflict).length!==16)throw Error("counts");
 if(x.acquisition.some(z=>Object.keys(z).sort().join(",")!=="cues,example_label"))throw Error("acquisition leakage");
 if(x.tests.some(z=>Object.keys(z).join(",")!=="dots"))throw Error("test leakage");
 for(let i=0;i<x.tests.length;i++){let k=x.tests[i].dots.reduce((s,v)=>s+v,0);if(x.answer_key[i].truth!==E.truth(t,k))throw Error("bad key");}
 sessions++;trials+=24;tests+=32;
 }
 return {status:"pass",synthetic_sessions:sessions,training_records:trials,test_records:tests,scope:"deterministic QA only, no humans; no participant-facing answer-key export. Local demo is not secure against browser inspection."};
}
if(typeof module!=='undefined')module.exports={engine,qa};
