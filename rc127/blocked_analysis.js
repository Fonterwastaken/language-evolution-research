function blocked(rows,m=16,draws=9999,seed=1292026){
 const mean=a=>a.reduce((s,x)=>s+x,0)/a.length;
 let groups=new Map(),ids=new Set();
 if(!Array.isArray(rows)||!Number.isInteger(m)||m<=0||!Number.isInteger(draws)||draws<99)throw Error("arguments");
 for(let p of rows){
  if(typeof p.id!=="string"||!p.id||ids.has(p.id))throw Error("duplicate or invalid id");ids.add(p.id);
  if(!Number.isInteger(p.block)||p.block<1||![0,1].includes(p.arm)||![0,1].includes(p.target)||![0,1].includes(p.order))throw Error("assignment fields");
  if(!Number.isInteger(p.correct)||!Number.isInteger(p.observed)||p.correct<0||p.correct>p.observed||p.observed>m)throw Error("score");
  let g=groups.get(p.block)||new Map(),k=`${p.target}|${p.order}|${p.arm}`;if(g.has(k))throw Error("duplicate assignment cell");g.set(k,p);groups.set(p.block,g);
 }
 if(groups.size<2||[...groups.values()].some(g=>g.size!==8))throw Error("requires at least two complete allocation blocks; do not silently discard partial enrollment");
 const pairs=[];for(let g of groups.values())for(let target of [0,1])for(let order of [0,1]){let c=g.get(`${target}|${order}|0`),t=g.get(`${target}|${order}|1`);pairs.push({stratum:`${target}|${order}`,lo:(t.correct-c.correct-(m-c.observed))/m,hi:(t.correct+m-t.observed-c.correct)/m,complete:c.observed===m&&t.observed===m});}
 const bounds={lower:mean(pairs.map(p=>p.lo)),upper:mean(pairs.map(p=>p.hi))};
 if(!pairs.every(p=>p.complete))return {status:"incomplete_outcomes",blocks:groups.size,participants:rows.length,missingness_bounds:bounds,primary_estimate:null,randomization_p:null};
 let d=pairs.map(p=>p.lo),effect=mean(d),extreme=0;
 function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32;}
 let exact=d.length<=16,total=exact?2**d.length:draws;
 for(let j=0;j<total;j++){let v=mean(d.map((x,i)=>(exact?((j>>i)&1):rand()<.5)?x:-x));if(Math.abs(v)>=Math.abs(effect)-1e-12)extreme++;}
 const strata=["0|0","0|1","1|0","1|1"].map(k=>pairs.filter(p=>p.stratum===k).map(p=>p.lo));
 let se=Math.sqrt(strata.reduce((s,a)=>s+a.reduce((v,x)=>v+(x-mean(a))**2,0)/((a.length-1)*a.length),0)/16);
 return {status:"complete",blocks:groups.size,participants:rows.length,primary_estimate:effect,neyman_se:se,normal_95:[effect-1.959963984540054*se,effect+1.959963984540054*se],randomization_p:exact?extreme/total:(extreme+1)/(total+1),randomization:"conditional arm flips within block × target × order pairs",permutations:total,exact,missingness_bounds:bounds};
}
function qa(){
 let rows=[];for(let block=1;block<=4;block++)for(let target of [0,1])for(let order of [0,1])for(let arm of [0,1])rows.push({id:`S${rows.length}`,block,target,order,arm,observed:16,correct:arm?12:8});
 let strong=blocked(rows);if(strong.primary_estimate!==.25||strong.randomization_p!==2/65536)throw Error("exact randomization");
 let n=blocked(rows.map(x=>({...x,correct:8})));if(n.primary_estimate!==0||n.randomization_p!==1)throw Error("null");
 let incomplete=rows.map(x=>({...x}));incomplete[0].observed=0;incomplete[0].correct=0;let miss=blocked(incomplete);if(miss.primary_estimate!==null||miss.missingness_bounds.lower>.25||miss.missingness_bounds.upper<.25)throw Error("missing");
 let reject=false;try{blocked(rows.slice(1))}catch(e){reject=true}if(!reject)throw Error("partial block");
 return {status:"pass",tests:4,strong,null:n,missing:miss,scope:"Synthetic exact permutation fixtures, no human data"};
}
if(require.main===module){let p=process.argv[2];if(p==="--qa")console.log(JSON.stringify(qa(),null,2));else if(p)console.log(JSON.stringify(blocked(JSON.parse(require("fs").readFileSync(p,"utf8"))),null,2));else throw Error("Use --qa or approved complete pseudonymous aggregate JSON");}
module.exports={blocked,qa};
