function analyzer(){
 const mean=a=>a.reduce((s,x)=>s+x,0)/a.length;
 const variance=a=>a.length<2?NaN:a.reduce((s,x)=>s+(x-mean(a))**2,0)/(a.length-1);
 const keys=["0|0","0|1","1|0","1|1"];
 function rng(seed){let s=seed>>>0;return ()=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s/4294967296};}
 function check(rows,m){
  if(!Array.isArray(rows)||!rows.length||!Number.isInteger(m)||m<=0)throw Error("rows/m");
  const ids=new Set(),groups=Object.fromEntries(keys.map(k=>[k,[[],[]]]));
  for(let p of rows){
   if(typeof p.id!=="string"||!p.id||ids.has(p.id))throw Error("duplicate or invalid id");
   ids.add(p.id);
   if(![0,1].includes(p.arm)||![0,1].includes(p.target)||![0,1].includes(p.order))throw Error("factor values");
   if(!Number.isInteger(p.correct)||!Number.isInteger(p.observed)||p.correct<0||p.correct>p.observed||p.observed>m)throw Error("invalid score");
   groups[p.target+"|"+p.order][p.arm].push(p);
  }
  for(let k of keys)for(let arm of [0,1])if(groups[k][arm].length<2)throw Error("need at least two allocated participants per arm and stratum");
  return groups;
 }
 function analyze(rows,m=16,draws=9999,seed=1222026){
  const groups=check(rows,m),strata=keys.map(k=>groups[k]),all=rows.every(p=>p.observed===m);
  const low=p=>p.correct/m,high=p=>(p.correct+m-p.observed)/m;
  const bounds={lower:mean(strata.map(([c,t])=>mean(t.map(low))-mean(c.map(high)))),upper:mean(strata.map(([c,t])=>mean(t.map(high))-mean(c.map(low))))};
  const counts=keys.map(k=>({stratum:k,allocated:groups[k].map(a=>a.length),complete:groups[k].map(a=>a.filter(p=>p.observed===m).length)}));
  if(!all)return {status:"incomplete_outcomes",participants:rows.length,counts,missingness_bounds:bounds,primary_estimate:null,randomization_p:null,note:"No confirmatory complete-case inference substituted. Bounds use all randomized participants."};
  let s=strata.map(([c,t])=>[c.map(low),t.map(low)]);
  let effect=mean(s.map(([c,t])=>mean(t)-mean(c)));
  let se=Math.sqrt(s.reduce((v,[c,t])=>v+variance(c)/c.length+variance(t)/t.length,0)/16);
  let rand=rng(seed),extreme=0;
  if(!Number.isInteger(draws)||draws<99)throw Error("draw count");
  for(let i=0;i<draws;i++){
   let d=mean(s.map(([c,t])=>{let p=[...c,...t];for(let j=p.length-1;j>0;j--){let k=Math.floor(rand()*(j+1));[p[k],p[j]]=[p[j],p[k]];}return mean(p.slice(c.length))-mean(p.slice(0,c.length));}));
   if(Math.abs(d)>=Math.abs(effect)-1e-12)extreme++;
  }
  return {status:"complete",participants:rows.length,counts,primary_estimate:effect,neyman_se:se,normal_95:[effect-1.959963984540054*se,effect+1.959963984540054*se],randomization_p:(1+extreme)/(1+draws),draws,seed,missingness_bounds:bounds,unit:"participant; equal-weight four target/order strata; sharp-null randomization test"};
 }
 function planning(){
  const m=16,z=1.959963984540054+0.8416212335729143,rows=[];
  for(let rho of [0,.05,.1,.25,.5,1])for(let delta of [.05,.1,.15,.2]){
   let p0=.5,p1=p0+delta,v0=p0*(1-p0)*(1+(m-1)*rho)/m,v1=p1*(1-p1)*(1+(m-1)*rho)/m;
   let n=4*Math.ceil((z*z*(v0+v1)/delta**2)/4);
   rows.push({intraclass_correlation:rho,effect:delta,n_per_arm:n});
  }
  const cal=[];for(let rho of [0,.05,.1,.25,.5,1]){
    let v=.75*.25*(1+15*rho)/16,z=1.6448536269514722+1.2815515655446004;
    cal.push({intraclass_correlation:rho,margin:.05,n_per_arm:4*Math.ceil((2*v*z*z/.05**2)/4)});
  }
  return {main:rows,calibration:cal,scope:"Normal-approximation planning only. Main 80% power, two-sided alpha .05; equivalence 80% power at true difference 0, two one-sided alpha .05, margin .05; four balanced strata; no attrition or multiplicity inflation; ICC and effects are assumptions, not data."};
 }
 function qa(){
  let data=[];for(let target of [0,1])for(let order of [0,1])for(let arm of [0,1])for(let i=0;i<8;i++)data.push({id:`S${data.length}`,target,order,arm,observed:16,correct:(arm?12:8)+(i%3-1)});
  let result=analyze(data,16,999,73);if(result.status!=="complete"||Math.abs(result.primary_estimate-.25)>1e-12||result.randomization_p>.02)throw Error("effect fixture");
  let nullData=data.map(p=>({...p,correct:8})),nullResult=analyze(nullData,16,99,73);if(nullResult.primary_estimate!==0||nullResult.randomization_p!==1)throw Error("null fixture");
  let miss=data.map(p=>({...p}));miss[0].observed=0;miss[0].correct=0;
  let m=analyze(miss,16,99,73);if(m.primary_estimate!==null||m.missingness_bounds.lower>.25||m.missingness_bounds.upper<.25)throw Error("missing bounds");
  let reject=false;try{analyze([...data,data[0]])}catch(e){reject=true}if(!reject)throw Error("duplicate");
  return {status:"pass",tests:4,strong_effect:result,null_fixture:nullResult,missing_fixture:m,planning:planning(),synthetic_only:true};
 }
 return {analyze,planning,qa};
}
const A=analyzer();
if(require.main===module){let path=process.argv[2];if(path==="--qa")console.log(JSON.stringify(A.qa(),null,2));else if(path)console.log(JSON.stringify(A.analyze(JSON.parse(require("fs").readFileSync(path,"utf8"))),null,2));else throw Error("Use --qa or a complete pseudonymous aggregate JSON file");}
module.exports=A;
