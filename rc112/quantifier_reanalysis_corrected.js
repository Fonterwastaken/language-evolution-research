// RC111: deterministic secondary analysis. Usage: node rc111/quantifier_reanalysis.js data.csv [data_allparticipants.csv]
// No raw data or individual records are emitted. Source hashes are those reported by OSF.
const fs=require("fs"),crypto=require("crypto");
function parseCSV(s){
 let rows=[],row=[],field="",quoted=false;
 for(let i=0;i<s.length;i++){let c=s[i];if(c==='"'){if(quoted&&s[i+1]==='"'){field+='"';i++;}else quoted=!quoted;}else if(c===','&&!quoted){row.push(field);field="";}else if(c==='\n'&&!quoted){row.push(field.replace(/\r$/,""));rows.push(row);row=[];field="";}else field+=c;}
 if(field||row.length){row.push(field.replace(/\r$/,""));rows.push(row);}if(quoted)throw Error("unclosed quote");return rows;
}
function rng(seed){return ()=>{seed|=0;seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return ((t^t>>>14)>>>0)/4294967296}}
function analyze(csv){
 const rows=parseCSV(csv),names=rows.shift().map(x=>x.replace(/\\_/g,"_").replace(/^\uFEFF/,""));
 const fields=["Subject","Training_correct","Testing_correct","Gleeb","Number_of_target"],ix=fields.map(x=>names.indexOf(x));if(ix.some(x=>x<0))throw Error("missing required fields "+names.join(","));
 const ps=new Map(),conditions=new Set(["atleastthree","atmosttwo","between3and6","even_quant","thefirstthree","thelastthree","notall","notonly"]);let bad=0,invalid=0;
 for(let row of rows){if(row.length!==names.length){bad++;continue;}let [id,train,test,cond,c]=ix.map(j=>row[j]);cond=cond.replace(/\\_/g,"_");if(!["0","1"].includes(train)&&!["0","1"].includes(test))continue;if(cond==="NA")cond="notonly";if(!conditions.has(cond))throw Error("Unexpected condition "+cond);if(!/^\d+$/.test(c)||+c>8){invalid++;continue;}let p=ps.get(id);if(!p){p={id,cond,train:[],test:[]};ps.set(id,p)}if(p.cond!==cond)throw Error("multiple conditions");if(["0","1"].includes(train))p.train.push([+c,+train]);if(["0","1"].includes(test))p.test.push([+c,+test]);}
 if(bad||invalid)throw Error("invalid rows "+bad+" / "+invalid);
 const all=[...ps.values()],eligible=all.filter(p=>p.train.length===84&&p.test.length===12);
 const groups={};for(const p of eligible){p.acc=p.train.reduce((a,t)=>a+t[1],0)/84;p.bin=p.acc<.5?0:p.acc<.65?1:p.acc<.8?2:p.acc<.9?3:4;(groups[p.cond]??=[]).push(p);}
 const rand=rng(20261216);
 for(const g of Object.values(groups)){g.sort((a,b)=>a.id.localeCompare(b.id,"en",{numeric:true}));for(let i=g.length-1;i>0;i--){let j=Math.floor(rand()*(i+1));[g[i],g[j]]=[g[j],g[i]];}g.forEach((p,i)=>p.fold=i%5);}
 const methods=["condition","history","count","history_count","personal_count"];
 const accum=[];
 const fit=(P,fn)=>{let m=new Map();for(let p of P)for(let [x,y] of p.test){let k=fn(p,x),v=m.get(k)||[0,0];v[0]+=y;v[1]++;m.set(k,v);}return m;};
 const rate=(m,k,mu,alpha)=>{let [a,n]=m.get(k)||[0,0];return (a+alpha*mu)/(n+alpha);};
 const k0=p=>p.cond,k1=p=>p.cond+"|"+p.bin,k2=(p,x)=>p.cond+"|"+x,k3=(p,x)=>p.cond+"|"+p.bin+"|"+x;
 for(let fold=0;fold<5;fold++){
  let train=eligible.filter(p=>p.fold!==fold),test=eligible.filter(p=>p.fold===fold);
  let [M0,M1,M2,M3]=[k0,k1,k2,k3].map(fn=>fit(train,fn));
  for(let p of test){let L=Object.fromEntries(methods.map(m=>[m,0])),B=Object.fromEntries(methods.map(m=>[m,0]));let personal=new Map();for(let [c,y] of p.train){let a=personal.get(c)||[0,0];a[0]+=y;a[1]++;personal.set(c,a);}
   for(let [x,y] of p.test){let a=rate(M0,k0(p),.5,2),b=rate(M1,k1(p),a,8),c=rate(M2,k2(p,x),a,8),d=rate(M3,k3(p,x),(b+c)/2,12),e=rate(personal,x,d,12);[a,b,c,d,e].forEach((v,i)=>{L[methods[i]]+=-(y*Math.log(v)+(1-y)*Math.log(1-v))/12;B[methods[i]]+=(y-v)**2/12;});}
   accum.push({cond:p.cond,L,B,train:p.acc,test:p.test.reduce((s,t)=>s+t[1],0)/12,unseen:p.test.filter(([c])=>!personal.has(c)).length});
  }
 }
 const numeric=new Set(["atleastthree","atmosttwo","between3and6","even_quant"]),round=x=>Number(x.toFixed(6)),mean=a=>a.reduce((s,v)=>s+v,0)/a.length;
 function summary(A){let rand=rng(1701),diff=A.map(p=>p.L.history_count-p.L.history),pers=A.map(p=>p.L.personal_count-p.L.history_count),boot=(D)=>{let b=[];for(let i=0;i<4000;i++){let s=0;for(let j=0;j<D.length;j++)s+=D[Math.floor(rand()*D.length)];b.push(s/D.length);}b.sort((a,b)=>a-b);return [round(b[100]),round(b[3900])];};
 return {participants:A.length,train_trials:A.length*84,test_trials:A.length*12,mean_train_accuracy:round(mean(A.map(p=>p.train))),mean_test_accuracy:round(mean(A.map(p=>p.test))),unseen_count_test_trials:A.reduce((s,p)=>s+p.unseen,0),metrics:Object.fromEntries(methods.map(m=>[m,{logloss:round(mean(A.map(p=>p.L[m]))),brier:round(mean(A.map(p=>p.B[m])))}])),count_added_to_history:{paired_logloss_change:round(mean(diff)),participant_bootstrap_95:boot(diff)},personal_count_added:{paired_logloss_change:round(mean(pers)),participant_bootstrap_95:boot(pers)}};}
 return {source_rows:rows.length,participants_with_any_trials:all.length,excluded_incomplete_subjects:all.length-eligible.length,columns:names,methods:"5-fold participant-disjoint, stratified by condition; fixed empirical shrinkage; predictions on held-out final test only; lower logloss/Brier better; bootstrap conditional on fitted predictions",all:summary(accum),numeric:summary(accum.filter(p=>numeric.has(p.cond))),by_condition:Object.fromEntries(Object.keys(groups).sort().map(g=>[g,summary(accum.filter(p=>p.cond===g))]))};
}
const hashes=["54d275b75c795ffed0a3c53b872547af4ac07134621f9de8da55ae46ca1e3d42","29d044acc589892728a6032aaf784092aa0cbe66bfebf1e4ec6c31ae1f94e1e7"];
const paths=process.argv.slice(2);if(paths.length<1||paths.length>2)throw Error("Pass original OSF data.csv and optionally data_allparticipants.csv");
const out=paths.map((path,i)=>{let b=fs.readFileSync(path),hash=crypto.createHash("sha256").update(b).digest("hex");if(hash!==hashes[i])throw Error("Source hash mismatch "+path);return analyze(b.toString("utf8"));});
console.log(JSON.stringify({cleaned:out[0],allparticipants_sensitivity:out[1]??null},null,2));
