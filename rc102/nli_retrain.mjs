// RC96: connector run used the decoded text returned for the pinned blob.
// This local wrapper checks original bytes before running the same algorithm.
import fs from 'node:fs'; import crypto from 'node:crypto';
const buf=fs.readFileSync(process.argv[2]);
const sha=crypto.createHash('sha1').update(`blob ${buf.length}\0`).update(buf).digest('hex');
if(sha!=='f652189e937875eae41e347e98209c968e616de3')throw Error('wrong blob '+sha);
const raw=buf.toString('utf8');
function parse(s){let rows=[],row=[],field='',q=false;for(let i=0;i<s.length;i++){const c=s[i];if(c==='"'){if(q&&s[i+1]==='"'){field+='"';i++}else q=!q}else if(c===','&&!q){row.push(field);field=''}else if(c==='\n'&&!q){row.push(field.replace(/\r$/,''));rows.push(row);row=[];field=''}else field+=c}if(row.length||field){row.push(field);rows.push(row)}if(q)throw Error('unterminated');return rows}
const all=parse(raw),head=all.shift(),labels=['C','E','N'],field=(x,p)=>head.filter((h,i)=>h.startsWith(p)&&x[i]==='1').map(h=>h.slice(p.length)).join('|')||'UNKNOWN';
const rows=all.filter(x=>x.length===head.length&&labels.includes(x[5])).map(x=>({p:x[0],v:x[2].trim().toLowerCase(),f:x[3],neg:x[4],y:labels.indexOf(x[5]),c:field(x,'verb - main semantic class_'),t:field(x,'T - type of sentence_'),vt:field(x,'verb - tense_'),ht:field(x,'complement - tense_')}));
const parent=new Map();function find(s){if(!parent.has(s))parent.set(s,s);if(parent.get(s)!==s)parent.set(s,find(parent.get(s)));return parent.get(s)}function union(a,b){let x=find(a),y=find(b);if(x!==y)parent.set(y,x)}
for(const x of rows)union('V:'+x.v,'P:'+x.p);let groups=new Map();for(const x of rows){x.group=find('V:'+x.v);if(!groups.has(x.group))groups.set(x.group,[]);groups.get(x.group).push(x)}

const alphas=[0,.5,1];
function add(m,k,y){if(!m.has(k))m.set(k,[0,0,0]);m.get(k)[y]++}function prob(cnt,base,a=10){cnt=cnt||[0,0,0];return cnt.map((v,i)=>(v+a*base[i])/(cnt.reduce((s,x)=>s+x,0)+a))}
function argmax(a){return a.reduce((b,x,i)=>x>a[b]?i:b,0)}
function fit(train,features){let pri=[0,0,0],maps=features.map(()=>new Map()),joint=new Map();for(const x of train){pri[x.y]++;features.forEach((f,i)=>add(maps[i],x[f],x.y));add(joint,JSON.stringify(features.map(f=>x[f])),x.y)}let base=prob(pri,[1/3,1/3,1/3],1);return {base,predict(x){let fp=prob(maps[0].get(x[features[0]]),base),ctx=prob(joint.get(JSON.stringify(features.map(f=>x[f]))),fp);let nb=base.slice();features.forEach((f,i)=>{let p=prob(maps[i].get(x[f]),base);nb=nb.map((v,j)=>v*p[j]/base[j])});let d=nb.reduce((s,v)=>s+v,0);return {ctx,nb:nb.map(v=>v/d)}}}}
function conf(){return new Array(9).fill(0)}function metrics(c){let n=c.reduce((a,b)=>a+b,0),m=0;for(let i=0;i<3;i++){let d=c[i*3]+c[i*3+1]+c[i*3+2]+c[i]+c[i+3]+c[i+6];m+=d?2*c[i*4]/d:0}return [(c[0]+c[4]+c[8])/n,m/3,c[0]/(c[0]+c[1]+c[2]),c[0]/(c[0]+c[3]+c[6])]}

const gs=[...groups.values()].sort((a,b)=>b.length-a.length||(a[0].group<b[0].group?-1:1));
if(rows.length!==2432 || gs.length!==250 || gs[0].length!==1058)throw Error('unexpected source structure');
const giant=gs[0],rest=gs.slice(1);
const featureSets=[['f','neg','c','t','vt','ht'],['neg','c','t','vt','ht'],['neg','t','vt','ht']];
const names=['context','nb0','nested','without_factivity','without_factivity_and_semclass'];
function rng(seed){let s=seed>>>0;return ()=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s/4294967296}}
// Groups are never split; random tie-breaking among same-size groups and among
// equally loaded folds. Weighted bootstrap copies of a group stay together.
function foldGroups(items,k,seed){const r=rng(seed),out=Array.from({length:k},()=>[]),loads=new Array(k).fill(0);let order=items.map(g=>({g,u:r()})).sort((a,b)=>b.g.length-a.g.length||a.u-b.u);for(const {g} of order){const min=Math.min(...loads),tie=loads.map((v,i)=>v===min?i:-1).filter(i=>i>=0),f=tie[Math.floor(r()*tie.length)];out[f].push(g);loads[f]+=g.length}if(out.some(g=>!g.length))throw Error('empty group fold');return out}
function flatten(folds){return folds.flat(2)}
function tune(folds,features){const cs=alphas.map(conf);for(let f=0;f<folds.length;f++){const train=flatten(folds.filter((_,i)=>i!==f)),valid=folds[f].flat();const model=fit(train,features);for(const x of valid){const {nb}=model.predict(x);alphas.forEach((a,i)=>cs[i][x.y*3+argmax(nb.map((v,j)=>v/model.base[j]**a))]++)}}return alphas[argmax(cs.map(c=>metrics(c)[1]))]}
function predict(trainFolds,test){const train=flatten(trainFolds);const trIDs=new Set(train.map(x=>x.group));if(test.some(x=>trIDs.has(x.group)))throw Error('leakage across component');const selected=featureSets.map(feat=>tune(trainFolds,feat));const models=featureSets.map(feat=>fit(train,feat));let out=names.map(conf);for(const x of test){const {ctx,nb}=models[0].predict(x);let ps=[argmax(ctx),argmax(nb)];models.forEach((model,i)=>{let {nb}=model.predict(x);ps.push(argmax(nb.map((v,j)=>v/model.base[j]**selected[i])))});ps.forEach((p,i)=>out[i][x.y*3+p]++)}return {out,selected}}
function pooled(xs){const c=names.map(conf);for(const f of xs)for(let i=0;i<names.length;i++)for(let j=0;j<9;j++)c[i][j]+=f[i][j];return c}
function result(cs){const ms=cs.map(metrics);return {metrics:Object.fromEntries(names.map((n,i)=>[n,{accuracy:ms[i][0],macroF1:ms[i][1]}])),deltaF1:{nested_minus_nb0:ms[2][1]-ms[1][1],no_factivity_minus_full:ms[3][1]-ms[2][1],no_factivity_semclass_minus_full:ms[4][1]-ms[2][1]}}}
function cross(seed){const folds=foldGroups(rest,5,seed);const rs=folds.map((g,f)=>predict(folds.filter((_,i)=>i!==f),g.flat()));return {seed,foldSizes:folds.map(g=>g.flat().length),...result(pooled(rs.map(x=>x.out)))}}
function trainBoot(seed){const random=rng(seed),counts=new Map();for(let i=0;i<rest.length;i++){const j=Math.floor(random()*rest.length);counts.set(j,(counts.get(j)||0)+1)}const items=[...counts].map(([j,n])=>Array.from({length:n},()=>rest[j]).flat());const folds=foldGroups(items,5,seed+0x9e3779b9);const rs=predict(folds,giant);return {seed,uniqueTrainingGroups:counts.size,trainingRows:items.reduce((s,g)=>s+g.length,0),selected:rs.selected,...result(rs.out)}}
function stat(xs){const a=[...xs].sort((a,b)=>a-b);return {mean:a.reduce((s,x)=>s+x,0)/a.length,min:a[0],q025:a[Math.floor(.025*(a.length-1))],median:a[Math.floor(.5*(a.length-1))],q975:a[Math.floor(.975*(a.length-1))],max:a.at(-1),positive:a.filter(x=>x>0).length}}
function summary(rs){return {macroF1:Object.fromEntries(names.map(n=>[n,stat(rs.map(r=>r.metrics[n].macroF1))])),accuracy:Object.fromEntries(names.map(n=>[n,stat(rs.map(r=>r.metrics[n].accuracy))])),deltaF1:Object.fromEntries(Object.keys(rs[0].deltaF1).map(n=>[n,stat(rs.map(r=>r.deltaF1[n]))]))}}
const crossRuns=Array.from({length:30},(_,i)=>cross(102+i));
const bootRuns=Array.from({length:100},(_,i)=>trainBoot(10000+i));
const fixed=predict(foldGroups(rest,5,102),giant);
console.log(JSON.stringify({source:{rows:rows.length,groups:gs.length,largest:giant.length,remainingRows:rest.flat().length,remainingGroups:rest.length},models:names,excludedGiantRepeatedCV:{runs:crossRuns.length,summary:summary(crossRuns),details:crossRuns},fixedGiantHoldoutTrainingBootstrap:{runs:bootRuns.length,summary:summary(bootRuns),details:bootRuns},fixedGiantHoldoutSingleFit:{selected:fixed.selected,...result(fixed.out)}},null,2));
