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
let sizes=[0,0,0,0,0];for(const g of [...groups.values()].sort((a,b)=>b.length-a.length||(a[0].group<b[0].group?-1:1))){let f=sizes.indexOf(Math.min(...sizes));for(const x of g)x.fold=f;sizes[f]+=g.length}
const features=['f','neg','c','t','vt','ht'],alphas=[0,.5,1],names=['rule','context','nb_0','nb_0.5','nb_1','nb_nested'];
function add(m,k,y){if(!m.has(k))m.set(k,[0,0,0]);m.get(k)[y]++}function prob(cnt,base,a=10){cnt=cnt||[0,0,0];return cnt.map((v,i)=>(v+a*base[i])/(cnt.reduce((s,x)=>s+x,0)+a))}
function argmax(a){return a.reduce((b,x,i)=>x>a[b]?i:b,0)}
function fit(train){let pri=[0,0,0],maps=features.map(()=>new Map()),joint=new Map();for(const x of train){pri[x.y]++;features.forEach((f,i)=>add(maps[i],x[f],x.y));add(joint,JSON.stringify(features.map(f=>x[f])),x.y)}let base=prob(pri,[1/3,1/3,1/3],1);return {base,predict(x){let fp=prob(maps[0].get(x.f),base),ctx=prob(joint.get(JSON.stringify(features.map(f=>x[f]))),fp);let nb=base.slice();features.forEach((f,i)=>{let p=prob(maps[i].get(x[f]),base);nb=nb.map((v,j)=>v*p[j]/base[j])});let d=nb.reduce((s,v)=>s+v,0);return {ctx,nb:nb.map(v=>v/d)}}}}
function conf(){return Array.from({length:3},()=>[0,0,0])}function macro(c){return c.reduce((s,r,i)=>{let den=r.reduce((a,b)=>a+b,0)+c.reduce((a,v)=>a+v[i],0);return s+(den?2*r[i]/den:0)},0)/3}
let out=Object.fromEntries(names.map(n=>[n,conf()])),choices=[];
for(let f=0;f<5;f++){let train=rows.filter(x=>x.fold!==f),test=rows.filter(x=>x.fold===f);let cs=alphas.map(conf);for(let g=0;g<5;g++){if(g===f)continue;let model=fit(train.filter(x=>x.fold!==g));for(const x of train.filter(x=>x.fold===g)){let {nb}=model.predict(x);alphas.forEach((a,i)=>cs[i][x.y][argmax(nb.map((v,j)=>v/model.base[j]**a))]++)}}let best=argmax(cs.map(macro));choices.push({fold:f,alpha:alphas[best],inner_macro:cs.map(macro)});let model=fit(train);for(const x of test){let {ctx,nb}=model.predict(x);out.rule[x.y][x.f==='True'?1:2]++;out.context[x.y][argmax(ctx)]++;alphas.forEach(a=>out['nb_'+a][x.y][argmax(nb.map((v,j)=>v/model.base[j]**a))]++);out.nb_nested[x.y][argmax(nb.map((v,j)=>v/model.base[j]**alphas[best]))]++}}
console.log(JSON.stringify({sourceRows:all.length,columns:head.length,n:rows.length,groups:groups.size,sizes,choices,results:Object.fromEntries(Object.entries(out).map(([k,c])=>[k,{conf:c,accuracy:c.reduce((s,r,i)=>s+r[i],0)/rows.length,macroF1:macro(c),contradictionRecall:c[0][0]/c[0].reduce((a,b)=>a+b,0)}]))},null,2));
