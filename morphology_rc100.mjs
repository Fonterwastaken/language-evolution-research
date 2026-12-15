// RC96 connector analysis, local wrapper requiring original pinned bytes.
import fs from 'node:fs'; import crypto from 'node:crypto';
const sources={deu:'6150b616a031acd3ac504d11be80a1a88d4c46c6',pol:'e1d07d3f57fff636467b3a8e1d9e7884a4b156d5'};
function analyze(raw,lang){
const cells=['GEN;SG','DAT;SG','NOM;PL','GEN;PL','DAT;PL'], masks=[[0,1],[2,3],[0,2],[1,3],[0,3],[1,2]];
let groups=new Map(),prefix=new Map(),lineN=0;
function insert(map,w,f,j,g){let key=w+'\t'+g;if(!map.has(key))map.set(key,{w,g,f:cells.map(()=>new Set())});map.get(key).f[j].add(f)}
for(const line of raw.split('\n')){lineN++;const [w,f,t]=line.split('\t');if(!w||!f||!t)continue;const a=t.split(';');if(a[0]!=='N'||(lang==='deu'?!['MASC','FEM','NEUT'].includes(a[2]):a.length!==3))continue;const j=cells.indexOf(a[1]+';'+(lang==='deu'?a[3]:a[2]));if(j<0)continue;const g=lang==='deu'?a[2]:'UNK';insert(groups,w,f,j,g);if(lineN<=60000)insert(prefix,w,f,j,g)}
function edit(w,f){let i=0;while(i<w.length&&i<f.length&&w[i]===f[i])i++;return JSON.stringify([w.length-i,f.slice(i)])}
function apply(w,e){if(!e)return '';const [d,s]=JSON.parse(e);return d<=w.length?w.slice(0,w.length-d)+s:''}
function hash(s){let h=2166136261;for(let i=0;i<s.length;i++)h=Math.imul(h^s.charCodeAt(i),16777619)>>>0;return h}
function run(map,split){
const rows=[...map.values()].filter(r=>r.f.every(s=>s.size===1)).map(r=>({w:r.w,g:r.g,f:r.f.map(s=>[...s][0]),fold:hash(split==='suffix5'?r.w.toLowerCase().slice(-5):r.w.toLowerCase())%5}));
let blocks=new Map(),tot=new Array(lang==='deu'?18:12).fill(0),foldStats=Array.from({length:5},()=>new Array(lang==='deu'?4:2).fill(0)),strata={};let scores={},folds=[],nIdent=rows.filter(r=>r.f[2]===r.f[3]).length,nDistinct=rows.filter(r=>new Set(r.f.slice(0,4)).size===4).length;
function add(m,k,e){let b=m.get(k);if(!b)m.set(k,b={n:0,counts:new Map()});b.n++;b.counts.set(e,(b.counts.get(e)||0)+1)}
function top(m,k){let b=m.get(k);if(!b)return null;let best=null,v=-1;for(let [e,n] of b.counts)if(n>v||(n===v&&e<best)){best=e;v=n}return {e:best,n:b.n,c:v/b.n}}
function best(m,keys){for(const k of keys){let b=top(m,k);if(b&&b.n>=5)return b}return top(m,keys.at(-1))}
const suffixKeys=r=>[r.g+'|'+r.w.toLowerCase().slice(-4),r.g+'|'+r.w.toLowerCase().slice(-2),r.g,'*'].map((k,i)=>'L'+i+'|'+k);
const cueKeys=(r,i)=>[r.g+'|'+r.f[i].toLowerCase().slice(-4),r.g+'|'+r.f[i].toLowerCase().slice(-2),r.g+'|'+r.f[i].toLowerCase().slice(-1),r.g,'*'].map((k,j)=>'C'+i+'|'+j+'|'+k);
function record(name,k,pred,r){for(const stratum of ['all',r.f[2]===r.f[3]?'plural_same':'plural_diff',new Set(r.f.slice(0,4)).size===4?'four_distinct':'not_four_distinct']){let key=name+'|'+stratum;let a=scores[key]??=Array.from({length:6},()=>[0,0]);a[k][0]++;a[k][1]+=+(pred===r.f[4])}}
for(let f=0;f<5;f++){const m=new Map(),train=rows.filter(r=>r.fold!==f),test=rows.filter(r=>r.fold===f);folds.push(test.length);
for(const r of train){let le=edit(r.w,r.f[4]);for(const k of suffixKeys(r))add(m,k,le);for(let i=0;i<4;i++){let e=edit(r.f[i],r.f[4]);for(const k of cueKeys(r,i))add(m,k,e)}}
for(const r of test){let l=best(m,suffixKeys(r)),lp=apply(r.w,l?.e),cues=Array.from({length:4},(_,i)=>{let b=best(m,cueKeys(r,i));return {pred:apply(r.f[i],b?.e),c:b?.c??0}});
let a=[],b=[],c=[];for(let k=0;k<6;k++){let [i,j]=masks[k];let pick=[{pred:lp,c:l?.c??0},cues[i],cues[j]].reduce((b,x)=>x.c>b.c?x:b);a.push(+(lp===r.f[4]));b.push(+(pick.pred===r.f[4]));record('lemma_suffix',k,lp,r);record('cue_transform',k,pick.pred,r);if(lang==='deu'){let p=[i,j].find(i=>i>=2);let z=p===undefined?lp:/[ns]$/i.test(r.f[p])?r.f[p]:r.f[p]+'n';c.push(+(z===r.f[4]));record('rule',k,z,r)}}
[...a,...b,...c].forEach((v,i)=>tot[i]+=v);let v=[1,b[2]+b[3]-b[0]-b[1]];if(lang==='deu')v.push(c[2]+c[3]-c[0]-c[1],c[2]+c[3]-b[2]-b[3]);let key=r.w.toLowerCase().slice(-5),x=blocks.get(key)||new Array(v.length).fill(0);v.forEach((v,i)=>{x[i]+=v;foldStats[f][i]+=v});blocks.set(key,x);for(const key of [r.f[2]===r.f[3]?'plural_same':'plural_diff',new Set(r.f.slice(0,4)).size===4?'four_distinct':'not_four_distinct']){let z=strata[key]??=new Array(v.length).fill(0);v.forEach((v,i)=>z[i]+=v)}
}}
let results={};for(const [k,a] of Object.entries(scores)){let n=a[0][0];let A=(a[0][1]+a[1][1])/(2*n),B=(a[2][1]+a[3][1])/(2*n),C=(a[4][1]+a[5][1])/(2*n);results[k]={n,maskCounts:a,A,B,C,delta:B-A}}
const bs=[...blocks.values()];let seed=100;function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296}let dist=Array.from({length:lang==='deu'?3:1},()=>[]),B=4000;
if(bs.length)for(let t=0;t<B;t++){let sums=new Array(dist.length+1).fill(0);for(let i=0;i<bs.length;i++){let v=bs[Math.floor(rng()*bs.length)];for(let j=0;j<v.length;j++)sums[j]+=v[j]}dist.forEach((a,j)=>a.push(sums[j+1]/(2*sums[0])))}
function interval(a){a.sort((x,y)=>x-y);return [a[Math.floor(.025*(a.length-1))],a[Math.floor(.975*(a.length-1))]]}
return {uncertainty:{clusters:bs.length,largest:Math.max(0,...bs.map(x=>x[0])),tot,folds:foldStats,strata,intervals:dist.map(interval),B},groups:map.size,n:rows.length,distinct:new Set(rows.map(r=>r.w.toLowerCase())).size,nIdent,nDistinct,folds,results}
}
return {lang,rawLines:lineN-(raw.endsWith('\n')?1:0),full:run(groups,'suffix5')};
}
const lang=process.argv[3]; if(!sources[lang])throw Error('choose deu or pol');
const buf=fs.readFileSync(process.argv[2]);const sha=crypto.createHash('sha1').update(`blob ${buf.length}\0`).update(buf).digest('hex');if(sha!==sources[lang])throw Error('wrong blob '+sha);
console.log(JSON.stringify(analyze(buf.toString('utf8'),lang),null,2));
