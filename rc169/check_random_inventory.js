"use strict";
function verifyHull(){
const masks=[2,4,6,8,10,12,14], invs=[[],...masks.map(x=>[x]),...masks.flatMap((x,i)=>masks.slice(i+1).map(y=>[x,y]))];
function partitions(c,inv){const out=[[c]];for(let i=0;i<inv.length;i++){const a=c&inv[i],b=c&~inv[i];if(!a||!b)continue;const rest=inv.filter((_,j)=>i!==j);for(const l of partitions(a,rest))for(const r of partitions(b,rest))out.push([...l,...r].sort((a,b)=>a-b));}return [...new Map(out.map(a=>[a.join(","),a])).values()];}
const ps=invs.map(i=>partitions(15,i));
function hull(points){const m=new Map();for(const [x,y] of points){if(!m.has(x)||m.get(x)>y)m.set(x,y)}let a=[...m.entries()].sort((a,b)=>a[0]-b[0]);let best=Infinity;a=a.filter(([x,y])=>{if(y>=best)return false;best=y;return true});let h=[];for(const p of a){while(h.length>=2){const [x0,y0]=h[h.length-2],[x1,y1]=h[h.length-1];const [x2,y2]=p;if((x1-x0)*(y2-y1)-(y1-y0)*(x2-x1)>0)break;h.pop();}h.push(p);}return h;}
let configs=0,policies=0,nontrivialJumps=0;
for(let P of [5,7,10,13])for(let Q=1;5*Q<=P;Q++)for(let D of [1,3,7])for(let d=1;d<=D;d++)for(let w1=1;w1<=3;w1++)for(let w2=1;w2<=3;w2++)for(let w3=1;w3<=3;w3++){
if(w3*d>Math.min(w1,w2)*D)continue;
const p=[P-4*Q,Q,Q,2*Q],h=[0,-Q,-Q,2*Q],t=[D,3*D,4*D+d],w=[w1,w2,w3];
function score(part,j){let R=0,V=0;for(let c of part){let a=0,b=0,z=0;for(let i=0;i<4;i++)if(c&(1<<i)){a+=p[i]*Math.max(2*D*i-t[j],0);b+=p[i]*Math.max(t[j]-2*D*i,0);z+=h[i];}R+=Math.min(a,b);V+=Math.abs(z);}return [R*w[j],V*w[j]];}
let all=[];
for(const parts of ps){const z=t.map((_,j)=>parts.map(x=>score(x,j)));for(const a of z[0])for(const b of z[1])for(const c of z[2]){all.push([a[0]+b[0]+c[0],a[1]+b[1]+c[1]]);policies++;}}
const b0=Q*w3*d,b1=b0+Q*w2*D,b2=b1+Q*w3*Math.min(2*D+d,4*D-3*d);
const expected=hull([[0,2*Q*(w1+w2+2*w3)],[b0,2*Q*(w2+w3)],[b1,2*Q*w3],[b2,0]]);
const observed=hull(all);
if(JSON.stringify(expected)!==JSON.stringify(observed))throw Error(JSON.stringify({P,Q,D,d,w,expected,observed}));
configs++;if(w1>0)nontrivialJumps++;
}
return {configs,policies,nontrivialJumps,arithmetic:"exact safe integer comparisons",status:"pass"};
}
console.log(JSON.stringify(verifyHull(),null,2));
