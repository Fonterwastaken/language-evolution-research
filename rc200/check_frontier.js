"use strict";
function auditFrontier(){
const masks=[2,4,6,8,10,12,14],invs=[[],...masks.map(x=>[x]),...masks.flatMap((x,i)=>masks.slice(i+1).map(y=>[x,y]))];
function partitions(c,inv){const out=[[c]];for(let i=0;i<inv.length;i++){const a=c&inv[i],b=c&~inv[i];if(!a||!b)continue;const rest=inv.filter((_,j)=>i!==j);for(const l of partitions(a,rest))for(const r of partitions(b,rest))out.push([...l,...r].sort((a,b)=>a-b));}return [...new Map(out.map(a=>[a.join(","),a])).values()];}
function hull(points){const m=new Map();for(const [x,y] of points){if(!m.has(x)||m.get(x)>y)m.set(x,y)}let best=Infinity,a=[...m.entries()].sort((a,b)=>a[0]-b[0]).filter(([x,y])=>{if(y>=best)return false;best=y;return true});let h=[];for(const p of a){while(h.length>=2){const [x0,y0]=h[h.length-2],[x1,y1]=h[h.length-1],[x2,y2]=p;if((x1-x0)*(y2-y1)-(y1-y0)*(x2-x1)>0)break;h.pop();}h.push(p)}return h}
let groups={},policies=0,all=[];
for(const inv of invs){let ps=partitions(15,inv),p=[1,1,1,2],h=[0,-1,-1,2],prices=[1,3,5];function score(part,t){let R=0,V=0;for(let c of part){let a=0,b=0,z=0;for(let i=0;i<4;i++)if(c>>i&1){a+=p[i]*Math.max(2*i-t,0);b+=p[i]*Math.max(t-2*i,0);z+=h[i]}R+=Math.min(a,b);V+=Math.abs(z)}return[R,V]}
let z=prices.map(t=>ps.map(part=>score(part,t))),points=[];for(let a of z[0])for(let b of z[1])for(let c of z[2]){points.push([a[0]+b[0]+c[0],a[1]+b[1]+c[1]]);policies++}let H=hull(points),key=JSON.stringify(H);(groups[key]??=[]).push(inv.join(",")||"empty");all.push(...H);
for(let [x,y] of H){if(x===0&&y<8||x>=1&&y<Math.max(0,6-2*x))throw Error("vertex lower bound");}
if(H[0][0]===0&&H.some(([x,y])=>y<8-2*x))throw Error("zero-feasible inventory lower bound");
}
if(!groups["[[0,8],[3,2],[7,0]]"]||!groups["[[1,4],[3,0]]"])throw Error("missing witnesses");
return {units:"R = first coordinate / 90; V = second coordinate / 15",inventories:invs.length,policies,groups,relaxedHull:hull(all)};
}
console.log(JSON.stringify(auditFrontier(),null,2));
