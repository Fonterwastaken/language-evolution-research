"use strict";
function exactFrontierAudit(){
const masks=[2,4,6,8,10,12,14],invs=[[],...masks.map(x=>[x]),...masks.flatMap((x,i)=>masks.slice(i+1).map(y=>[x,y]))];
function partitions(c,inv){let out=[[c]];for(let i=0;i<inv.length;i++){let a=c&inv[i],b=c&~inv[i];if(!a||!b)continue;let rest=inv.filter((_,j)=>j!==i);for(let l of partitions(a,rest))for(let r of partitions(b,rest))out.push([...l,...r].sort((a,b)=>a-b));}return [...new Map(out.map(a=>[a.join(","),a])).values()];}
let ps=invs.map(i=>partitions(15,i));
function hull(points){let m=new Map;for(let [x,y] of points){if(!m.has(x)||m.get(x)>y)m.set(x,y)}let a=[...m.entries()].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0),best=null,h=[];for(let p of a){if(best!==null&&p[1]>=best)continue;best=p[1];while(h.length>=2){let [x0,y0]=h[h.length-2],[x1,y1]=h[h.length-1],[x2,y2]=p;if((x1-x0)*(y2-y1)-(y1-y0)*(x2-x1)>0n)break;h.pop();}h.push(p);}return h;}
const le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>a[0]*b[1]===b[0]*a[1],min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,abs=x=>x<0n?-x:x;
function value(h,b,side){let [n,d]=b;if(h[0][0]*d>n||(side==="left"&&h[0][0]*d===n))return null;for(let j=1;j<h.length;j++){let [x,y]=h[j],[u,v]=h[j-1];if(n<=x*d)return [v*(x*d-n)+y*(n-u*d),(x-u)*d];}return [h[h.length-1][1],1n];}
let configs=0,policies=0,pointChecks=0,intervalChecks=0,jumpChecks=0,thresholdEqualities=0,upperKinkEqualities=0;
for(let P of [5n,8n,13n])for(let Q=1n;5n*Q<=P;Q++)for(let D of [1n,3n,6n])for(let d=1n;d<=D;d++)for(let w1 of [1n,2n,3n])for(let w2 of [1n,2n,3n])for(let w3 of [1n,2n,3n]){
if(w3*d>min(w1,w2)*D)continue;
let p=[P-4n*Q,Q,Q,2n*Q],hs=[0n,-Q,-Q,2n*Q],t=[D,3n*D,4n*D+d],w=[w1,w2,w3];
function score(part,j){let R=0n,V=0n;for(let c of part){let a=0n,b=0n,z=0n;for(let i=0;i<4;i++)if(c&(1<<i)){a+=p[i]*max(2n*D*BigInt(i)-t[j],0n);b+=p[i]*max(t[j]-2n*D*BigInt(i),0n);z+=hs[i];}R+=min(a,b);V+=abs(z);}return [R*w[j],V*w[j]];}
let hulls=ps.map(parts=>{let points=[],z=t.map((_,j)=>parts.map(x=>score(x,j)));for(let a of z[0])for(let b of z[1])for(let c of z[2]){points.push([a[0]+b[0]+c[0],a[1]+b[1]+c[1]]);policies++;}return hull(points);});
let g=min(2n*D+d,4n*D-3n*d),b0=Q*w3*d,b1=b0+Q*w2*D,b2=b1+Q*w3*g,v0=2n*Q*(w1+w2+2n*w3),vstar=2n*Q*(w2+w3);
function expected(b,side){let [n,k]=b;if(n<b0*k||(side==="left"&&n===b0*k))return [v0*d*k-2n*n,d*k];if(n<=b1*k)return [vstar*D*k-2n*(n-b0*k),D*k];if(n<=b2*k)return [2n*Q*w3*g*k-2n*(n-b1*k),g*k];return [0n,1n];}
function check(b,side){let e=expected(b,side),actual=null;for(let h of hulls){let v=value(h,b,side);if(v===null)continue;if(!le(e,v))throw Error("lower bound mismatch "+[P,Q,D,d,w1,w2,w3,...b,side]);if(actual===null||le(v,actual))actual=v;}if(!actual||!eq(e,actual))throw Error("attainment mismatch "+[P,Q,D,d,w1,w2,w3,...b,side]);}
let knots=[...new Set([0n,b0,b1,b2,b2+1n,...hulls.flatMap(h=>h.map(p=>p[0]))])].sort((a,b)=>a<b?-1:a>b?1:0);
for(let i=0;i<knots.length;i++){let x=knots[i];check([x,1n],"right");pointChecks++;if(x>0n){check([x,1n],"left");pointChecks++;}if(i){check([x+knots[i-1],2n],"right");intervalChecks++;}}
let e0=expected([b0,1n],"left"),e1=expected([b0,1n],"right");if(e0[0]*e1[1]-e1[0]*e0[1]!==2n*Q*w1*e0[1]*e1[1])throw Error("jump");jumpChecks++;if(w3*d===min(w1,w2)*D)thresholdEqualities++;if(g===D)upperKinkEqualities++;configs++;
}
return {configs,policies,pointChecks,intervalChecks,jumpChecks,thresholdEqualities,upperKinkEqualities,arithmetic:"BigInt rational cross-products",status:"pass"};
}
console.log(JSON.stringify(exactFrontierAudit(),null,2));
