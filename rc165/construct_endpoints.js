"use strict";
function exactEndpoints(){
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t;}return a||1n};
  class Q{
    constructor(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);this.a=a/g;this.b=b/g}
    add(x){return new Q(this.a*x.b+x.a*this.b,this.b*x.b)}
    sub(x){return new Q(this.a*x.b-x.a*this.b,this.b*x.b)}
    mul(x){return new Q(this.a*x.a,this.b*x.b)}
    div(x){return new Q(this.a*x.b,this.b*x.a)}
    cmp(x){let d=this.a*x.b-x.a*this.b;return d<0n?-1:d>0n?1:0}
    eq(x){return this.cmp(x)===0}
    str(){return `${this.a}/${this.b}`}
  }
  const q=n=>new Q(n), Z=q(0), O=q(1), sum=xs=>xs.reduce((a,b)=>a.add(b),Z), min=(a,b)=>a.cmp(b)<=0?a:b,max=(a,b)=>a.cmp(b)>=0?a:b;
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const frac=x=>x.cmp(Z)>0&&x.cmp(O)<0;
  let leaves=0;
  // Constructive exact convex decomposition of a hypersimplex with one subset cap.
  function decompose(x,b,group,cap){
    const n=x.length;
    assert(sum(x).eq(q(b)),"wrong budget");assert(x.every(t=>t.cmp(Z)>=0&&t.cmp(O)<=0),"outside unit box");
    const gs=sum(x.filter((_,i)=>group[i]));
    assert(gs.cmp(q(cap))<=0,"cap violated");
    const F=x.map((v,i)=>frac(v)?i:-1).filter(i=>i>=0);
    if(!F.length){leaves++;return [{bits:x.map(v=>v.eq(O)?1:0),weight:O}]}
    assert(F.length>=2,"integral total excludes singleton fraction");
    let i=-1,j=-1;
    outer:for(let u=0;u<F.length;u++)for(let v=u+1;v<F.length;v++)if(group[F[u]]===group[F[v]]){i=F[u];j=F[v];break outer}
    if(i<0){i=F[0];j=F[1];assert(F.length===2,"two-group count");assert(gs.cmp(q(cap))<0,"tight integral cap excludes one fractional group coordinate")}
    let a=min(O.sub(x[i]),x[j]),d=min(x[i],O.sub(x[j]));
    if(group[i]&&!group[j])a=min(a,q(cap).sub(gs));
    if(!group[i]&&group[j])d=min(d,q(cap).sub(gs));
    assert(a.cmp(Z)>0&&d.cmp(Z)>0,"nonpositive step");
    let xp=x.slice(),xm=x.slice();xp[i]=xp[i].add(a);xp[j]=xp[j].sub(a);xm[i]=xm[i].sub(d);xm[j]=xm[j].add(d);
    assert(xp.filter(frac).length<F.length&&xm.filter(frac).length<F.length,"decomposition must terminate");
    let wp=d.div(a.add(d)),wm=a.div(a.add(d));
    return [...decompose(xp,b,group,cap).map(z=>({...z,weight:z.weight.mul(wp)})),...decompose(xm,b,group,cap).map(z=>({...z,weight:z.weight.mul(wm)}))];
  }
  function bounds(p,S,b){
    const inside=S.map(i=>p[i]), outside=p.filter((_,i)=>!S.includes(i)).sort((a,b)=>a.cmp(b));
    let s=S.length,r=outside.length,k=b-s;
    let L=max(Z,sum(inside).sub(q(s-1))),U=inside.reduce(min,O);
    for(let j=k+1;j<=r;j++)U=min(U,q(j).sub(sum(outside.slice(r-j))).div(q(j-k)));
    for(let j=r-k+1;j<=r;j++)U=min(U,sum(outside.slice(0,j)).div(q(k-r+j)));
    return [L,U];
  }
  function construct(p,S,b,t){
    const n=p.length,s=S.length,k=b-s,group=p.map((_,i)=>S.includes(i)),outside=p.map((_,i)=>i).filter(i=>!group[i]);
    if(t.eq(Z))return decompose(p,b,group,s-1);
    if(t.eq(O)){assert(S.every(i=>p[i].eq(O)),"q=1");return decompose(p,b,group,s)}
    const lo=outside.map(i=>max(Z,p[i].add(t).sub(O))),hi=outside.map(i=>min(t,p[i]));
    let z=lo.slice(),res=q(k).mul(t).sub(sum(z));assert(res.cmp(Z)>=0,"lower box");
    for(let j=0;j<z.length;j++){let d=min(res,hi[j].sub(z[j]));assert(d.cmp(Z)>=0,"box");z[j]=z[j].add(d);res=res.sub(d)}
    assert(res.eq(Z),"upper box");
    const yes=p.map((_,i)=>group[i]?O:z[outside.indexOf(i)].div(t));
    const no=p.map((v,i)=>group[i]?v.sub(t).div(O.sub(t)):v.sub(z[outside.indexOf(i)]).div(O.sub(t)));
    return [...decompose(yes,b,group,s).map(x=>({...x,weight:x.weight.mul(t)})),...decompose(no,b,group,s-1).map(x=>({...x,weight:x.weight.mul(O.sub(t))}))];
  }
  function verify(law,p,S,b,t){
    assert(sum(law.map(x=>x.weight)).eq(O),"probability sum");
    assert(law.every(x=>x.weight.cmp(Z)>=0&&x.bits.reduce((a,b)=>a+b,0)===b),"invalid support");
    for(let i=0;i<p.length;i++)assert(sum(law.filter(x=>x.bits[i]).map(x=>x.weight)).eq(p[i]),"marginal");
    assert(sum(law.filter(x=>S.every(i=>x.bits[i])).map(x=>x.weight)).eq(t),"containment");
  }
  let rng=26349;function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%n}
  let fixtures=0,constructions=0,maxSupport=0;
  for(let n=2;n<=8;n++)for(let b=1;b<n;b++)for(let z=0;z<12;z++){
    const masks=[];for(let mask=0;mask<2**n;mask++){const bits=Array.from({length:n},(_,i)=>(mask>>i)&1);if(bits.reduce((a,b)=>a+b,0)===b)masks.push(bits)}
    let sample=Array.from({length:1+rand(8)},()=>({bits:masks[rand(masks.length)],w:1+rand(19)}));
    const W=sample.reduce((a,b)=>a+b.w,0),p=Array.from({length:n},(_,i)=>new Q(sample.reduce((a,o)=>a+o.w*o.bits[i],0),W));
    const s=1+rand(b),S=[];while(S.length<s){let i=rand(n);if(!S.includes(i))S.push(i);}
    let [L,U]=bounds(p,S,b);assert(L.cmp(U)<=0,"empty interval");
    for(const t of [L,U,L.add(U).div(q(2))]){let law=construct(p,S,b,t);verify(law,p,S,b,t);maxSupport=Math.max(maxSupport,law.length);constructions++}
    fixtures++;
  }
  return {method:"exact BigInt rational constructive hypersimplex decomposition; no floating point or LP",fixtures,constructions,maxUnmergedSupport:maxSupport,vertexLeaves:leaves,seed:26349,allPassed:true};
}
console.log(JSON.stringify(exactEndpoints(),null,2));
