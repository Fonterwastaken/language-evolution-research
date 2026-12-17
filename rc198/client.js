"use strict";
const $=id=>document.getElementById(id);let busy=false;
async function request(path,data){
 const r=await fetch(path,{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify(data),credentials:"same-origin",cache:"no-store"});
 if(!r.ok)throw Error("The session could not be advanced. Start a new demo.");
 return r.json();
}
function button(label,fn){const b=document.createElement("button");b.textContent=label;b.addEventListener("click",fn);$("actions").appendChild(b)}
function circles(blue){for(const x of blue){let d=document.createElement("span");d.className="dot"+(x?" blue":"");d.setAttribute("role","img");d.setAttribute("aria-label",x?"Blue circle":"White circle");$("stimulus").appendChild(d)}}
function signals(bits){bits.forEach((v,i)=>{const a=document.createElement("span");a.className="signal";a.textContent="Signal "+(i+1)+": "+(v?"●":"○");$("stimulus").appendChild(a)})}
function render(s){
 $("stimulus").replaceChildren();$("actions").replaceChildren();$("label").textContent="";$("error").textContent="";
 $("progress").textContent=s.phase==="done"?"Completed":s.phase+" · "+s.index+"/"+s.total;
 const next=answer=>run("/step",{phase:s.phase,index:s.index,...(s.phase==="test"?{answer}:{})});
 if(s.phase==="familiarize"){$("heading").textContent="Observe the signals";$("instruction").textContent="See which signals accompany a visible scene. The signals can be imperfect.";circles(Array.from({length:5},(_,i)=>i<s.count));signals(s.signals);button("Continue",()=>next())}
 else if(s.phase==="train"){$("heading").textContent=s.sentence;$("instruction").textContent="The scene is hidden. Observe the signals and whether the sentence is true or false.";signals(s.signals);$("label").textContent=s.label?"True":"False";button("Continue",()=>next())}
 else if(s.phase==="test"){$("heading").textContent=s.sentence;$("instruction").textContent="Decide whether the sentence is true of this visible scene. No feedback is given.";circles(s.blue);button("True",()=>next(true));button("False",()=>next(false))}
 else{$("heading").textContent="Demo complete";$("instruction").textContent="No score or hidden target is revealed. This was an instrument demonstration, not a human research session.";button("Restart",()=>run("/start",{}))}
}
async function run(path,data){if(busy)return;busy=true;for(const b of $("actions").querySelectorAll("button"))b.disabled=true;try{render(await request(path,data))}catch(e){$("error").textContent=e.message;$("actions").replaceChildren();button("Restart",()=>run("/start",{}))}finally{busy=false;for(const b of $("actions").querySelectorAll("button"))b.disabled=false}}
$("start").addEventListener("click",()=>run("/start",{}));
