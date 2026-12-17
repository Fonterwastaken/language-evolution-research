"use strict";
const http=require("node:http"),crypto=require("node:crypto"),fs=require("node:fs"),path=require("node:path");
const {randomPacket}=require("../rc195/stimulus_protocol.js");
const {createSessionApi}=require("./controller.js");
const html=fs.readFileSync(path.join(__dirname,"index.html"),"utf8");
const js=fs.readFileSync(path.join(__dirname,"client.js"),"utf8");
function makeServer(){
 const api=createSessionApi({makePacket:randomPacket,randomInt:crypto.randomInt,makeId:()=>crypto.randomBytes(24).toString("hex")});
 const server=http.createServer(async(req,res)=>{
  res.setHeader("Cache-Control","no-store");res.setHeader("X-Content-Type-Options","nosniff");
  res.setHeader("Content-Security-Policy","default-src 'none'; script-src 'self'; style-src 'unsafe-inline'; connect-src 'self'; base-uri 'none'; frame-ancestors 'none'; form-action 'none'");
  res.setHeader("Referrer-Policy","no-referrer");
  const send=(code,v,type="application/json; charset=utf-8")=>{res.writeHead(code,{"Content-Type":type});res.end(type.startsWith("application/json")?JSON.stringify(v):v)};
  const id=(req.headers.cookie||"").match(/(?:^|; )qa_session=([a-f0-9]{48})(?:;|$)/)?.[1];
  try{
   const addr=server.address(),host="127.0.0.1:"+addr.port;
   if(req.headers.host!==host)return send(403,{error:"local QA only"});
   if(req.method==="GET"&&req.url==="/")return send(200,html,"text/html; charset=utf-8");
   if(req.method==="GET"&&req.url==="/client.js")return send(200,js,"application/javascript; charset=utf-8");
   if(req.method==="GET"&&req.url==="/state")return send(200,api.state(id));
   if(req.method==="POST"&&(req.url==="/start"||req.url==="/step")){
    if(req.headers.origin!=="http://"+host||req.headers["content-type"]!=="application/json")return send(403,{error:"invalid request"});
    let body="";for await(const chunk of req){body+=chunk;if(body.length>1024)return send(413,{error:"request too large"})}
    const data=JSON.parse(body);
    if(req.url==="/start"){
     if(!data||Array.isArray(data)||typeof data!=="object"||Object.keys(data).length)return send(400,{error:"invalid request"});
     if(id)api.remove(id);
     const sid=api.create(crypto.randomInt(2),crypto.randomInt(2)?3:6,2);
     res.setHeader("Set-Cookie","qa_session="+sid+"; HttpOnly; SameSite=Strict; Path=/");
     return send(200,api.state(sid));
    }
    return send(200,api.submit(id,data));
   }
   return send(404,{error:"not found"});
  }catch{return send(400,{error:"invalid or expired session"})}
 });
 return server;
}
module.exports={makeServer};
if(require.main===module)makeServer().listen(8787,"127.0.0.1",()=>console.log("Synthetic QA only: http://127.0.0.1:8787"));
