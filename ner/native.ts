// Verify actual frozen ORT output with the pinned LCA TypeScript modules.
// Return candidates AND disagreements. The caller cannot infer a release decision.
import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { createHash } from "node:crypto";
import { createInterface } from "node:readline";
import { isDeepStrictEqual as same } from "node:util";
import { batchS1, labels } from "./viterbi.ts";

function check(test: boolean) { if (!test) throw new Error("native verification failed"); }
const digest = (p:string)=>createHash("sha256").update(readFileSync(p)).digest("hex");
const lca = resolve(process.env.LCA??"/workspace/ner-lab/lca");
const dir=join(lca,"packages/engine/src/ner");
const imp=(f:string)=>import(pathToFileURL(join(dir,f)).href);
check(digest(join(dir,"tokenizer.ts"))==="dabd094ee2182a19a99640547810f7ad661d97cf3c825547e25a51e12a2aee8a");
check(digest(join(dir,"inference.ts"))==="c7e74ccacf15250be9b2a7c274ad6a0b2837755a8bf9e151a84cf808377ad6cd");
const {BertWordPieceTokenizer}=await imp("tokenizer.ts");
const {decodeOffsetSpans,verifyModelFiles}=await imp("inference.ts");
const vocab=join(lca,"models/ner-cn-v3/vocab.txt");
check(digest(vocab)==="45bbac6b341c319adc98a532532882e91a9cefc0329aa57bac9ae761c27b291c");
const tok=new BertWordPieceTokenizer(vocab);

export function projectS1(input:any,logits:Float32Array,tau:number) {
  const len=input.inputIds.length;
  const row=batchS1({data:logits,dims:[1,len,7]},[input],tau)[0];
  const raw=input.inputIds.map((_:number,i:number)=>{
    const scores=logits.subarray(7*i,7*i+7);
    return labels[scores.indexOf(Math.max(...scores))];
  });
  const original=decodeOffsetSpans(input.tokens,raw,input.pieceOffsets);
  const candidates=decodeOffsetSpans(input.tokens,row.labels,input.pieceOffsets,
        {margins:row.margins,entropies:row.entropies});
  const disagreements=row.labels.flatMap((k,i)=>i>0&&i<len-1&&raw[i]!==k?[i]:[]);
  return {status:"REVIEW_REQUIRED",original,candidates,disagreements};
}

if(import.meta.main) {
  const [asset,reference]=process.argv.slice(2);
  check(digest(join(asset,"manifest.json"))===digest(reference));
  const m=JSON.parse(readFileSync(reference,"utf8"));
  verifyModelFiles(asset,m);
  const teacher=m.asset_id==="ner-cn-v3";
  const perf:number[]=[];
  let tokens=0, docs=0, orphans=0, divergent=0, disDocs=0, count=0;
  for await (const line of createInterface({input:process.stdin,crlfDelay:Infinity})){
    const {text,ids,z,entities,greedy}=JSON.parse(line);
    const values=Float32Array.from(z.flat());
    const begin=performance.now();
    const enc=tok.encode(text,512);
    const result=projectS1(enc,values,teacher?1:m.tau_cal);
    perf.push(performance.now()-begin);
    check(same(enc.inputIds,ids));
    const cp=(n:number)=>[...text.slice(0,n)].length;
    const norm=(xs:any[])=>xs.map(s=>[cp(s.start),cp(s.end),s.label,!!s.reviewRequired]);
    const cmp=(xs:any[])=>xs.map(s=>[s.start,s.end,s.label,!!s.reviewRequired]);
    check(same(norm(result.original),cmp(greedy)));
    const selected=teacher?result.original:result.candidates;
    check(same(norm(selected),cmp(entities)));
    docs++;
    tokens+=ids.length-2;
    count+=selected.length;
    orphans+=result.original.filter((s:any)=>s.reviewRequired).length;
    divergent+=result.disagreements.length;
    disDocs+=Number(result.disagreements.length>0);
  }
  perf.sort((a,b)=>a-b);
  console.log(JSON.stringify({docs,tokens,spans:count,orphans,divergent,disDocs,
    tokenizeAndBothDecodersP50Ms:perf[Math.floor(.5*docs)],node:process.version,
    rss_kib:process.resourceUsage().maxRSS}));
}
