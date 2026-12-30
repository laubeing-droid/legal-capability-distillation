// Research JSONL adapter for pinned LCA d00f7a3f. The only NER source is input spans.
// The resident process is sequential. No worker, release identity or output document.
import { project,tok } from "./project.ts";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { resolve } from "node:path";
import { createInterface } from "node:readline";
import { pathToFileURL } from "node:url";

const root = resolve(process.env.LCA ?? "/workspace/ner-lab/lca", "packages/engine");
const url = (file: string) => pathToFileURL(resolve(root, file)).href;
const sha = (bytes: Uint8Array) => createHash("sha256").update(bytes).digest("hex");
const files = [
  "package.json", "rules/cn-canon-v1.yaml",
  ...("dist/release dist/vault engine identity ledger/ledger ledger/security modes " +
      "ner/client ner/inference ner/model-source ner/segment priority review/hook " +
      "rules/canon rules/context rules/custom rules/engine rules/literals rules/organizations " +
      "rules/projects storage verify/facts verify/literals verify/verify writeback/gaps writeback/text")
    .split(" ").map(f => "src/"+f+".ts")
];
function check(ok: boolean) { if (!ok) throw Error(); }

async function loadEngine() {
  const manifest = files.map(f => f+" "+sha(readFileSync(resolve(root,f)))+"\n").join("");
  check(sha(Buffer.from(manifest)) === "a182d9afb726eb7e88390331b94d9ea68641b109dc32fcd936580bf7b0e6af03");
  // The npm yaml package is unavailable here. Bind only canon.ts's YAML reader
  // to the installed safe loader, before reading any research input. Pin the
  // decoded configuration as well as the bytes. No rule code is rewritten.
  const canon = url("src/rules/canon.ts");
  const parser = `
    import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
    export function parse(source) {
      const json = execFileSync("python3", ["-I","-B","-c",
        'import json,sys,yaml; json.dump(yaml.safe_load(sys.stdin.buffer),sys.stdout,sort_keys=True,separators=(",",":"))'
      ], {input: source, stdio: ["pipe","pipe","pipe"]});
      if (createHash("sha256").update(json).digest("hex") !==
          "07bdbaae0448d4e72146bf2b2db09331fa69f6a6d226a0f798ac760f08d192a0") throw Error();
      return JSON.parse(json);
    }`;
  const hook = registerHooks({
    resolve(specifier, context, next) {
      if (specifier === "yaml" && context.parentURL === canon) {
        return { shortCircuit: true, url: "data:text/javascript," + encodeURIComponent(parser) };
      }
      return next(specifier, context);
    },
  });
  try {
    const engine = await import(url("src/engine.ts"));
    const { loadCanon } = await import(canon);
    const rules = loadCanon();
    if (rules.categories.size !== 88 || rules.rules.length !== 94) throw Error();
    return engine;
  } finally {
    hook.deregister();
  }
}

type Candidate = {
  start: number; end: number; label: "PER" | "ORG" | "address";
  score: number; entropy: number; reviewRequired?: boolean;
};
function toNative(text: string, entities: Candidate[]) {
  check(typeof text === "string" && text.isWellFormed() && Array.isArray(entities));
  const utf16 = [0];
  const cp = new Map<number,number>([[0,0]]);
  for (const ch of text) {
    const next = utf16.at(-1)! + ch.length;
    cp.set(next, utf16.length);
    utf16.push(next);
  }
  const spans = entities.map(({ start, end, label, score, entropy, reviewRequired }) => {
    check(Number.isSafeInteger(start) && Number.isSafeInteger(end) && start>=0 && start<end && end<utf16.length);
    check(["PER","ORG","address"].includes(label));
    check([score,entropy].every(x => Number.isFinite(x) && x>=0 && x<=1.000001));
    check(reviewRequired === undefined || typeof reviewRequired === "boolean");
    return {start:utf16[start],end:utf16[end],type:label,score,entropy,reviewRequired};
  });
  return {cp, spans};
}

async function loadPipeline() {
  for (const [name,hash] of Object.entries({
    pipeline:"c69887000ee2d9791ab04b1e7fbe5068a5ac138bf86ef60517a33fc13633fa18",
    purity:"ea92d171744cca6f488b1450d388f520b28a9ad7cd81034549afa9da6ac9db8c",
    continuation:"afb1451347091671b43305dc9e13e2e9bad6d4a440b8112625453962273f2785",
    segment:"e68cb73068c53a7e2de38a0e6e083197a8007c720d2074029563cf408fed9efe"
  })) check(sha(readFileSync(resolve(root,"src/ner/"+name+".ts")))===hash);
  const contract=url("src/ner/pipeline.ts");
  const hook=registerHooks({
    resolve(specifier,context,next){
      if(context.parentURL===contract && specifier==="./inference.ts")
        return {shortCircuit:true,url:new URL("./project.ts",import.meta.url).href};
      return next(specifier,context);
    }
  });
  try { return (await import(contract)).runNerPipeline; } finally {hook.deregister();}
}

async function run() {
  const flags = process.argv.slice(2);
  check(flags.every(f => f==="--strict" || f==="--partial"));
  const strictReview = flags.includes("--strict");
  const mode = flags.includes("--partial") ? "partial" : "alias";
  const { createEngine, assessDelivery } = await loadEngine();
  const { NerWorkerClient } = await import(url("src/ner/client.ts"));
  const { physicalEdits } = await import(url("src/writeback/gaps.ts"));
  const { renderMask, applyReplacements } = await import(url("src/writeback/text.ts"));
  // One-shot, in-memory injection at infer(), before all downstream policy.
  // A clearly external marker prevents claiming either vault or master provenance.
  const infer = NerWorkerClient.prototype.infer;
  let pending: {text:string; spans: ReturnType<typeof toNative>["spans"]} | undefined;
  NerWorkerClient.prototype.infer = async function(text: string) {
    if (!pending || pending.text!==text) throw Error();
    const {spans} = pending;
    pending = undefined;
    return {ok:true, type:"spans", spans, meta:{modelSource:"external-research-spans",
      modelReleaseTag:"not-loaded"}};
  };
  const pipeline=await loadPipeline();
  const engine = createEngine({mode, strictReview});
  try {
    const lines = createInterface({input:process.stdin,crlfDelay:Infinity});
    const reader=lines[Symbol.asyncIterator]();
    for (;;) {
      const part=await reader.next();
      if (part.done) break;
      const {id,text,entities:supplied,frame,model} = JSON.parse(part.value);
      let projected=frame?project(text,frame):null;
      if(model){
        const session={...model,diff:0,exchange: async(batch:number[][])=>{
          process.stdout.write(JSON.stringify({batch})+"\n");
          const response=await reader.next();
          check(!response.done);
          return JSON.parse(response.value);
        }};
        const res=await pipeline(text,{session,tokenizer:tok,id2label:{},modelSource:"external-research-spans",
             modelReleaseTag:"research",modelSha256:model.sha});
        const cp=(n:number)=>[...text.slice(0,n)].length;
        projected={entities:res.spans.map((s:any)=>({label:s.type,start:cp(s.start),end:cp(s.end),
           score:s.score,entropy:s.entropy,reviewRequired:s.reviewRequired})),meta:res.meta,changed:session.diff};
      }
      const entities=projected?projected.entities:supplied;
      check(typeof id==="string" || Number.isSafeInteger(id));
      const {cp,spans} = toNative(text,entities);
      pending = {text,spans};
      const t0 = performance.now();
      const result = await engine.scrubText(text);
      const r = result.receipt;
      const decision = assessDelivery(r);
      const ms = performance.now()-t0;
      check(pending === undefined && r.ner.available && r.ner.modelSource==="external-research-spans");
      check(sha(Buffer.from(result.text)) === r.outputSha256 && !r.verify.residuals.renderDrift);
      const masked: number[][] = [];
      let spanReviews=0, defaultMasked=0, propagated=0, confirmed=0, protectedKeeps=0;
      const edits = [];
      const actions = [];
      for (const s of r.spans) {
        check(cp.has(s.start) && cp.has(s.end));
        const {action,provenance} = s;
        const mustReview = s.reviewRequired===true;
        spanReviews += +mustReview;
        defaultMasked += +(provenance==="defaultMasked");
        confirmed += +(provenance==="modelConfirmed");
        propagated += +(provenance==="writingPropagation");
        protectedKeeps += +(action==="keep" && ["court_actor","name","org_law_firm"].includes(s.type));
        actions.push({start:cp.get(s.start),end:cp.get(s.end),action,provenance,reviewRequired:mustReview,type:s.type});
        if (action==="keep") continue;
        const surface = text.slice(s.start,s.end);
        const replacement = action==="code" ? s.code : renderMask(action,s.type,surface);
        check(typeof replacement==="string");
        for (const part of physicalEdits(s.start,surface,replacement)) {
          edits.push(part);
          const before = text.slice(part.start,part.end);
          if (before===part.replacement) continue;
          let a=cp.get(part.start)!, b=cp.get(part.end)!;
          check(a!==undefined && b!==undefined);
          if (action==="partialMask") {
            // Exclude the unchanged visible prefix/suffix from the physical edit.
            const left=Array.from(before), right=Array.from(part.replacement);
            let i=0, j=0;
            const limit=Math.min(left.length,right.length);
            while (i<limit && left[i]===right[i]) i++;
            while (j<limit-i && left.at(-1-j)===right.at(-1-j)) j++;
            a+=i; b-=j;
          }
          if (a<b) masked.push([a,b]);
        }
      }
      check(applyReplacements(text,edits)===result.text);
      process.stdout.write(JSON.stringify({id, masked, review:decision.status!=="ready", ms,
        projected,rss_kib:process.resourceUsage().maxRSS,delivery:decision.status, reasons:decision.reasons, spanReview:spanReviews>0, spanReviews,
        defaultMasked,confirmed,propagated,protectedKeeps,mode,strictReview,actions,
        verify:r.verify.status,gates:r.verify.gates})+"\n");
    }
  } finally {
    pending = undefined;
    NerWorkerClient.prototype.infer = infer;
    await engine.dispose();
  }
}

try { await run(); }
catch {
  console.error("LCA action adapter failed; discard incomplete run");
  process.exitCode=1;
}
