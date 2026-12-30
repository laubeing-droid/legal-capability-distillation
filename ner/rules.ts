// S1 baseline. Run with Node v24.22.3, Python 3.12 + PyYAML 6.0.3.
// Input and output are JSONL. Only opaque IDs and code-point spans leave this process.
// Upstream LCA d00f7a3f72add414946a770724993a7ca4ad2f58 is read-only.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { resolve } from "node:path";
import { createInterface } from "node:readline";
import { pathToFileURL } from "node:url";

const root = resolve(process.env.LCA ?? "/workspace/ner-lab/lca", "packages/engine");
const url = (file: string) => pathToFileURL(resolve(root, file)).href;
const sha = (bytes: Uint8Array) => createHash("sha256").update(bytes).digest("hex");
const pins = {
  "src/rules/canon.ts": "d318a54bdfd87ccdf0bdbaf482fffb473bdd472b030a35e42ea5859c2132500f",
  "src/rules/engine.ts": "d55955abb4a67276700b24cb55571a04f3d60475ece32709ff24c4d985dfd3e3",
  "src/rules/context.ts": "e24bdb7c6471652cb4581509681a5f50a60fd0bcb58d24b4696f6facc3f6c3f1",
  "src/rules/projects.ts": "46e6cc276441e6bcaa20f5e847c76bbff826d8cd9ffb61f4e2a5bbc188aab65e",
  "src/rules/organizations.ts": "096ac65d9eb4bc329c3f5aa58a7987bbe66ab43dba3902b20b6c2417c7b1967e",
  "rules/cn-canon-v1.yaml": "771f8bafa15448402f6f88a2c97e428f969328ea2c1dcb59e62b8adc11fe264f",
};

async function loadScanner() {
  for (const [file, hash] of Object.entries(pins)) {
    if (sha(readFileSync(resolve(root, file))) !== hash) throw Error();
  }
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
    const { runRules } = await import(url("src/rules/engine.ts"));
    const { loadCanon } = await import(canon);
    const rules = loadCanon();
    if (rules.categories.size !== 88 || rules.rules.length !== 94) throw Error();
    return runRules;
  } finally {
    hook.deregister();
  }
}

// Category projection for recognition, not the anonymizer's disposition.
// Keep court actors and institutions even if the rule's track is "keep".
// Project only after the engine's default conflict resolution.
function label(type: string) {
  if (type === "name" || type === "org_rep" || type === "court_actor") return "PER";
  if (type.startsWith("org_")) return "ORG";
  if (type === "address_label") return "address";
  return null;
}

let stage = "initialization";
try {
  const startScan = performance.now();
  const scan = await loadScanner();
  const loadMs = performance.now() - startScan;
  const elapsed: number[] = [];
  stage = "input or scan";
  const lines = createInterface({ input: process.stdin, crlfDelay: Infinity });
  for await (const line of lines) {
    const { id, text } = JSON.parse(line);
    if (!(typeof id === "string" || Number.isSafeInteger(id)) ||
        typeof text !== "string" || !text.isWellFormed()) throw Error();
    const offsets = new Int32Array(text.length + 1).fill(-1);
    let u16 = 0;
    let cp = 0;
    offsets[0] = 0;
    for (const ch of text) {
      u16 += ch.length;
      offsets[u16] = ++cp;
    }
    const entities = [];
    const t = performance.now();
    const hits = scan(text);
    elapsed.push(performance.now() - t);
    for (const hit of hits) {
      const role = label(hit.type);
      if (!role) continue;
      const start = offsets[hit.start], end = offsets[hit.end];
      if (!(0 <= start && start < end)) throw Error();
      entities.push({ start, end, label: role });
    }
    process.stdout.write(JSON.stringify({ id, entities }) + "\n");
  }
  if(process.env.S1_COST==="1")
    console.error(JSON.stringify({load_ms:loadMs,scan_ms:elapsed,rss_kib:process.resourceUsage().maxRSS,
      node:process.version,files:pins}));
} catch {
  console.error("LCA rules baseline failed during " + stage);
  process.exitCode = 1;
}
