"""Verify exact anonymous proof sources and replay their kernel dependencies."""
import concurrent.futures, hashlib, json, os, re, shutil, subprocess, tempfile
from collections import Counter
from pathlib import Path
ROOT=Path(__file__).resolve().parent
REPO=ROOT.parents[1]
M=json.loads((ROOT/'manifest.json').read_text())
MODS=M['modules']; ORDER=M['ordered']
LEAN=Path(os.environ['LEAN_BIN']).resolve()
CHECKER=LEAN.with_name('leanchecker')
MATHLIB=Path(os.environ['MATHLIB_ROOT']).resolve()
LAKE=LEAN.with_name('lake')
AX={'propext','Classical.choice','Quot.sound'}
FORBIDDEN=re.compile(r'\b(?:sorry|admit|axiom|native_decide|unsafe|opaque|implemented_by|extern|run_cmd|run_tac)\b')
AXLINE=re.compile(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])")
def req(cond,why):
 if not cond:raise RuntimeError(why)
def sha(b):return hashlib.sha256(b).hexdigest()
def run(args,wd,env):
 p=subprocess.run([str(x) for x in args],cwd=wd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 req(p.returncode==0, f'{args}:\n{p.stdout}')
 return p.stdout
# Preserve the exact verified sources. Only the explicitly identified unused-simp
# linter note is harmless; log it and still require successful compilation and full
# audit output. No proof/kernel diagnostics are suppressed.
UNUSED_SIMP=re.compile(r'^[^\n]*?\.lean:\d+:\d+: warning: This simp argument is unused:\n(?:(?!^[^\n]*?\.lean:\d+:\d+: (?:warning|error):).)*?^Note: This linter can be disabled with `set_option linter\.unusedSimpArgs false`[ \t]*\n?',re.M|re.S)
CONSTRUCTOR_NAME=re.compile(r'^BranchingCounterexample\.lean:\d+:\d+: warning: Local variable [^\n]+ resembles constructor [^\n]+\n\nNote: This linter can be disabled with `set_option linter\.constructorNameAsVariable false`[ \t]*\n?',re.M)
UNUSED_VAR=re.compile(r'^[^\n]*?\.lean:\d+:\d+: warning: unused variable [^\n]+\n\nNote: This linter can be disabled with `set_option linter\.unusedVariables false`[ \t]*\n?',re.M)
UNNEEDED_SEQ=re.compile(r'^[^\n]*?\.lean:\d+:\d+: warning: Used `tac1 <;> tac2` where `\(tac1; tac2\)` would suffice\n\nNote: This linter can be disabled with `set_option linter\.unnecessarySeqFocus false`[ \t]*\n?',re.M)
UNUSED_SECTION=re.compile(r'^[^\n]*?\.lean:\d+:\d+: warning: automatically included section variable\(s\) unused in theorem [^\n]+\n(?:(?!^[^\n]*?\.lean:\d+:\d+: (?:warning|error):).)*?^Note: This linter can be disabled with `set_option linter\.unusedSectionVars false`[ \t]*\n?',re.M|re.S)
UNREACHABLE=re.compile(r'^[^\n]*?\.lean:\d+:\d+: warning: this tactic is never executed\n\nNote: This linter can be disabled with `set_option linter\.unreachableTactic false`[ \t]*\n?',re.M)
UNUSED_TACTIC=re.compile(r'^[^\n]*?\.lean:\d+:\d+: warning: [^\n]+ tactic does nothing\n\nNote: This linter can be disabled with `set_option linter\.unusedTactic false`[ \t]*\n?',re.M)
def lints(output,name):
 filtered,n=UNREACHABLE.subn('',output)
 if n:print('REAL_KNOWN_UNREACHABLE_TACTIC',name,n,flush=True)
 filtered,n=UNUSED_TACTIC.subn('',filtered)
 if n:print('REAL_KNOWN_UNUSED_TACTIC',name,n,flush=True)
 filtered,n=UNUSED_SECTION.subn('',filtered)
 if n:print('REAL_KNOWN_UNUSED_SECTION',name,n,flush=True)
 filtered,n=UNNEEDED_SEQ.subn('',filtered)
 if n:print('REAL_KNOWN_SEQ_LINT',name,n,flush=True)
 filtered,n=UNUSED_SIMP.subn('',filtered)
 if n:print('NIGHT_KNOWN_UNUSED_SIMP',name,n,flush=True)
 filtered,n=UNUSED_VAR.subn('',filtered)
 if n:print('NIGHT_KNOWN_UNUSED_VARIABLE',name,n,flush=True)
 if name=='BranchingCounterexample':
  filtered=filtered.replace('AuditBranchingCounterexample.lean:', 'BranchingCounterexample.lean:')
  filtered,n=CONSTRUCTOR_NAME.subn('',filtered)
  if n:print('NIGHT_KNOWN_CONSTRUCTOR_LINT',name,n,flush=True)
 return filtered
def inventory(data,name):
 stack=[];pub=[];priv=[]
 for line in data.splitlines():
  m=re.match(r'^namespace\s+([\w.]+)\s*$',line)
  if m:stack.append(m[1]);continue
  m=re.match(r'^end\s+([\w.]+)\s*$',line)
  if m and stack and m[1]==stack[-1]:stack.pop();continue
  m=re.match(r'^\s*(?:@\[simp\]\s+)?(private\s+)?theorem\s+([A-Za-z][\w.\']*)\b',line)
  if m:
   req(stack and stack[0]==name,f'Namespace {name} {line}')
   (priv if m[1] else pub).append('.'.join(stack[1:]+[m[2]]))
 return pub,priv
def check(name,work,env):
 a=MODS[name];origin=REPO/a['path'];b=origin.read_bytes();s=b.decode()
 req(not origin.is_symlink() and sha(b)==a['sha256'],f'bad hash {name}')
 req(not FORBIDDEN.search(re.sub(r'/\-.*?\-/|--[^\n]*','',s,flags=re.S)),f'forbidden token {name}')
 pub,priv=inventory(s,name)
 req(pub==a['public'] and priv==a['private'], f'inventory {name}')
 req(len(pub+priv)==len(set(pub+priv)),f'duplicates {name}')
 req(set(a['new_public'])<=set(pub),f'new count {name}')
 imports=re.findall(r'^import ([A-Za-z][\w.]*)\s*$',s,re.M)
 req(imports==a['imports'],f'import inventory {name}')
 req(s.rstrip().endswith('end '+name),f'namespace ending {name}')
 dest=work/(name+'.lean');dest.write_bytes(b)
 print('NIGHT_COMPILING',name,flush=True)
 diag=run([LEAN,'-j2','-o',name+'.olean',dest.name],work,env)
 if diag.strip():print('COMPILE_DIAGNOSTICS',name,diag,flush=True)
 if a['kind']!='new':
  kernel=run([CHECKER,'-v',name],work,env)
  row={'kernel_sha256':sha(kernel.encode()),'module':name,'kind':a['kind'],'public':len(pub),'private':len(priv),'new_public':0,'source_sha256':sha(b),'audit_sha256':None}
  print('REAL_HISTORICAL_DEPENDENCY_COMPILED',name,flush=True)
  return row
 cmds=''.join(f'#print axioms {x}\n' for x in pub+priv)
 audit='Audit'+name
 src=s.rstrip()[:-len('end '+name)]+cmds+'end '+name+'\n'
 (work/(audit+'.lean')).write_text(src)
 out=run([LEAN,'-j2',audit+'.lean'],work,env)
 lines=[x for x in re.sub(r',\n\s+',', ',out).splitlines() if AXLINE.fullmatch(x)]
 if out.strip(): print('AUDIT_DIAGNOSTICS',name, '\n'.join(x for x in out.splitlines() if not AXLINE.fullmatch(x)),flush=True)
 expected=[(name+'.'+x,False) for x in pub]+[(name+'.'+x,True) for x in priv]
 req(len(lines)==len(expected),f'{name} expected {len(expected)} audit lines got {len(lines)}\n{out}')
 for line,(wanted,isprivate) in zip(lines,expected,strict=True):
  mm=AXLINE.fullmatch(line)
  req(mm is not None,f'{name} bad audit {line}')
  actual=mm[1]
  ok=(actual==wanted) if not isprivate else bool(re.fullmatch(r'_private\.'+audit+r'\.\d+\.'+re.escape(wanted),actual))
  req(ok and (not mm[2] or set(mm[2].split(', '))<=AX),f'{name} wrong axiom {line} expected {wanted}')
 req(sha(dest.read_bytes())==a['sha256'],f'{name} changed')
 kernel=run([CHECKER,'-v',name],work,env)
 row={'kernel_sha256':sha(kernel.encode()),'module':name,'kind':a['kind'],'public':len(pub),'private':len(priv),'new_public':len(a['new_public']),'source_sha256':sha(b),'audit_sha256':sha(out.encode())}
 print('REAL_MODULE_AUDITED',json.dumps(row,sort_keys=True),flush=True)
 return row
def main():
 req('version 4.30.0,' in subprocess.check_output([LEAN,'--version'],text=True),'Lean version')
 req(len(ORDER)==len(set(ORDER))==len(MODS),'order mismatch')
 req({p.stem for p in ROOT.glob('*.lean')}=={n for n,a in MODS.items() if not a['remote']},'unregistered sources')
 with tempfile.TemporaryDirectory(prefix='night-') as tmp:
  work=Path(tmp)
  env={**os.environ,'PATH':str(LEAN.parent)+os.pathsep+os.environ['PATH']}
  commit=run(['git','rev-parse','HEAD'],MATHLIB,env).strip()
  req(commit==M['mathlib'],f'Mathlib wrong commit {commit}')
  libpath=run([LAKE,'env','printenv','LEAN_PATH'],MATHLIB,env).strip()
  req(libpath and str(MATHLIB) in libpath,'Mathlib LEAN_PATH missing')
  env['LEAN_PATH']=str(work)+os.pathsep+libpath
  done=set();pending=list(ORDER);result={}
  # independent compilation only; every dependency must be built beforehand
  with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
   while pending:
    ready=[n for n in pending if all(i in done or i in ('Std','Init') or i.startswith('Mathlib.') for i in MODS[n]['imports'])]
    req(ready,f'missing dependencies {pending}')
    fs={n:pool.submit(check,n,work,env) for n in ready}
    for n in ready:result[n]=fs[n].result();pending.remove(n);done.add(n)
  (work/'NightAll.lean').write_text(''.join(f'import {n}\n' for n in ORDER))
  diag=run([LEAN,'-j2','-o','NightAll.olean','NightAll.lean'],work,env)
  req(not diag.strip(),f'aggregate: {diag}')
  print('REAL_AGGREGATE_KERNEL',len(ORDER),flush=True)
  proof=run([CHECKER,'-v','NightAll'],work,env);kernel=sha(proof.encode())
  print('REAL_AGGREGATE_OK',kernel,flush=True)
 results=[result[n] for n in ORDER]
 totals=Counter()
 for row in results:totals[row['kind']]+=row['public'];totals['all_public']+=row['public'];totals['private']+=row['private']
 req(dict(totals)==M['totals'],f'count mismatch {totals}')
 receipt={'commit':os.getenv('GITHUB_SHA'),'run':os.getenv('GITHUB_RUN_ID'),'lean':'4.30.0','totals':dict(totals),'modules':results,'aggregate_kernel_sha256':kernel,'mathlib':M['mathlib'],'manifest_sha256':sha((ROOT/'manifest.json').read_bytes())}
 Path(os.environ.get('NIGHT_RECEIPT','real-receipt.json')).write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
 print('REAL_VERIFIED',json.dumps(totals,sort_keys=True),receipt['commit'],flush=True)
if __name__=='__main__':main()
