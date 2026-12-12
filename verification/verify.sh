#!/usr/bin/env bash
# Argument: a prebuilt Lean 4.25.0 and Mathlib Lake workspace.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
if [[ $# -ne 1 ]]; then
  echo 'Usage: bash verification/verify.sh /path/to/prebuilt/mathlib4' >&2
  exit 2
fi
test -z "${PYTHONOPTIMIZE:-}" || { echo 'Python assertions must be enabled.'; exit 2; }
cd "$1"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cd "$here/../lean"
python3 - <<'PY'
import os,pathlib,re,subprocess,tempfile
def run(cmd):
    r=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(r.stdout, end='', flush=True)
    r.check_returncode()
    return r.stdout
if 'version 4.25.0,' not in run(['lean','--version']):
    raise SystemExit('Lean 4.25.0 required')
sources={p.stem:p for p in pathlib.Path('.').glob('*.lean')}
done=set()
with tempfile.TemporaryDirectory(prefix='proof-') as work:
    os.environ['LEAN_PATH']=work+os.pathsep+os.environ.get('LEAN_PATH','')
    printed={}
    def build(name):
        if name in done: return
        p=sources[name]
        code=p.read_text()
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',code):
            raise SystemExit('Unexpected placeholder or declaration: '+p.name)
        for dep in re.findall(r'^import\s+(\S+)',code,re.M):
            if dep in sources: build(dep)
        print('Compiling',p.name,flush=True)
        s=run(['lean','-o',os.path.join(work,name+'.olean'),p.name])
        for decl,axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s):
            if not set(axs.split(', ')) <= {'propext','Classical.choice','Quot.sound'}:
                raise SystemExit('Unexpected axiom: '+decl)
            printed[decl]=axs
        done.add(name)
    for name in sorted(sources): build(name)
    for decl in ['Atoms.peel', 'Atoms.cvd_union', 'Atoms.cost_iff', 'Atoms.reduce_to_terminal', 'Atoms.chordal_iff', 'Atoms.vc_iff_cvd', 'Atoms.atom_no_simp', 'Atoms.atom_classification', 'Atoms.cvd_on_atoms']:
        if decl not in printed: raise SystemExit('Missing axiom report: '+decl)
    print(f'PASS: {len(done)} Lean modules, {len(printed)} axiom reports. Exit code 0.')
PY
if [[ "${LEAN_ONLY:-0}" != 1 ]]; then
  python3 "$here/verify.py"
  python3 "$here/independent.py"
fi
