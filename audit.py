"""Compile isolated Lean packages and check their published theorem inventories."""
import hashlib, json, os, re, subprocess, sys, tempfile
from graphlib import TopologicalSorter
from pathlib import Path

def require(cond,msg):
    if not cond:
        raise RuntimeError(msg)

def check(folder, expected, compile=True):
    directory=Path(folder).resolve()
    modules={p.stem:p for p in directory.glob("*.lean")}
    require(modules, "no Lean files")
    deps={}
    for name,p in modules.items():
        src=p.read_text(encoding="utf8")
        require(not re.search(r'^\s*(?:sorry|admit|axiom|unsafe|extern|#eval|run_tac)\b',src,re.M),p)
        imports=re.findall(r'^import (\S+)',src,re.M)
        deps[name]=[v for v in imports if not v.startswith("Mathlib.")]
        require(set(deps[name])<=modules.keys(),(p,deps[name]))
    names=[n for n in TopologicalSorter(deps).static_order()]
    require(expected and len(set(expected))==len(expected),expected)
    if not compile:return
    with tempfile.TemporaryDirectory() as tmp:
        env=dict(os.environ,LEAN_PATH=tmp+os.pathsep+os.environ.get("LEAN_PATH",""))
        for name in names:
            print("Building",directory.name,name,flush=True)
            subprocess.run(["lean","-j2","-o",tmp+"/"+name+".olean",name+".lean"],cwd=directory,env=env,check=True)
        code="\n".join(["import "+n for n in names]+["#print axioms "+t for t in expected])+"\n"
        Path(tmp,"Audit.lean").write_text(code,encoding="utf8")
        result=subprocess.run(["lean","--json","Audit.lean"],cwd=tmp,env=env,capture_output=True,text=True)
        seen=[]
        for line in result.stdout.splitlines():
            m=json.loads(line)
            report=m["data"]
            print(report,flush=True)
            require(m["severity"]=="information" or m["severity"]=="info",report)
            hit=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",report.strip())
            require(hit,report)
            require(not hit[2] or set(hit[2].split(", "))<={"propext","Classical.choice","Quot.sound"},report)
            seen.append(hit[1])
        require(result.returncode==0 and sorted(expected)==sorted(seen),(result.stderr,expected,seen))
    print(f"PASS {directory.name}: {len(names)} modules, {len(seen)} axiom checks",flush=True)

if __name__=="__main__":
    for slug,proof in json.loads(Path("manifest.json").read_text()).items():
        if slug not in sys.argv[1:]:continue
        print("PR",slug,proof["head"],flush=True)
        target=Path("source")/"reviews"
        tree=subprocess.check_output(["git","-C","source","rev-parse","HEAD:reviews"],text=True).strip()
        require(tree==proof["tree"],tree)
        for package,expected in proof["packages"].items():
            check(target/package,expected)
