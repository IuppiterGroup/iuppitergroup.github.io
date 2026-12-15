# Copyright 2026 luppiter Group LLC. Prepared with Claude.
# Licensed under the Apache License, Version 2.0: http://www.apache.org/licenses/LICENSE-2.0
"""Copy the import closure of one module of openai/math into a Lean project, and scan it.

Usage: python fetch_closure.py <clone of openai/math> <module> <project dir>
Example: python fetch_closure.py ../math OAI.LinearAlgebra.SpectralBooks.ExactExponent .

Files already present are compared byte for byte. The scan reports any sorry, axiom,
native_decide, implemented_by, extern, opaque, admit or kernel-skipping option outside comments.
"""
import os, re, sys, shutil
repo, start, dest = sys.argv[1], sys.argv[2], sys.argv[3]
lean = os.path.join(repo, "lean")
imp = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»\'₀-₉]+)', re.M)
seen, todo, leanimps = set(), [start], set()
while todo:
    m = todo.pop()
    if m in seen: continue
    seen.add(m)
    for d in imp.findall(open(os.path.join(lean, *m.split("."))+".lean", encoding="utf-8").read()):
        if d.startswith("OAI."): todo.append(d)
        elif d.startswith("Lean"): leanimps.add(d)
new = same = diff = 0
for m in sorted(seen):
    rel = os.path.join(*m.split(".")) + ".lean"
    src, dst = os.path.join(lean, rel), os.path.join(dest, rel)
    if os.path.exists(dst):
        if open(src,'rb').read() == open(dst,'rb').read(): same += 1
        else: diff += 1; print("DIFFERS", m)
    else:
        os.makedirs(os.path.dirname(dst), exist_ok=True); shutil.copyfile(src, dst); new += 1
print("closure", len(seen), "already-present", same, "copied-new", new, "differs", diff)
print("Lean imports:", sorted(leanimps))
bad = re.compile(r'\bsorry\b|^\s*axiom\b|native_decide|implemented_by|@\[extern|skipKernelTC|debug\.skipKernel|addDeclWithoutChecking|ofReduceBool|^\s*opaque\b|\badmit\b', re.M)
hits = []
for m in sorted(seen):
    t = open(os.path.join(lean, *m.split("."))+".lean", encoding="utf-8").read()
    t2 = re.sub(r'/-.*?-/', '', t, flags=re.S); t2 = re.sub(r'--[^\n]*', '', t2)
    for h in bad.finditer(t2): hits.append((m, h.group(0).strip()))
print("redflag hits:", hits[:20], len(hits))
