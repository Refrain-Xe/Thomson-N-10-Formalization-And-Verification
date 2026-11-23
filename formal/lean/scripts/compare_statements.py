#!/usr/bin/env python3
"""usage: compare_statements.py Challenge.tsv Solution.tsv
Every constant declared in Challenge.lean must exist in Solution.lean with:
  - the same kind, universe-parameter count, and exact universe-parameter list,
  - the same fully pretty-printed (pp.all, pp.universes) type AND raw kernel Expr type,
  - and, for every definition, the same pretty-printed value, raw kernel Expr value,
    reducibility hints, and DefinitionSafety.
This is an exact string comparison, not a hash. Any axiom/opaque/quot declared in Solution.lean
or anywhere in the imported ThomsonN10.* module cone (when dumped with SCAN_PREFIX=ThomsonN10)
is a fatal error. Exit 1 on any difference.
Adapted from references/thomson-n7-lean/formal/lean/scripts/compare_statements.py (with
SKIP = set() so every challenge declaration is checked, plus raw kernel Expr/ConstantInfo fidelity)."""
import hashlib
import sys


def load(p):
    d = {}
    for lineno, l in enumerate(open(p), 1):
        l = l.rstrip("\n")
        if not l:
            continue
        cols = l.split("\t")
        if len(cols) != 10:
            raise ValueError(f"{p}:{lineno}: expected 10 TSV columns, got {len(cols)}")
        n = cols[0]
        if n in d:
            raise ValueError(f"{p}:{lineno}: duplicate constant row {n}")
        d[n] = tuple(cols[1:])  # (k, n_lv, pp_ty, pp_va, lps, hints, safety, raw_ty, raw_va)
    return d


C, S = load(sys.argv[1]), load(sys.argv[2])
SKIP = set()
missing = [n for n in C if n not in S and n not in SKIP]
bad_type = [
    n for n in C
    if n in S and n not in SKIP and (
        C[n][0] != S[n][0]        # kind
        or C[n][1] != S[n][1]     # #levelParams
        or C[n][2] != S[n][2]     # ppType
        or C[n][4] != S[n][4]     # levelParams
        or C[n][7] != S[n][7]     # raw kernel Expr type
    )
]
bad_val = [
    n for n in C
    if n in S and n not in SKIP and C[n][0] == "def" and (
        C[n][3] != S[n][3]        # ppVal
        or C[n][5] != S[n][5]     # hints
        or C[n][6] != S[n][6]     # safety
        or C[n][8] != S[n][8]     # raw kernel Expr value
    )
]
new_ax = [
    n for n, v in S.items()
    if v[0] in ("axiom", "opaque", "quot") or v[6] in ("unsafe", "partial")
]
cmp_ = [n for n in C if n in S and n not in SKIP]
digest_pp = hashlib.sha256(
    "\n".join(f"{n}\t" + "\t".join(C[n][:4]) for n in sorted(cmp_)).encode()
).hexdigest()
digest_raw = hashlib.sha256(
    "\n".join(f"{n}\t" + "\t".join(C[n]) for n in sorted(cmp_)).encode()
).hexdigest()
print(f"Challenge constants: {len(C)}   Solution rows: {len(S)}")
print(
    f"compared: {len(cmp_)} ({sum(1 for n in cmp_ if C[n][0] == 'def')} definitions with values, "
    f"pp + raw kernel Expr/hints/safety)   skipped (not attempted): {sorted(n for n in C if n in SKIP)}"
)
print(f"sha256 of the compared Challenge text: {digest_pp}")
print(f"sha256 of the compared Challenge raw kernel Exprs: {digest_raw}")
print("missing in Solution:", missing)
print("kind/universe/type mismatches:", bad_type)
print("definition value/hints/safety mismatches:", bad_val)
print("axiom/opaque/quot/unsafe/partial declared in Solution cone:", new_ax)
ok = not (missing or bad_type or bad_val or new_ax)
print("STATEMENT COMPARISON:", "OK" if ok else "FAILED")
sys.exit(0 if ok else 1)
