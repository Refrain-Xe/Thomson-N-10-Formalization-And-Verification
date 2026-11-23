#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""export_lean_stage_b.py — Self-verifying Lean 4 certificate exporter for Thomson N=10 Stage B.

Reads the two exact rational untyped S_3 SDP certificates inside thomson-n10/certificates/:
  1. n10-symcap-m4o5_M6K6.json  (antipodal forcing: excludes m >= -4/5 by +9.66e-3, deg 10)
  2. n10-symcap-m1_M10K10.json  (global sharp cap on [-1, 1]: gap 8.59e-19, deg 18)

Converts every PSD block via high-precision Cholesky rounding into exact zero-Delta integer
Cholesky factors, pre-verifies EVERY Kronecker identity, degree bound, L1 bound, 1D minorant
identity, and 7-piece Bernstein L3 tube-forcing certificate in exact Python integer arithmetic,
and emits Lean 4 modules under thomson-n10/formal/lean/ThomsonN10/StageB/:
  - AntiForcingData.lean
  - CapCertHarmData.lean
  - CapCertSosData.lean
  - CapCertSosSlice{M9..9}.lean (19 parallel 2D-Kronecker slices)
  - CapCertBernData.lean
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
LEAN_STAGEB = REPO / "formal" / "lean" / "ThomsonN10" / "StageB"
sys.path.insert(0, str(HERE))

from exact_utils import F0, F1, F2, F3  # noqa: E402
from sym_cap_sdpa import SymCapModel    # noqa: E402

# Canonical shared rational constants for N=10:
# z* = 0.42268742404398606616840236375168171451755989268582...
# E* = 32.716949460147588154557057519699940029705341498503...
Z_LO = Fraction(422687424043986066, 10**18)
Z_HI = Fraction(422687424043986067, 10**18)
E_GSD_HI_NUM = 327169494601475882
E_GSD_HI_DEN = 10**16
E_GSD_HI = Fraction(E_GSD_HI_NUM, E_GSD_HI_DEN)


def floor_sqrt_rat(q: Fraction, den: int) -> Fraction:
    num = math.isqrt((q.numerator * den * den) // q.denominator)
    while (num + 1) * (num + 1) * q.denominator <= q.numerator * den * den:
        num += 1
    while num * num * q.denominator > q.numerator * den * den:
        num -= 1
    r = Fraction(num, den)
    assert r * r <= q
    return r


def ceil_sqrt_rat_den(q: Fraction, den: int) -> Fraction:
    num = math.isqrt((q.numerator * den * den) // q.denominator)
    while num * num * q.denominator < q.numerator * den * den:
        num += 1
    r = Fraction(num, den)
    assert q <= r * r
    return r


def compute_nu_containers() -> list[tuple[Fraction, Fraction]]:
    """Exact rational containers [nu_k_lo, nu_k_hi] for the 7 levels on z in [Z_LO, Z_HI]."""
    D20 = 10**22
    s2_lo = floor_sqrt_rat(Fraction(2), D20)
    s2_hi = ceil_sqrt_rat_den(Fraction(2), D20)
    z2_lo = Z_LO * Z_LO
    z2_hi = Z_HI * Z_HI
    r2_lo = 1 - z2_hi
    r2_hi = 1 - z2_lo
    # half_r2_s2 = (1 - z^2) * sqrt(2) / 2
    hrs_lo = r2_lo * s2_lo / 2
    hrs_hi = r2_hi * s2_hi / 2
    return [
        (Fraction(-1), Fraction(-1)),               # 0: -1
        (-(hrs_hi + z2_hi), -(hrs_lo + z2_lo)),     # 1: -r^2 sqrt(2)/2 - z^2
        (2 * z2_lo - 1, 2 * z2_hi - 1),             # 2: 2 z^2 - 1
        (-Z_HI, -Z_LO),                             # 3: -z
        (z2_lo, z2_hi),                             # 4: z^2
        (hrs_lo - z2_hi, hrs_hi - z2_lo),           # 5: r^2 sqrt(2)/2 - z^2
        (Z_LO, Z_HI),                               # 6: z
    ]


# ---------------------------------------------------------------------------
# Exact Integer / Polynomial Helpers matching PolyKron.lean 1-to-1
# ---------------------------------------------------------------------------

def load_utri_matrix(bj: dict) -> list[list[Fraction]]:
    sz = bj["size"]
    mat = [[F0] * sz for _ in range(sz)]
    for i in range(sz):
        for off, s in enumerate(bj["utri"][i]):
            v = Fraction(s)
            mat[i][i + off] = v
            mat[i + off][i] = v
    return mat


def cholesky_cols_int(mat_frac: list[list[Fraction]], B: int):
    mp.mp.dps = 110
    n = len(mat_frac)
    A = mp.matrix([[mp.mpf(x.numerator) / x.denominator for x in row] for row in mat_frac])
    L = mp.cholesky(A)
    S = 1 << B
    cols_sparse: list[list[tuple[int, int]]] = []
    cols_dense: list[list[int]] = []
    L_int = [[0] * n for _ in range(n)]
    for k in range(n):
        col_sp = []
        col_dn = [0] * n
        for i in range(k, n):
            v = int(mp.nint(L[i, k] * S))
            L_int[i][k] = v
            col_dn[i] = v
            if v != 0:
                col_sp.append((i, v))
        if col_sp:
            cols_sparse.append(col_sp)
            while col_dn and col_dn[-1] == 0:
                col_dn.pop()
            cols_dense.append(col_dn)
    return cols_sparse, cols_dense


def scale_poly_to_int(p: dict[tuple[int, int, int], Fraction], scale: int) -> list[tuple[int, int, int, int]]:
    out = []
    for (a, b, c), v in sorted(p.items()):
        sv = v * scale
        assert sv.denominator == 1, f"Non-integer scaled coeff {sv} at {(a, b, c)}"
        if sv.numerator != 0:
            out.append((sv.numerator, a, b, c))
    return out


def poly3_to_dict(p: list[tuple[int, int, int, int]]) -> dict[tuple[int, int, int], int]:
    d: dict[tuple[int, int, int], int] = {}
    for c, a, b, e in p:
        if c:
            d[(a, b, e)] = d.get((a, b, e), 0) + c
    return {k: v for k, v in d.items() if v}


def dict_to_poly3(d: dict[tuple[int, int, int], int]) -> list[tuple[int, int, int, int]]:
    return [(v, a, b, c) for (a, b, c), v in sorted(d.items()) if v != 0]


def dict_add(d1: dict, d2: dict, mult: int = 1) -> dict:
    out = dict(d1)
    for k, v in d2.items():
        nv = out.get(k, 0) + mult * v
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def dict_mul(d1: dict, d2: dict) -> dict:
    out: dict = {}
    for (a1, b1, c1), v1 in d1.items():
        for (a2, b2, c2), v2 in d2.items():
            key = (a1 + a2, b1 + b2, c1 + c2)
            nv = out.get(key, 0) + v1 * v2
            if nv:
                out[key] = nv
            else:
                out.pop(key, None)
    return out


def dict_perm(d: dict, perm: tuple[int, int, int]) -> dict:
    out: dict = {}
    for e, v in d.items():
        ne = [0, 0, 0]
        ne[perm[0]] += e[0]
        ne[perm[1]] += e[1]
        ne[perm[2]] += e[2]
        key = (ne[0], ne[1], ne[2])
        nv = out.get(key, 0) + v
        if nv:
            out[key] = nv
        else:
            out.pop(key, None)
    return out


def kev3_shift(eu: int, ev: int, et: int, p: list[tuple[int, int, int, int]]) -> int:
    acc = 0
    for c, a, b, d in p:
        acc += c << (eu * a + ev * b + et * d)
    return acc


def pevalZ(p: list[int], y: int) -> int:
    acc = 0
    for c in reversed(p):
        acc = c + y * acc
    return acc


def q3Z(k: int, U: int, V: int, T: int) -> int:
    if k == 0:
        return 1
    if k == 1:
        return T - U * V
    q0, q1 = 1, T - U * V
    a = 2 * (T - U * V)
    b = (1 - U * U) * (1 - V * V)
    for _ in range(2, k + 1):
        q0, q1 = q1, a * q1 - b * q0
    return q1


def q3L1(k: int) -> int:
    if k == 0:
        return 1
    if k == 1:
        return 2
    a, b = 1, 2
    for _ in range(2, k + 1):
        a, b = b, 4 * b + 4 * a
    return b


def harm_blk_kev_shift(eu: int, ev: int, et: int, k: int, cols: list[list[tuple[int, int]]]) -> int:
    U, V, T = 1 << eu, 1 << ev, 1 << et
    qk = q3Z(k, U, V, T)
    sp = 0
    for col in cols:
        su = sum(c << (eu * a) for a, c in col)
        sv = sum(c << (ev * a) for a, c in col)
        sp += su * sv
    return qk * sp


def harm_list_kev_shift(eu: int, ev: int, et: int, blks) -> int:
    return sum(harm_blk_kev_shift(eu, ev, et, k, cols) for k, _, cols in blks)


def harm_list_l1(blks) -> int:
    tot = 0
    for k, _, cols in blks:
        ss = 0
        for col in cols:
            s = sum(abs(c) for _, c in col)
            ss += s * s
        tot += q3L1(k) * ss
    return tot


def chol_plain_kev_shift(eu: int, ev: int, et: int, mult: int, mp_p: list, basis: list, cols: list) -> int:
    bvals = [kev3_shift(eu, ev, et, b) for b in basis]
    ss = 0
    for col in cols:
        s = sum(c * bvals[idx] for idx, c in col)
        ss += s * s
    return mult * kev3_shift(eu, ev, et, mp_p) * ss


def chol_plain_l1(mult: int, mp_p: list, basis: list, cols: list) -> int:
    bl1 = [sum(abs(c) for c, _, _, _ in b) for b in basis]
    ss = 0
    for col in cols:
        s = sum(abs(c) * bl1[idx] for idx, c in col)
        ss += s * s
    return mult * sum(abs(c) for c, _, _, _ in mp_p) * ss


def chol_std_kev(w: int, D: int, mp_p: list, e1: list, e2: list, cols: list) -> int:
    eu, ev, et = w, w * D, w * D * D
    v1 = [kev3_shift(eu, ev, et, b) for b in e1]
    v2 = [kev3_shift(eu, ev, et, b) for b in e2]
    ss = 0
    for col in cols:
        s1 = sum(c * v1[idx] for idx, c in col)
        s2 = sum(c * v2[idx] for idx, c in col)
        ss += s1 * s1 + 3 * s2 * s2
    return kev3_shift(eu, ev, et, mp_p) * ss


def chol_std_l1(mp_p: list, e1: list, e2: list, cols: list) -> int:
    l1_1 = [sum(abs(c) for c, _, _, _ in b) for b in e1]
    l1_2 = [sum(abs(c) for c, _, _, _ in b) for b in e2]
    ss = 0
    for col in cols:
        s1 = sum(abs(c) * l1_1[idx] for idx, c in col)
        s2 = sum(abs(c) * l1_2[idx] for idx, c in col)
        ss += s1 * s1 + 3 * s2 * s2
    return sum(abs(c) for c, _, _, _ in mp_p) * ss


def padd_1d(p: list[int], q: list[int]) -> list[int]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def pscale_1d(c: int, p: list[int]) -> list[int]:
    return [c * x for x in p]


def pmul_1d(p: list[int], q: list[int]) -> list[int]:
    if not p or not q:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] += a * b
    return out


def chol1d_poly(cols: list[list[int]]) -> list[int]:
    acc: list[int] = []
    for col in cols:
        acc = padd_1d(acc, pmul_1d(col, col))
    return acc


def two_y_H_1m2y2(h_int: list[int]) -> list[int]:
    out = [0] * (2 * len(h_int))
    for d, hd in enumerate(h_int):
        if not hd:
            continue
        for j in range(d + 1):
            c = 2 * math.comb(d, j) * ((-2) ** j) * hd
            out[2 * j + 1] += c
    while out and out[-1] == 0:
        out.pop()
    return out


def harm_list_to_dict(Q_polys: list[dict], blks) -> dict:
    tot: dict = {}
    for k, _, cols in blks:
        qk = {e: int(v) for e, v in Q_polys[k].items()}
        uv_dict: dict = {}
        for col in cols:
            for a, ca in col:
                for b, cb in col:
                    key = (a, b, 0)
                    uv_dict[key] = uv_dict.get(key, 0) + ca * cb
        uv_dict = {e: v for e, v in uv_dict.items() if v}
        tot = dict_add(tot, dict_mul(qk, uv_dict))
    return tot


def eval_g_int_dict(s_dict: dict) -> list[int]:
    out: dict[int, int] = {}
    for (a, b, c), v in s_dict.items():
        for d in (b + c, a + c, a + b):
            out[d] = out.get(d, 0) + v
    if not out:
        return []
    md = max(out)
    res = [out.get(i, 0) for i in range(md + 1)]
    while res and res[-1] == 0:
        res.pop()
    return res


def plain_blk_to_dict(mult: int, mp_p: list, basis: list, cols: list) -> dict:
    b_dicts = [poly3_to_dict(b) for b in basis]
    ss: dict = {}
    for col in cols:
        lin: dict = {}
        for idx, c in col:
            lin = dict_add(lin, b_dicts[idx], c)
        ss = dict_add(ss, dict_mul(lin, lin))
    return dict_mul(poly3_to_dict([(mult * c, a, b, d) for c, a, b, d in mp_p]), ss)


def std_blk_to_dict(mp_p: list, e1: list, e2: list, cols: list) -> dict:
    d1 = [poly3_to_dict(b) for b in e1]
    d2 = [poly3_to_dict(b) for b in e2]
    ss: dict = {}
    for col in cols:
        l1: dict = {}
        l2: dict = {}
        for idx, c in col:
            l1 = dict_add(l1, d1[idx], c)
            l2 = dict_add(l2, d2[idx], c)
        ss = dict_add(ss, dict_mul(l1, l1), 1)
        ss = dict_add(ss, dict_mul(l2, l2), 3)
    return dict_mul(poly3_to_dict(mp_p), ss)


def list_1d_to_dict(p: list[int], var: int) -> dict:
    out = {}
    for d, c in enumerate(p):
        if c:
            e = [0, 0, 0]
            e[var] = d
            out[tuple(e)] = c
    return out


def fmt_list_int(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_cols_1d(cols: list[list[int]]) -> str:
    items = [fmt_list_int(c) for c in cols]
    return "[\n  " + ",\n  ".join(items) + "\n]"


def fmt_harm_blk(k: int, m: int, cols: list[list[tuple[int, int]]]) -> str:
    items = ["[" + ", ".join(f"({i}, {c})" for i, c in col) + "]" for col in cols]
    return f"{{ k := {k}, m := {m}, cols := #[\n    " + ",\n    ".join(items) + "\n  ] }"


def fmt_raw_int(n: int) -> str:
    return f"Int.ofNat {n}" if n >= 0 else f"Int.negSucc {-n - 1}"


def fmt_raw_poly3(p: list) -> str:
    return "[" + ", ".join(f"({fmt_raw_int(c)}, {a}, {b}, {d})" for c, a, b, d in p) + "]"


def fmt_raw_col(col: list) -> str:
    return "[" + ", ".join(f"({i}, {fmt_raw_int(c)})" for i, c in col) + "]"


def build_bernstein_piece(P: list[int], u1: int, u2: int, w1: int, w2: int, max_elev: int = 200):
    n = len(P) - 1
    while n > 0 and P[n] == 0:
        n -= 1
    P = P[: n + 1]
    Delta = u2 * w1 - w2 * u1
    assert Delta > 0, f"Invalid interval [{u1}/{u2}, {w1}/{w2}]"

    def hmul(a: list[int], b: list[int]) -> list[int]:
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        out[i + j] += x * y
        return out

    def hpow(base: list[int], k: int) -> list[int]:
        res = [1]
        for _ in range(k):
            res = hmul(res, base)
        return res

    Y_h = [u1, w1]
    O_h = [u2, w2]
    beta = [0] * (n + 1)
    for k, pk in enumerate(P):
        if pk == 0:
            continue
        term = hmul(hpow(Y_h, k), hpow(O_h, n - k))
        for i, v in enumerate(term):
            beta[i] += pk * v
    Lam = Delta ** n

    elev = 0
    while min(beta) < 0:
        elev += 1
        if elev > max_elev:
            raise RuntimeError(f"Bernstein elevation failed on [{u1}/{u2}, {w1}/{w2}] after {max_elev}")
        beta = hmul(beta, O_h)
        Lam *= Delta

    g = Lam
    for b in beta:
        g = math.gcd(g, b)
    if g > 1:
        Lam //= g
        beta = [b // g for b in beta]

    # Exact verification matching PolyKron.BPiece.check
    a_poly = [-u1, u2]
    b_poly = [w1, -w2]
    deg_tot = len(beta) - 1
    acc = [0]
    pow_a = [[1]]
    pow_b = [[1]]
    for _ in range(deg_tot):
        pow_a.append(pmul_1d(pow_a[-1], a_poly))
        pow_b.append(pmul_1d(pow_b[-1], b_poly))
    for i, bi in enumerate(beta):
        if bi:
            acc = padd_1d(acc, pscale_1d(bi, pmul_1d(pow_a[i], pow_b[deg_tot - i])))
    lhs = pscale_1d(Lam, P)
    diff = padd_1d(lhs, pscale_1d(-1, acc))
    assert all(x == 0 for x in diff), "Bernstein identity check failed!"
    return dict(u1=u1, u2=u2, w1=w1, w2=w2, Lam=Lam, beta=beta, elev=elev)


# ---------------------------------------------------------------------------
# PART 1: Export AntiForcingData.lean ([-4/5, 1], M=6, K=6, deg 10)
# ---------------------------------------------------------------------------

def export_antiforcing(B: int = 36, D_kron: int = 12):
    t0 = time.time()
    print(f"\n=== Exporting AntiForcingData.lean ([-4/5, 1], M=6, K=6, B={B}, D={D_kron}) ===")
    path = REPO / "certificates" / "n10-symcap-m4o5_M6K6.json"
    raw = json.loads(path.read_text())
    a0 = Fraction(raw["a0"])
    M, K = int(raw["M"]), int(raw["K"])
    assert a0 == Fraction(-4, 5) and M == 6 and K == 6
    model = SymCapModel(10, a0, M, K)

    S2 = 1 << (2 * B)
    rS2 = lambda q: int(round(q * S2))
    e_int = math.floor(Fraction(raw["e"]) * S2)
    H_int = [rS2(Fraction(x)) for x in raw["h"]]
    bj_map = {b["name"]: b for b in raw["blocks"]}
    spec_map = {b["name"]: b for b in model.blocks}

    harmBlks = []
    for k in range(K):
        cols_sp, _ = cholesky_cols_int(load_utri_matrix(bj_map[f"F_{k}"]), B)
        harmBlks.append((k, M - k, cols_sp))

    s_dict = harm_list_to_dict(model.Q, harmBlks)
    s111_int = sum(s_dict.values())
    assert s111_int == harm_list_kev_shift(0, 0, 0, harmBlks)
    g_int = eval_g_int_dict(s_dict)

    def mk_plain(name: str, mult: int, mp_scale: int, basis_scale: int):
        spec = spec_map[name]
        cols_sp, _ = cholesky_cols_int(load_utri_matrix(bj_map[name]), B)
        mp_p = scale_poly_to_int(spec["mp"], mp_scale)
        basis_p = [scale_poly_to_int(b, basis_scale) for b in spec["basis"]]
        return (name, mult, mp_p, basis_p, cols_sp)

    def mk_std(name: str, mp_mult: int, basis_scale: int):
        spec = spec_map[name]
        cols_sp, _ = cholesky_cols_int(load_utri_matrix(bj_map[name]), B)
        mp_p = scale_poly_to_int(spec["mp"], mp_mult)
        e1_p = [scale_poly_to_int(pair[0], basis_scale) for pair in spec["basis"]]
        e2_p = [scale_poly_to_int(pair[1], basis_scale) for pair in spec["basis"]]
        return (name, mp_p, e1_p, e2_p, cols_sp)

    # K_cap = 180!
    # 180 * S^2 * slack = 60*(H(u)+H(v)+H(t)) - 4*e - 20*s(1,1,1) - 60*(g(u)+g(v)+g(t)) - 480*(s(u,v,t)+s(u,t,v)+s(v,t,u))
    sos_plain_s3 = [
        mk_plain("SOS_1_triv", 5, 1, 6),
        mk_plain("SOS_1_sign", 5, 1, 6),
        mk_plain("SOS_detG_triv", 5, 1, 6),
        mk_plain("SOS_detG_sign", 5, 1, 6),
    ]
    sos_std_s3 = [
        mk_std("SOS_1_std", 15, 2),
        mk_std("SOS_detG_std", 15, 2),
    ]
    sos_ulo = [
        mk_plain("SOS_ulo_even", 3, 5, 2),
        mk_plain("SOS_ulo_odd", 3, 5, 2),
    ]
    sos_uhi = [
        mk_plain("SOS_uhi_even", 15, 1, 2),
        mk_plain("SOS_uhi_odd", 15, 1, 2),
    ]

    slack_d: dict = {}
    for var in (0, 1, 2):
        slack_d = dict_add(slack_d, list_1d_to_dict(H_int, var), 60)
        slack_d = dict_add(slack_d, list_1d_to_dict(g_int, var), -60)
    slack_d = dict_add(slack_d, {(0, 0, 0): -4 * e_int - 20 * s111_int}, 1)
    slack_d = dict_add(slack_d, s_dict, -480)
    slack_d = dict_add(slack_d, dict_perm(s_dict, (0, 2, 1)), -480)
    slack_d = dict_add(slack_d, dict_perm(s_dict, (1, 2, 0)), -480)

    sos_d: dict = {}
    for _, mult, mp_p, bas, cols in sos_plain_s3:
        sos_d = dict_add(sos_d, plain_blk_to_dict(mult, mp_p, bas, cols))
    for _, mp_p, e1, e2, cols in sos_std_s3:
        sos_d = dict_add(sos_d, std_blk_to_dict(mp_p, e1, e2, cols))
    for _, mult, mp_p, bas, cols in sos_ulo + sos_uhi:
        bd = plain_blk_to_dict(mult, mp_p, bas, cols)
        sos_d = dict_add(sos_d, bd)
        sos_d = dict_add(sos_d, dict_perm(bd, (1, 0, 2)))
        sos_d = dict_add(sos_d, dict_perm(bd, (2, 0, 1)))
    res_slack_p = dict_to_poly3(dict_add(slack_d, sos_d, -1))

    # 1D minorant: b^2 = 9/10, multiply by 10 * S^2
    sig = [cholesky_cols_int(load_utri_matrix(bj_map[f"sig_{i}"]), B)[1] for i in range(4)]
    res_y = padd_1d(pscale_1d(10, padd_1d(two_y_H_1m2y2(H_int), [-S2])),
            padd_1d(pscale_1d(10, chol1d_poly(sig[0])),
            padd_1d(pmul_1d([0, 10], chol1d_poly(sig[1])),
            padd_1d(pmul_1d([9, 0, -10], chol1d_poly(sig[2])),
                    pmul_1d([0, 9, 0, -10], chol1d_poly(sig[3]))))))
    while res_y and res_y[-1] == 0:
        res_y.pop()

    l1_l = lambda lst: sum(abs(x) for x in lst)
    l1_p3 = lambda p: sum(abs(c) for c, _, _, _ in p)
    l1_h = harm_list_l1(harmBlks)
    L1_af = (3 * 60 * l1_l(H_int) + 4 * abs(e_int) + 20 * abs(s111_int)
             + 3 * 60 * 3 * l1_h + 480 * 3 * l1_h
             + sum(chol_plain_l1(m, mp_p, b, c) for _, m, mp_p, b, c in sos_plain_s3)
             + sum(chol_std_l1(mp_p, e1, e2, c) for _, mp_p, e1, e2, c in sos_std_s3)
             + 3 * sum(chol_plain_l1(m, mp_p, b, c) for _, m, mp_p, b, c in sos_ulo + sos_uhi)
             + l1_p3(res_slack_p))
    w_af = L1_af.bit_length() + 4

    # Pre-verify 3D Kronecker identity == 0!
    eu, ev, et = w_af, w_af * D_kron, w_af * D_kron * D_kron
    U, V, T = 1 << eu, 1 << ev, 1 << et
    gu = harm_list_kev_shift(0, eu, eu, harmBlks) + harm_list_kev_shift(eu, 0, eu, harmBlks) + harm_list_kev_shift(eu, eu, 0, harmBlks)
    gv = harm_list_kev_shift(0, ev, ev, harmBlks) + harm_list_kev_shift(ev, 0, ev, harmBlks) + harm_list_kev_shift(ev, ev, 0, harmBlks)
    gt = harm_list_kev_shift(0, et, et, harmBlks) + harm_list_kev_shift(et, 0, et, harmBlks) + harm_list_kev_shift(et, et, 0, harmBlks)
    lhs = (60 * (pevalZ(H_int, U) + pevalZ(H_int, V) + pevalZ(H_int, T))
           - 4 * e_int - 20 * s111_int - 60 * (gu + gv + gt)
           - 480 * (harm_list_kev_shift(eu, ev, et, harmBlks)
                    + harm_list_kev_shift(eu, et, ev, harmBlks)
                    + harm_list_kev_shift(ev, et, eu, harmBlks)))
    rhs = (sum(chol_plain_kev_shift(eu, ev, et, m, mp_p, b, c) for _, m, mp_p, b, c in sos_plain_s3)
           + sum(chol_std_kev(w_af, D_kron, mp_p, e1, e2, c) for _, mp_p, e1, e2, c in sos_std_s3)
           + sum(chol_plain_kev_shift(eu, ev, et, m, mp_p, b, c)
                 + chol_plain_kev_shift(ev, eu, et, m, mp_p, b, c)
                 + chol_plain_kev_shift(et, eu, ev, m, mp_p, b, c)
                 for _, m, mp_p, b, c in sos_ulo + sos_uhi)
           + kev3_shift(eu, ev, et, res_slack_p))
    assert lhs == rhs, "ANTIFORCING KRONECKER CHECK FAILED!"

    # Bound check: E_gsd_hi * (1 + R2) < e - 45*R1
    # R1 = r1_l1 / (180*S2) => 45*R1 = r1_l1 / (4*S2)
    # R2 = r2_l1 / (10*S2)
    # Multiply by 20 * S2 * E_GSD_HI_DEN:
    #   E_GSD_HI_NUM * 2 * (10*S2 + r2_l1) < E_GSD_HI_DEN * (20*e_int - 5*r1_l1)
    r1_l1 = l1_p3(res_slack_p)
    r2_l1 = l1_l(res_y)
    assert E_GSD_HI_NUM * 2 * (10 * S2 + r2_l1) < E_GSD_HI_DEN * (20 * e_int - 5 * r1_l1)
    cert_f = float((Fraction(e_int, S2) - Fraction(r1_l1, 4 * S2)) / (1 + Fraction(r2_l1, 10 * S2)))
    print(f"  [OK] Pre-verified AntiForcing Kron == 0 (w={w_af}, D={D_kron}), certified={cert_f:.12f}, margin=+{cert_f - float(E_GSD_HI):.6e}")

    lines = [
        "import ThomsonN10.StageB.PolyKronCore",
        "",
        "/-!",
        "# Thomson N = 10 Stage B — Antipodal-Forcing Untyped `S₃` Certificate (`[-4/5, 1]`, `M=6, K=6`)",
        "",
        "Auto-generated by `numerics/bounds/export_lean_stage_b.py` from",
        "`certificates/n10-symcap-m4o5_M6K6.json`.",
        "-/",
        "",
        "set_option maxHeartbeats 8000000",
        "set_option maxRecDepth 200000",
        "",
        "namespace ThomsonN10.StageB.AntiForcingData",
        "",
        "open ThomsonN10.StageB.PolyKron",
        "",
        f"def B_bits : Nat := {B}",
        f"def S2 : Int := {S2}",
        f"def D_kron : Nat := {D_kron}",
        f"def w_kron : Nat := {w_af}",
        "",
        f"def E_gsd_hi_num : Int := {E_GSD_HI_NUM}",
        f"def E_gsd_hi_den : Int := {E_GSD_HI_DEN}",
        "",
        f"def e_int : Int := {e_int}",
        f"def H_int : List Int := {fmt_list_int(H_int)}",
        "",
        "def harmBlks : List CholHarmBlk := [",
        "  " + ",\n  ".join(fmt_harm_blk(k, m, c) for k, m, c in harmBlks),
        "]",
        "",
    ]

    def emit_plain(list_name: str, items: list):
        names = []
        for name, mult, mp_p, bas, cols in items:
            vname = f"blk_{name}"
            names.append(vname)
            lines.append(f"def {vname} : CholPlainBlk := {{")
            lines.append(f"  mult := {mult},")
            lines.append(f"  mp := {fmt_raw_poly3(mp_p)},")
            lines.append("  basis := #[")
            lines.append(",\n".join(f"    {fmt_raw_poly3(b)}" for b in bas))
            lines.append("  ],")
            lines.append("  cols := #[")
            lines.append(",\n".join(f"    {fmt_raw_col(col)}" for col in cols))
            lines.append("  ]")
            lines.append("}")
        lines.append(f"def {list_name} : List CholPlainBlk := [{', '.join(names)}]")
        lines.append("")

    def emit_std(list_name: str, items: list):
        names = []
        for name, mp_p, e1, e2, cols in items:
            vname = f"blk_{name}"
            names.append(vname)
            lines.append(f"def {vname} : CholStdBlk := {{")
            lines.append(f"  mp := {fmt_raw_poly3(mp_p)},")
            lines.append("  e1 := #[")
            lines.append(",\n".join(f"    {fmt_raw_poly3(b)}" for b in e1))
            lines.append("  ],")
            lines.append("  e2 := #[")
            lines.append(",\n".join(f"    {fmt_raw_poly3(b)}" for b in e2))
            lines.append("  ],")
            lines.append("  cols := #[")
            lines.append(",\n".join(f"    {fmt_raw_col(col)}" for col in cols))
            lines.append("  ]")
            lines.append("}")
        lines.append(f"def {list_name} : List CholStdBlk := [{', '.join(names)}]")
        lines.append("")

    emit_plain("sos_plain_s3", sos_plain_s3)
    emit_std("sos_std_s3", sos_std_s3)
    emit_plain("sos_ulo", sos_ulo)
    emit_plain("sos_uhi", sos_uhi)

    lines.append(f"def res_slack_int : Poly3 := {fmt_raw_poly3(res_slack_p)}")
    lines.append("")
    for i in range(4):
        lines.append(f"def sig_{i} : List (List Int) := {fmt_cols_1d(sig[i])}")
    lines += [
        f"def res_y_int : List Int := {fmt_list_int(res_y)}",
        "",
        "def twoYH (h : List Int) : List Int :=",
        "  (h.zipIdx).foldl (fun acc ⟨c, d⟩ => padd acc (pscale (2 * c) (pmul [0, 1] (ppow [1, 0, -2] d)))) []",
        "",
        "def harmDegOk (blks : List CholHarmBlk) (M : Nat) : Bool :=",
        "  blks.all (fun blk => decide (blk.k ≤ M) &&",
        "    blk.cols.toList.all (fun col => col.all (fun p => decide (blk.k + p.1 ≤ M))))",
        "",
        "def plainDegOk (blk : CholPlainBlk) (dmp db : Nat) : Bool :=",
        "  blk.mp.all (fun x => decide (x.2.1 ≤ dmp ∧ x.2.2.1 ≤ dmp ∧ x.2.2.2 ≤ dmp)) &&",
        "  blk.basis.toList.all (fun p => p.all (fun x => decide (x.2.1 ≤ db ∧ x.2.2.1 ≤ db ∧ x.2.2.2 ≤ db)))",
        "",
        "def stdDegOk (blk : CholStdBlk) (dmp db : Nat) : Bool :=",
        "  blk.mp.all (fun x => decide (x.2.1 ≤ dmp ∧ x.2.2.1 ≤ dmp ∧ x.2.2.2 ≤ dmp)) &&",
        "  blk.e1.toList.all (fun p => p.all (fun x => decide (x.2.1 ≤ db ∧ x.2.2.1 ≤ db ∧ x.2.2.2 ≤ db))) &&",
        "  blk.e2.toList.all (fun p => p.all (fun x => decide (x.2.1 ≤ db ∧ x.2.2.1 ≤ db ∧ x.2.2.2 ≤ db)))",
        "",
        "def poly3DegOk (p : Poly3) (d : Nat) : Bool :=",
        "  p.all (fun x => decide (x.2.1 ≤ d ∧ x.2.2.1 ≤ d ∧ x.2.2.2 ≤ d))",
        "",
        "def checkKronAF : Bool :=",
        "  let eu := w_kron; let ev := w_kron * D_kron; let et := w_kron * D_kron * D_kron",
        "  let U : Int := ((Nat.shiftLeft 1 eu : Nat) : Int)",
        "  let V : Int := ((Nat.shiftLeft 1 ev : Nat) : Int)",
        "  let T : Int := ((Nat.shiftLeft 1 et : Nat) : Int)",
        "  let s111 := harmListKevShift 0 0 0 harmBlks",
        "  let gu := harmListKevShift 0 eu eu harmBlks + harmListKevShift eu 0 eu harmBlks + harmListKevShift eu eu 0 harmBlks",
        "  let gv := harmListKevShift 0 ev ev harmBlks + harmListKevShift ev 0 ev harmBlks + harmListKevShift ev ev 0 harmBlks",
        "  let gt := harmListKevShift 0 et et harmBlks + harmListKevShift et 0 et harmBlks + harmListKevShift et et 0 harmBlks",
        "  let lhs := 60 * (pevalZ H_int U + pevalZ H_int V + pevalZ H_int T)",
        "    - 4 * e_int - 20 * s111 - 60 * (gu + gv + gt)",
        "    - 480 * (harmListKevShift eu ev et harmBlks + harmListKevShift eu et ev harmBlks + harmListKevShift ev et eu harmBlks)",
        "  let rhs := sos_plain_s3.foldl (fun a b => a + cholPlainKevShift eu ev et b) 0",
        "    + sos_std_s3.foldl (fun a b => a + cholStdKev w_kron D_kron b) 0",
        "    + sos_ulo.foldl (fun a b => a + cholPlainKevShift eu ev et b + cholPlainKevShift ev eu et b + cholPlainKevShift et eu ev b) 0",
        "    + sos_uhi.foldl (fun a b => a + cholPlainKevShift eu ev et b + cholPlainKevShift ev eu et b + cholPlainKevShift et eu ev b) 0",
        "    + kev3Shift eu ev et res_slack_int",
        "  lhs == rhs",
        "",
        "def l1AF : Nat :=",
        "  60 * (l1List H_int + l1List H_int + l1List H_int)",
        "  + 4 * e_int.natAbs + 20 * (harmListKevShift 0 0 0 harmBlks).natAbs",
        "  + 60 * (3 * harmListL1 harmBlks + 3 * harmListL1 harmBlks + 3 * harmListL1 harmBlks)",
        "  + 480 * (3 * harmListL1 harmBlks)",
        "  + sos_plain_s3.foldl (fun a b => a + cholPlainL1 b) 0",
        "  + sos_std_s3.foldl (fun a b => a + cholStdL1 b) 0",
        "  + 3 * sos_ulo.foldl (fun a b => a + cholPlainL1 b) 0",
        "  + 3 * sos_uhi.foldl (fun a b => a + cholPlainL1 b) 0",
        "  + l1Poly3 res_slack_int",
        "",
        "theorem harm_deg_ok : harmDegOk harmBlks 5 = true := by decide +kernel",
        "theorem res_deg_ok : poly3DegOk res_slack_int 10 = true := by decide +kernel",
        "theorem sos_exact_deg_ok :",
        "    plainDegOk blk_SOS_1_triv 0 5 = true ∧ plainDegOk blk_SOS_1_sign 0 5 = true ∧",
        "    plainDegOk blk_SOS_detG_triv 2 3 = true ∧ plainDegOk blk_SOS_detG_sign 2 3 = true ∧",
        "    stdDegOk blk_SOS_1_std 0 5 = true ∧ stdDegOk blk_SOS_detG_std 2 3 = true ∧",
        "    plainDegOk blk_SOS_ulo_even 1 4 = true ∧ plainDegOk blk_SOS_ulo_odd 1 4 = true ∧",
        "    plainDegOk blk_SOS_uhi_even 1 4 = true ∧ plainDegOk blk_SOS_uhi_odd 1 4 = true := by decide +kernel",
        "theorem l1_ok : l1AF < 2 ^ w_kron := by decide +kernel",
        "theorem kron_ok : checkKronAF = true := by decide +kernel",
        "",
        "theorem minor_ok :",
        "    (padd (pscale 10 (padd (twoYH H_int) [-S2]))",
        "      (padd (pscale 10 (chol1DPoly sig_0))",
        "      (padd (pmul [0, 10] (chol1DPoly sig_1))",
        "      (padd (pmul [9, 0, -10] (chol1DPoly sig_2))",
        "      (padd (pmul [0, 9, 0, -10] (chol1DPoly sig_3))",
        "            (pneg res_y_int)))))).all (· == 0) = true := by decide +kernel",
        "",
        "theorem bound_ok :",
        "    E_gsd_hi_num * 2 * (10 * S2 + (l1List res_y_int : Int))",
        "      < E_gsd_hi_den * (20 * e_int - 5 * (l1Poly3 res_slack_int : Int)) := by decide +kernel",
        "",
        "end ThomsonN10.StageB.AntiForcingData",
        "",
    ]
    out_p = LEAN_STAGEB / "AntiForcingData.lean"
    out_p.write_text("\n".join(lines))
    print(f"  Wrote {out_p} ({out_p.stat().st_size / 1024:.1f} KB) in {time.time() - t0:.2f}s")


# ---------------------------------------------------------------------------
# PART 2: Export Global Cap ([-1, 1], M=10, K=10, deg 18) + 19 Slices + Bernstein L3
# ---------------------------------------------------------------------------

def export_global_cap(B: int = 80, D_kron: int = 20):
    t0 = time.time()
    print(f"\n=== Exporting CapCert*Data.lean ([-1, 1], M=10, K=10, B={B}, D={D_kron}) ===")
    cap_path = REPO / "certificates" / "n10-symcap-m1_M10K10.json"
    raw = json.loads(cap_path.read_text())
    a0 = Fraction(raw["a0"])
    M, K = int(raw["M"]), int(raw["K"])
    assert a0 == Fraction(-1) and M == 10 and K == 10
    model = SymCapModel(10, a0, M, K)

    S2 = 1 << (2 * B)
    rS2 = lambda q: int(round(q * S2))
    e_int = math.floor(Fraction(raw["e"]) * S2)
    H_int = [rS2(Fraction(x)) for x in raw["h"]]
    bj_map = {b["name"]: b for b in raw["blocks"]}
    spec_map = {b["name"]: b for b in model.blocks}

    harmBlks = []
    for k in range(K):
        cols_sp, _ = cholesky_cols_int(load_utri_matrix(bj_map[f"F_{k}"]), B)
        harmBlks.append((k, M - k, cols_sp))

    s_dict = harm_list_to_dict(model.Q, harmBlks)
    s111_int = sum(s_dict.values())
    assert s111_int == harm_list_kev_shift(0, 0, 0, harmBlks)
    g_int = eval_g_int_dict(s_dict)

    def mk_plain(name: str, mult: int, mp_scale: int, basis_scale: int):
        spec = spec_map[name]
        cols_sp, _ = cholesky_cols_int(load_utri_matrix(bj_map[name]), B)
        mp_p = scale_poly_to_int(spec["mp"], mp_scale)
        basis_p = [scale_poly_to_int(b, basis_scale) for b in spec["basis"]]
        return (name, mult, mp_p, basis_p, cols_sp)

    def mk_std(name: str, mp_mult: int, basis_scale: int):
        spec = spec_map[name]
        cols_sp, _ = cholesky_cols_int(load_utri_matrix(bj_map[name]), B)
        mp_p = scale_poly_to_int(spec["mp"], mp_mult)
        e1_p = [scale_poly_to_int(pair[0], basis_scale) for pair in spec["basis"]]
        e2_p = [scale_poly_to_int(pair[1], basis_scale) for pair in spec["basis"]]
        return (name, mp_p, e1_p, e2_p, cols_sp)

    # K_cap = 180 (a0 = -1 so u - a0 = u + 1 has mp_scale = 1!)
    sos_plain_s3 = [
        mk_plain("SOS_1_triv", 5, 1, 6),
        mk_plain("SOS_1_sign", 5, 1, 6),
        mk_plain("SOS_detG_triv", 5, 1, 6),
        mk_plain("SOS_detG_sign", 5, 1, 6),
    ]
    sos_std_s3 = [
        mk_std("SOS_1_std", 15, 2),
        mk_std("SOS_detG_std", 15, 2),
    ]
    sos_ulo = [
        mk_plain("SOS_ulo_even", 15, 1, 2),
        mk_plain("SOS_ulo_odd", 15, 1, 2),
    ]
    sos_uhi = [
        mk_plain("SOS_uhi_even", 15, 1, 2),
        mk_plain("SOS_uhi_odd", 15, 1, 2),
    ]

    slack_d: dict = {}
    for var in (0, 1, 2):
        slack_d = dict_add(slack_d, list_1d_to_dict(H_int, var), 60)
        slack_d = dict_add(slack_d, list_1d_to_dict(g_int, var), -60)
    slack_d = dict_add(slack_d, {(0, 0, 0): -4 * e_int - 20 * s111_int}, 1)
    slack_d = dict_add(slack_d, s_dict, -480)
    slack_d = dict_add(slack_d, dict_perm(s_dict, (0, 2, 1)), -480)
    slack_d = dict_add(slack_d, dict_perm(s_dict, (1, 2, 0)), -480)

    sos_d: dict = {}
    for _, mult, mp_p, bas, cols in sos_plain_s3:
        sos_d = dict_add(sos_d, plain_blk_to_dict(mult, mp_p, bas, cols))
    for _, mp_p, e1, e2, cols in sos_std_s3:
        sos_d = dict_add(sos_d, std_blk_to_dict(mp_p, e1, e2, cols))
    for _, mult, mp_p, bas, cols in sos_ulo + sos_uhi:
        bd = plain_blk_to_dict(mult, mp_p, bas, cols)
        sos_d = dict_add(sos_d, bd)
        sos_d = dict_add(sos_d, dict_perm(bd, (1, 0, 2)))
        sos_d = dict_add(sos_d, dict_perm(bd, (2, 0, 1)))
    res_slack_p = dict_to_poly3(dict_add(slack_d, sos_d, -1))

    # 1D minorant: b^2 = 1! (2y H(1 - 2y^2) - S^2) + sig_0 + y sig_1 + (1 - y^2) sig_2 + y(1 - y^2) sig_3 = res_y
    sig = [cholesky_cols_int(load_utri_matrix(bj_map[f"sig_{i}"]), B)[1] for i in range(4)]
    res_y = padd_1d(padd_1d(two_y_H_1m2y2(H_int), [-S2]),
            padd_1d(chol1d_poly(sig[0]),
            padd_1d(pmul_1d([0, 1], chol1d_poly(sig[1])),
            padd_1d(pmul_1d([1, 0, -1], chol1d_poly(sig[2])),
                    pmul_1d([0, 1, 0, -1], chol1d_poly(sig[3]))))))
    while res_y and res_y[-1] == 0:
        res_y.pop()

    l1_l = lambda lst: sum(abs(x) for x in lst)
    l1_p3 = lambda p: sum(abs(c) for c, _, _, _ in p)
    l1_h = harm_list_l1(harmBlks)
    L1_cap = (3 * 60 * l1_l(H_int) + 4 * abs(e_int) + 20 * abs(s111_int)
              + 3 * 60 * 3 * l1_h + 480 * 3 * l1_h
              + sum(chol_plain_l1(m, mp_p, b, c) for _, m, mp_p, b, c in sos_plain_s3)
              + sum(chol_std_l1(mp_p, e1, e2, c) for _, mp_p, e1, e2, c in sos_std_s3)
              + 3 * sum(chol_plain_l1(m, mp_p, b, c) for _, m, mp_p, b, c in sos_ulo + sos_uhi)
              + l1_p3(res_slack_p))
    # Also compute exact l1CapFast (matching Lean's fast L1 bound) to pick w_cap safely!
    def plain_l1_fast(Bmax: int, mult: int, mp_p: list, cols: list) -> int:
        ss = sum((sum(abs(c) for _, c in col) * Bmax) ** 2 for col in cols)
        return mult * sum(abs(c) for c, _, _, _ in mp_p) * ss

    def std_l1_fast(B1: int, B2: int, mp_p: list, cols: list) -> int:
        ss = 0
        for col in cols:
            s = sum(abs(c) for _, c in col)
            ss += (s * B1) ** 2 + 3 * (s * B2) ** 2
        return sum(abs(c) for c, _, _, _ in mp_p) * ss

    L1_cap_fast = (3 * 60 * l1_l(H_int) + 4 * abs(e_int) + 20 * abs(s111_int)
                   + 3 * 60 * 3 * l1_h + 480 * 3 * l1_h
                   + sum(plain_l1_fast(6, m, mp_p, c) for _, m, mp_p, _, c in sos_plain_s3)
                   + sum(std_l1_fast(8, 4, mp_p, c) for _, mp_p, _, _, c in sos_std_s3)
                   + 3 * sum(plain_l1_fast(2, m, mp_p, c) for _, m, mp_p, _, c in sos_ulo + sos_uhi)
                   + l1_p3(res_slack_p))
    w_cap = L1_cap_fast.bit_length() + 4

    # Pre-verify 3D Kronecker identity == 0!
    eu, ev, et = w_cap, w_cap * D_kron, w_cap * D_kron * D_kron
    U, V, T = 1 << eu, 1 << ev, 1 << et
    gu = harm_list_kev_shift(0, eu, eu, harmBlks) + harm_list_kev_shift(eu, 0, eu, harmBlks) + harm_list_kev_shift(eu, eu, 0, harmBlks)
    gv = harm_list_kev_shift(0, ev, ev, harmBlks) + harm_list_kev_shift(ev, 0, ev, harmBlks) + harm_list_kev_shift(ev, ev, 0, harmBlks)
    gt = harm_list_kev_shift(0, et, et, harmBlks) + harm_list_kev_shift(et, 0, et, harmBlks) + harm_list_kev_shift(et, et, 0, harmBlks)
    lhs = (60 * (pevalZ(H_int, U) + pevalZ(H_int, V) + pevalZ(H_int, T))
           - 4 * e_int - 20 * s111_int - 60 * (gu + gv + gt)
           - 480 * (harm_list_kev_shift(eu, ev, et, harmBlks)
                    + harm_list_kev_shift(eu, et, ev, harmBlks)
                    + harm_list_kev_shift(ev, et, eu, harmBlks)))
    rhs = (sum(chol_plain_kev_shift(eu, ev, et, m, mp_p, b, c) for _, m, mp_p, b, c in sos_plain_s3)
           + sum(chol_std_kev(w_cap, D_kron, mp_p, e1, e2, c) for _, mp_p, e1, e2, c in sos_std_s3)
           + sum(chol_plain_kev_shift(eu, ev, et, m, mp_p, b, c)
                 + chol_plain_kev_shift(ev, eu, et, m, mp_p, b, c)
                 + chol_plain_kev_shift(et, eu, ev, m, mp_p, b, c)
                 for _, m, mp_p, b, c in sos_ulo + sos_uhi)
           + kev3_shift(eu, ev, et, res_slack_p))
    assert lhs == rhs, "GLOBAL CAP KRONECKER CHECK FAILED!"

    r1_l1 = l1_p3(res_slack_p)
    r2_l1 = l1_l(res_y)
    R1 = Fraction(r1_l1, 180 * S2)
    R2 = Fraction(r2_l1, S2)
    e_frac = Fraction(e_int, S2)
    Delta_cap = (1 + R2) * E_GSD_HI - (e_frac - 45 * R1)
    rhs_y_bound = 2 * Delta_cap - R2
    eps_y_num = 1
    eps_y_den = 2 * (10 ** 15)  # 5e-16
    eps_y = Fraction(eps_y_num, eps_y_den)
    assert rhs_y_bound < eps_y, f"2*Delta_cap-R2={float(rhs_y_bound):.3e} >= eps_y={float(eps_y):.3e}"
    print(f"  [OK] Pre-verified GLOBAL CAP Kron == 0 (w={w_cap}, D={D_kron})")
    print(f"       R1={float(R1):.2e}, R2={float(R2):.2e}, 2*Delta_cap-R2={float(rhs_y_bound):.3e} < eps_y={float(eps_y):.3e}")

    # Exact integer check for 2*Delta_cap - R2 < 5 / 10^16:
    # 4 * E_num * S2 + 2 * (2*E_num - E_den) * r2_l1 - 4 * e_int * E_den + r1_l1 * E_den < 10 * S2
    assert E_GSD_HI_DEN % eps_y_den == 0
    eps_in_E_den = E_GSD_HI_DEN // eps_y_den  # = 5
    lhs_eps = (4 * E_GSD_HI_NUM * S2 + 2 * (2 * E_GSD_HI_NUM - E_GSD_HI_DEN) * r2_l1
               - 4 * e_int * E_GSD_HI_DEN + r1_l1 * E_GSD_HI_DEN)
    rhs_eps = 2 * S2 * eps_in_E_den
    assert lhs_eps < rhs_eps
    print(f"  [OK] Exact integer eps_y gap margin ratio: {rhs_eps / lhs_eps:.2f}x")

    # Build Peps(y) = K_bern * S2 * ((1 - eps_y) - 2y * H(1 - 2y^2))
    # eps_y_den = 2 * 10^15 = 2^16 * 5^15; 2^16 divides S2 (= 2^160)
    assert S2 % (1 << 16) == 0
    K_bern = 5 ** 15
    const_peps = K_bern * S2 - (S2 >> 16)
    Peps = padd_1d([const_peps], pscale_1d(-K_bern, two_y_H_1m2y2(H_int)))
    assert Fraction(const_peps, K_bern * S2) == 1 - eps_y

    # Exact rational nu containers & 7 y-tubes:
    # Tube 0: t in [-1, -1 + 10^-7] => y in [yTubeLo_0, 1] with 1 - 2*yTubeLo_0^2 <= -1 + 10^-7
    # Tubes 1..6: t in [nu_k - 1/20000, nu_k + 1/20000] => y in [yTubeLo_k, yTubeHi_k]
    nu_cont = compute_nu_containers()
    rho_0 = Fraction(1, 10**7)
    rho_int = Fraction(1, 20000)

    # Tube 0 endpoint (denominator 10^8):
    D0 = 10**8
    y0_n = math.ceil(math.sqrt(1 - float(rho_0) / 2) * D0)
    while 1 - 2 * Fraction(y0_n, D0) ** 2 > -1 + rho_0:
        y0_n += 1
    yTubeLo_0 = Fraction(y0_n, D0)
    assert 1 - 2 * yTubeLo_0 ** 2 <= -1 + rho_0 and yTubeLo_0 < 1
    print(f"  Tube 0: y in [{yTubeLo_0}, 1]  (t in [-1, {float(1-2*yTubeLo_0**2):+.10f}])")

    y_tubes = [(yTubeLo_0, Fraction(1, 1))]
    D_end = 100000
    for k in range(1, 7):
        nulo, nuhi = nu_cont[k]
        t_max = nulo + rho_int
        t_min = nuhi - rho_int
        ylo_n = math.ceil(math.sqrt(float((1 - t_max) / 2)) * D_end)
        while 1 - 2 * Fraction(ylo_n, D_end) ** 2 > t_max:
            ylo_n += 1
        yhi_n = math.floor(math.sqrt(float((1 - t_min) / 2)) * D_end)
        while 1 - 2 * Fraction(yhi_n, D_end) ** 2 < t_min:
            yhi_n -= 1
        ylo, yhi = Fraction(ylo_n, D_end), Fraction(yhi_n, D_end)
        assert ylo < yhi
        assert 1 - 2 * ylo ** 2 <= nulo + rho_int
        assert nuhi - rho_int <= 1 - 2 * yhi ** 2
        y_tubes.append((ylo, yhi))
        print(f"  Tube {k}: y in [{ylo}, {yhi}]  (t in [{float(1-2*yhi**2):+.6f}, {float(1-2*ylo**2):+.6f}])")

    # 7 complement segments in [0, 1] (since y_tubes[6] < ... < y_tubes[1] < y_tubes[0] = [y0_lo, 1]):
    segs = [
        (Fraction(0, 1), y_tubes[6][0]),
        (y_tubes[6][1], y_tubes[5][0]),
        (y_tubes[5][1], y_tubes[4][0]),
        (y_tubes[4][1], y_tubes[3][0]),
        (y_tubes[3][1], y_tubes[2][0]),
        (y_tubes[2][1], y_tubes[1][0]),
        (y_tubes[1][1], y_tubes[0][0]),
    ]
    bpieces = []
    for idx, (u, w) in enumerate(segs):
        assert u < w, f"Segment {idx} empty: {u} >= {w}"
        bp = build_bernstein_piece(Peps, u.numerator, u.denominator, w.numerator, w.denominator, max_elev=250)
        bpieces.append(bp)
        print(f"  [OK] BPiece {idx} on [{u}, {w}]: deg={len(bp['beta'])-1} (elev={bp['elev']}), Lam_bits={bp['Lam'].bit_length()}")

    # ---- File 1: CapCertHarmData.lean ----
    harm_lines = [
        "import ThomsonN10.StageB.PolyKronCore",
        "",
        "/-!",
        "# Thomson N = 10 Stage B — Global Cap Certificate Harmonic & 1D Minorant Data (`[-1, 1]`, `M=10, K=10`)",
        "",
        "Auto-generated by `numerics/bounds/export_lean_stage_b.py` from",
        "`certificates/n10-symcap-m1_M10K10.json`.",
        "-/",
        "",
        "set_option maxHeartbeats 8000000",
        "set_option maxRecDepth 200000",
        "",
        "namespace ThomsonN10.StageB.CapCertHarmData",
        "",
        "open ThomsonN10.StageB.PolyKron",
        "",
        f"def B_bits : Nat := {B}",
        f"def S2 : Int := {S2}",
        f"def D_kron : Nat := {D_kron}",
        f"def w_kron : Nat := {w_cap}",
        "",
        f"def E_gsd_hi_num : Int := {E_GSD_HI_NUM}",
        f"def E_gsd_hi_den : Int := {E_GSD_HI_DEN}",
        f"def eps_y_num : Int := {eps_y_num}",
        f"def eps_y_den : Int := {eps_y_den}",
        f"def K_bern : Int := {K_bern}",
        "",
        f"def e_int : Int := {e_int}",
        f"def H_int : List Int := {fmt_list_int(H_int)}",
        "",
        "def harmBlks : List CholHarmBlk := [",
        "  " + ",\n  ".join(fmt_harm_blk(k, m, c) for k, m, c in harmBlks),
        "]",
        "",
    ]
    for i in range(4):
        harm_lines.append(f"def sig_{i} : List (List Int) := {fmt_cols_1d(sig[i])}")
    harm_lines += [
        "",
        f"def res_y_int : List Int := {fmt_list_int(res_y)}",
        "",
        "def twoYH (h : List Int) : List Int :=",
        "  (h.zipIdx).foldl (fun acc ⟨c, d⟩ => padd acc (pscale (2 * c) (pmul [0, 1] (ppow [1, 0, -2] d)))) []",
        "",
        "def harmDegOk (blks : List CholHarmBlk) (M : Nat) : Bool :=",
        "  blks.all (fun blk => decide (blk.k ≤ M) &&",
        "    blk.cols.toList.all (fun col => col.all (fun p => decide (blk.k + p.1 ≤ M))))",
        "",
        "theorem harm_deg_ok : harmDegOk harmBlks 9 = true := by decide +kernel",
        "",
        "theorem minor_ok :",
        "    (padd (padd (twoYH H_int) [-S2])",
        "      (padd (chol1DPoly sig_0)",
        "      (padd (pmul [0, 1] (chol1DPoly sig_1))",
        "      (padd (pmul [1, 0, -1] (chol1DPoly sig_2))",
        "      (padd (pmul [0, 1, 0, -1] (chol1DPoly sig_3))",
        "            (pneg res_y_int)))))).all (· == 0) = true := by decide +kernel",
        "",
        "end ThomsonN10.StageB.CapCertHarmData",
        "",
    ]
    p_harm = LEAN_STAGEB / "CapCertHarmData.lean"
    p_harm.write_text("\n".join(harm_lines))
    print(f"  Wrote {p_harm} ({p_harm.stat().st_size / 1024:.1f} KB)")

    # ---- File 2: CapCertSosData.lean ----
    sos_lines = [
        "import ThomsonN10.StageB.CapCertHarmData",
        "",
        "/-!",
        "# Thomson N = 10 Stage B — Global Cap Certificate 3D SOS Data & 2D-Kronecker Setup (`M=10, K=10`)",
        "",
        "Auto-generated by `numerics/bounds/export_lean_stage_b.py`.",
        "-/",
        "",
        "set_option maxHeartbeats 16000000",
        "set_option maxRecDepth 200000",
        "",
        "namespace ThomsonN10.StageB.CapCertSosData",
        "",
        "open ThomsonN10.StageB.PolyKron",
        "open ThomsonN10.StageB.PolyKronFast",
        "open ThomsonN10.StageB.CapCertHarmData",
        "",
    ]

    def emit_plain_sos(list_name: str, items: list):
        names = []
        for name, mult, mp_p, bas, cols in items:
            vname = f"blk_{name}"
            names.append(vname)
            cnames = []
            for ci, col in enumerate(cols):
                cn = f"{vname}_c{ci}"
                cnames.append(cn)
                sos_lines.append(f"private def {cn} : List (Nat × Int) := {fmt_raw_col(col)}")
            sos_lines.append(f"def {vname} : CholPlainBlk := {{")
            sos_lines.append(f"  mult := {mult},")
            sos_lines.append(f"  mp := {fmt_raw_poly3(mp_p)},")
            sos_lines.append("  basis := #[")
            sos_lines.append(",\n".join(f"    {fmt_raw_poly3(b)}" for b in bas))
            sos_lines.append("  ],")
            sos_lines.append(f"  cols := #[{', '.join(cnames)}]")
            sos_lines.append("}")
            sos_lines.append("")
        sos_lines.append(f"def {list_name} : List CholPlainBlk := [{', '.join(names)}]")
        sos_lines.append("")

    def emit_std_sos(list_name: str, items: list):
        names = []
        for name, mp_p, e1, e2, cols in items:
            vname = f"blk_{name}"
            names.append(vname)
            cnames = []
            for ci, col in enumerate(cols):
                cn = f"{vname}_c{ci}"
                cnames.append(cn)
                sos_lines.append(f"private def {cn} : List (Nat × Int) := {fmt_raw_col(col)}")
            sos_lines.append(f"def {vname} : CholStdBlk := {{")
            sos_lines.append(f"  mp := {fmt_raw_poly3(mp_p)},")
            sos_lines.append("  e1 := #[")
            sos_lines.append(",\n".join(f"    {fmt_raw_poly3(b)}" for b in e1))
            sos_lines.append("  ],")
            sos_lines.append("  e2 := #[")
            sos_lines.append(",\n".join(f"    {fmt_raw_poly3(b)}" for b in e2))
            sos_lines.append("  ],")
            sos_lines.append(f"  cols := #[{', '.join(cnames)}]")
            sos_lines.append("}")
            sos_lines.append("")
        sos_lines.append(f"def {list_name} : List CholStdBlk := [{', '.join(names)}]")
        sos_lines.append("")

    emit_plain_sos("sos_plain_s3", sos_plain_s3)
    emit_std_sos("sos_std_s3", sos_std_s3)
    emit_plain_sos("sos_ulo", sos_ulo)
    emit_plain_sos("sos_uhi", sos_uhi)

    chunk_sz = 100
    ch_names = []
    for ci in range(0, len(res_slack_p), chunk_sz):
        cn = f"res_slack_ch{ci // chunk_sz}"
        ch_names.append(cn)
        sos_lines.append(f"private def {cn} : Poly3 := {fmt_raw_poly3(res_slack_p[ci:ci + chunk_sz])}")
    sos_lines.append(f"def res_slack_int : Poly3 := {' ++ '.join(ch_names)}")
    sos_lines += [
        "",
        "def D2_kron : Nat := 19",
        "",
        "def wForT (T : Int) : Nat :=",
        "  match T.natAbs with",
        f"  | 0 | 1 => {w_cap}",
        f"  | 2 => {w_cap + 18}",
        f"  | 3 => {w_cap + 29}",
        f"  | 4 => {w_cap + 36}",
        f"  | 5 => {w_cap + 42}",
        f"  | 6 => {w_cap + 47}",
        f"  | 7 => {w_cap + 51}",
        f"  | 8 => {w_cap + 54}",
        f"  | _ => {w_cap + 58}",
        "",
        "def checkKronCapAtT (w : Nat) (T : Int) : Bool :=",
        "  let eu := w; let ev := w * D2_kron",
        "  let U : Int := ((Nat.shiftLeft 1 eu : Nat) : Int)",
        "  let V : Int := ((Nat.shiftLeft 1 ev : Nat) : Int)",
        "  let s111 := harmListKevShift 0 0 0 harmBlks",
        "  let gu := harmListKevShift 0 eu eu harmBlks + harmListKevShift eu 0 eu harmBlks + harmListKevShift eu eu 0 harmBlks",
        "  let gv := harmListKevShift 0 ev ev harmBlks + harmListKevShift ev 0 ev harmBlks + harmListKevShift ev ev 0 harmBlks",
        "  let gt := harmListEvZ 1 T T harmBlks + harmListEvZ T 1 T harmBlks + harmListEvZ T T 1 harmBlks",
        "  let lhs := 60 * (pevalZ H_int U + pevalZ H_int V + pevalZ H_int T)",
        "    - 4 * e_int - 20 * s111 - 60 * (gu + gv + gt)",
        "    - 480 * (harmListKev2T eu ev T harmBlks + harmListKev2T_utv eu ev T harmBlks + harmListKev2T_utv ev eu T harmBlks)",
        "  let rhs := sos_plain_s3.foldl (fun a b => a + cholPlainKev2T eu ev T b) 0",
        "    + sos_std_s3.foldl (fun a b => a + cholStdKev2T eu ev T b) 0",
        "    + sos_ulo.foldl (fun a b => a + cholPlainKev2T eu ev T b + cholPlainKev2T ev eu T b + cholPlainKev2T_tuv eu ev T b) 0",
        "    + sos_uhi.foldl (fun a b => a + cholPlainKev2T eu ev T b + cholPlainKev2T ev eu T b + cholPlainKev2T_tuv eu ev T b) 0",
        "    + kev2T eu ev T res_slack_int",
        "  lhs == rhs",
        "",
        "def l1CapFast : Nat :=",
        "  60 * (l1List H_int + l1List H_int + l1List H_int)",
        "  + 4 * e_int.natAbs + 20 * (harmListKevShift 0 0 0 harmBlks).natAbs",
        "  + 60 * (3 * harmListL1 harmBlks + 3 * harmListL1 harmBlks + 3 * harmListL1 harmBlks)",
        "  + 480 * (3 * harmListL1 harmBlks)",
        "  + sos_plain_s3.foldl (fun a b => a + cholPlainL1Fast 6 b) 0",
        "  + sos_std_s3.foldl (fun a b => a + cholStdL1Fast 8 4 b) 0",
        "  + 3 * sos_ulo.foldl (fun a b => a + cholPlainL1Fast 2 b) 0",
        "  + 3 * sos_uhi.foldl (fun a b => a + cholPlainL1Fast 2 b) 0",
        "  + l1Poly3 res_slack_int",
        "",
        "def plainDegOk (blk : CholPlainBlk) (dmp db : Nat) : Bool :=",
        "  blk.mp.all (fun x => decide (x.2.1 ≤ dmp ∧ x.2.2.1 ≤ dmp ∧ x.2.2.2 ≤ dmp)) &&",
        "  blk.basis.toList.all (fun p => p.all (fun x => decide (x.2.1 ≤ db ∧ x.2.2.1 ≤ db ∧ x.2.2.2 ≤ db)))",
        "",
        "def stdDegOk (blk : CholStdBlk) (dmp db : Nat) : Bool :=",
        "  blk.mp.all (fun x => decide (x.2.1 ≤ dmp ∧ x.2.2.1 ≤ dmp ∧ x.2.2.2 ≤ dmp)) &&",
        "  blk.e1.toList.all (fun p => p.all (fun x => decide (x.2.1 ≤ db ∧ x.2.2.1 ≤ db ∧ x.2.2.2 ≤ db))) &&",
        "  blk.e2.toList.all (fun p => p.all (fun x => decide (x.2.1 ≤ db ∧ x.2.2.1 ≤ db ∧ x.2.2.2 ≤ db)))",
        "",
        "def poly3DegOk (p : Poly3) (d : Nat) : Bool :=",
        "  p.all (fun x => decide (x.2.1 ≤ d ∧ x.2.2.1 ≤ d ∧ x.2.2.2 ≤ d))",
        "",
        "theorem l1_fast_ok : l1CapFast < 2 ^ w_kron := by decide +kernel",
        "theorem basis_l1_ok :",
        "    sos_plain_s3.all (fun b => b.basis.toList.all (fun p => decide (l1Poly3 p ≤ 6))) = true ∧",
        "    sos_std_s3.all (fun b => b.e1.toList.all (fun p => decide (l1Poly3 p ≤ 8)) &&",
        "                             b.e2.toList.all (fun p => decide (l1Poly3 p ≤ 4))) = true ∧",
        "    sos_ulo.all (fun b => b.basis.toList.all (fun p => decide (l1Poly3 p ≤ 2))) = true ∧",
        "    sos_uhi.all (fun b => b.basis.toList.all (fun p => decide (l1Poly3 p ≤ 2))) = true := by decide +kernel",
        "theorem res_deg_ok : poly3DegOk res_slack_int 18 = true := by decide +kernel",
        "",
        "theorem basis_len_ok :",
        "    sos_plain_s3.all (fun b => decide (b.basis.size ≤ 256)) = true ∧",
        "    sos_std_s3.all (fun b => decide (b.e1.size ≤ 256 ∧ b.e2.size ≤ 256)) = true ∧",
        "    sos_ulo.all (fun b => decide (b.basis.size ≤ 256)) = true ∧",
        "    sos_uhi.all (fun b => decide (b.basis.size ≤ 256)) = true := by decide +kernel",
        "",
        "theorem l1_slices_ok :",
        "    ∀ T ∈ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int),",
        "      l1CapFast * (max 1 T.natAbs) ^ 18 < 2 ^ (wForT T) := by",
        f"  have h1 : l1CapFast < 2 ^ {w_cap} := l1_fast_ok",
        "  have h2 : ∀ T ∈ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int),",
        f"      2 ^ {w_cap} * (max 1 T.natAbs) ^ 18 ≤ 2 ^ (wForT T) := by decide",
        "  intro T hT",
        "  have hm : 0 < (max 1 T.natAbs) ^ 18 := Nat.pow_pos (by omega)",
        "  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hm) (h2 T hT)",
        "",
        "theorem sos_exact_deg_ok :",
        "    plainDegOk blk_SOS_1_triv 0 9 = true ∧ plainDegOk blk_SOS_1_sign 0 9 = true ∧",
        "    plainDegOk blk_SOS_detG_triv 2 7 = true ∧ plainDegOk blk_SOS_detG_sign 2 7 = true ∧",
        "    stdDegOk blk_SOS_1_std 0 9 = true ∧ stdDegOk blk_SOS_detG_std 2 7 = true ∧",
        "    plainDegOk blk_SOS_ulo_even 1 8 = true ∧ plainDegOk blk_SOS_ulo_odd 1 8 = true ∧",
        "    plainDegOk blk_SOS_uhi_even 1 8 = true ∧ plainDegOk blk_SOS_uhi_odd 1 8 = true := by",
        "  decide +kernel",
        "",
        "theorem eps_gap_ok :",
        "    4 * E_gsd_hi_num * S2 + 2 * (2 * E_gsd_hi_num - E_gsd_hi_den) * (l1List res_y_int : Int)",
        "      - 4 * e_int * E_gsd_hi_den + (l1Poly3 res_slack_int : Int) * E_gsd_hi_den",
        f"    < 2 * S2 * {eps_in_E_den} := by decide +kernel",
        "",
        "end ThomsonN10.StageB.CapCertSosData",
        "",
    ]
    p_sos = LEAN_STAGEB / "CapCertSosData.lean"
    p_sos.write_text("\n".join(sos_lines))
    print(f"  Wrote {p_sos} ({p_sos.stat().st_size / 1024:.1f} KB)")

    # ---- 19 Parallel 2D-Kronecker Slice Modules (T = -9..9) ----
    for T in range(-9, 10):
        tag = f"M{-T}" if T < 0 else str(T)
        ttag = f"m{-T}" if T < 0 else str(T)
        tlit = f"({T} : Int)" if T < 0 else str(T)
        slice_src = "\n".join([
            "import ThomsonN10.StageB.CapCertSosData",
            "",
            "set_option maxHeartbeats 16000000",
            "set_option maxRecDepth 200000",
            "",
            f"namespace ThomsonN10.StageB.CapCertSosSlice{tag}",
            "",
            "open ThomsonN10.StageB.CapCertSosData",
            "",
            f"theorem kron_t_{ttag} : checkKronCapAtT (wForT {tlit}) {tlit} = true := by decide +kernel",
            "",
            f"end ThomsonN10.StageB.CapCertSosSlice{tag}",
            "",
        ])
        (LEAN_STAGEB / f"CapCertSosSlice{tag}.lean").write_text(slice_src)
    print("  Wrote 19 parallel CapCertSosSlice{M9..9}.lean modules")

    # ---- File 3: CapCertBernData.lean (Mathlib-free; rational containers live in CapCert.lean) ----
    bern_lines = [
        "import ThomsonN10.StageB.CapCertHarmData",
        "",
        "/-!",
        "# Thomson N = 10 Stage B — Global Cap Certificate L3 7-Piece Bernstein Tube Forcing Data",
        "",
        "Certifies `Peps(y) = K_bern * S2 * ((1 - eps_y) - 2y * H(1 - 2y^2)) ≥ 0` on the",
        "7 complement intervals of `[0, 1] \\ ⋃_{k=0..6} [yTubeLo_k, yTubeHi_k]`.",
        "-/",
        "",
        "set_option maxHeartbeats 16000000",
        "set_option maxRecDepth 200000",
        "",
        "namespace ThomsonN10.StageB.CapCertBernData",
        "",
        "open ThomsonN10.StageB.PolyKron",
        "open ThomsonN10.StageB.CapCertHarmData",
        "",
        f"def const_peps : Int := {const_peps}",
        f"def Peps : List Int := {fmt_list_int(Peps)}",
        "",
        "theorem Peps_def_ok :",
        "    (padd Peps (pneg (padd [const_peps] (pscale (-K_bern) (twoYH H_int))))).all (· == 0) = true := by",
        "  decide +kernel",
        "",
        "theorem const_peps_ok : const_peps * eps_y_den = K_bern * S2 * (eps_y_den - eps_y_num) := by",
        "  decide +kernel",
        "",
    ]
    for idx, bp in enumerate(bpieces):
        beta_str = "[" + ", ".join(str(x) for x in bp["beta"]) + "]"
        bern_lines += [
            f"def bp{idx} : BPiece := {{",
            f"  u1 := {bp['u1']}, u2 := {bp['u2']},",
            f"  w1 := {bp['w1']}, w2 := {bp['w2']},",
            f"  Lam := {bp['Lam']},",
            f"  β := {beta_str}",
            "}",
            f"theorem bp{idx}_ok : bp{idx}.check Peps = true := by decide +kernel",
            "",
        ]
    bern_lines += [
        "end ThomsonN10.StageB.CapCertBernData",
        "",
    ]
    p_bern = LEAN_STAGEB / "CapCertBernData.lean"
    p_bern.write_text("\n".join(bern_lines))
    print(f"  Wrote {p_bern} ({p_bern.stat().st_size / 1024:.1f} KB) in {time.time() - t0:.2f}s")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", choices=["anti", "cap", "all"], default="all")
    ap.add_argument("--B-anti", type=int, default=36)
    ap.add_argument("--B-cap", type=int, default=80)
    args = ap.parse_args()
    if args.only in ("anti", "all"):
        export_antiforcing(B=args.B_anti, D_kron=12)
    if args.only in ("cap", "all"):
        export_global_cap(B=args.B_cap, D_kron=20)
    print("\nALL STAGE B DATA EXPORTS & PRE-VERIFICATIONS SUCCEEDED!")


if __name__ == "__main__":
    main()
