#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""stage_a_closure.py — Independent 50-dps Stage A Closure Verifier for Thomson N=10.

Verifies the complete, zero-gap mathematical proof of global optimality and uniqueness
up to O(3) x S_10 of the D_{4d} gyroelongated square bipyramid gyroSqDip(z*) for Thomson N=10
using the 2-certificate untyped S_3 architecture (matching Stage B Lean 4 1-to-1):

  Chain:
    - Exact 50-dps interval isolation of z* (dE/dz = 0) and E(gyroSqDip(z*)) <= E_gsd_hi
    - Cert 1 (Global [-1, 1], M=10, K=10, untyped S_3): zero-gap lower bound E(x) >= E* - 8.59e-19
              with ZERO spurious contacts (exact 7 levels of gyroSqDip(z*))
    - Cert 2 (Antipodal forcing [-4/5, 1], M=6, K=6, untyped S_3): excludes m >= -4/5 by > +9.65e-3,
              forcing at least one near-antipodal pair (color 0)
    - L3: 50-dps interval 1D coercivity on H(t) forcing every pair into the 7 tubes
          ([-1, -1 + 1e-7] and nu_k(z*) +- 5e-5 for k = 1..6)
    - L4: 50-dps interval Gram det3/det4 elementary rigidity (zero DFS!) proving the 7-color
          pattern is uniquely isomorphic to gyroSqDip(z*) up to S_10
    - L5: 50-dps interval explicit Gram-Schmidt O(3) alignment into ||Y - P||_F <= 1/500
    - L6: 50-dps interval 30x30 penalized Bregman-Young Hessian coercivity on ||Y - P||_F <= 1/500
    - 8/8 negative tamper controls (NC1..NC8)

Usage:
  python3 numerics/bounds/stage_a_closure.py
"""
from __future__ import annotations

import hashlib
import json
import math
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

from mpmath import iv, mp

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
CERTS = REPO / "certificates"
RESULTS = HERE / "results"
OUT_JSON = RESULTS / "stage_a_closure.json"

sys.path.insert(0, str(HERE))
from exact_utils import code_version, is_positive_definite  # noqa: E402

mp.dps = 60
iv.dps = 50

GLOBAL_CERT = CERTS / "n10-symcap-m1_M10K10.json"
ANTIPODAL_CERT = CERTS / "n10-symcap-m4o5_M6K6.json"

Z_LO = Fraction(422687424043986066, 10**18)
Z_HI = Fraction(422687424043986067, 10**18)
E_GSD_HI = Fraction(327169494601475882, 10**16)  # E* + 4.544e-17

RHO_0 = Fraction(1, 10**7)
RHO_INT = Fraction(1, 20000)   # 5e-5
R_BALL = Fraction(1, 500)


def _require(cond: bool, msg: str) -> None:
    """Unconditional verification check (never stripped under python3 -O / PYTHONOPTIMIZE)."""
    if not cond:
        raise ValueError(msg)


def rel_path_str(p: Path) -> str:
    try:
        return p.resolve().relative_to(REPO.resolve()).as_posix()
    except ValueError:
        return p.name


def iv_lo(x) -> mp.mpf:
    return mp.make_mpf(x._mpi_[0])


def iv_hi(x) -> mp.mpf:
    return mp.make_mpf(x._mpi_[1])


def mpf_to_frac(x: mp.mpf) -> Fraction:
    """Exact conversion of a finite binary mpmath.mpf to a Python Fraction."""
    if not mp.isfinite(x):
        raise ValueError(f"Non-finite mpf cannot be converted to Fraction: {x!r}")
    sign, man, exp, _ = x._mpf_
    if man == 0:
        return Fraction(0)
    val = Fraction(man) * (Fraction(1 << exp) if exp >= 0 else Fraction(1, 1 << (-exp)))
    return -val if sign else val


def frac_to_iv(q: Fraction):
    return iv.mpf(int(q.numerator)) / iv.mpf(int(q.denominator))


def dot3_iv(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def det3_iv(a, b, c):
    return 1 + 2 * a * b * c - a * a - b * b - c * c


def det4_iv(g01, g02, g03, g12, g13, g23):
    return (
        1 - (g01 * g01 + g02 * g02 + g03 * g03 + g12 * g12 + g13 * g13 + g23 * g23)
        + 2 * (g01 * g02 * g12 + g01 * g03 * g13 + g02 * g03 * g23 + g12 * g13 * g23)
        + ((g01 * g23) ** 2 + (g02 * g13) ** 2 + (g03 * g12) ** 2)
        - 2 * (g01 * g02 * g13 * g23 + g01 * g03 * g12 * g23 + g02 * g03 * g12 * g13)
    )


def E_family_iv(z):
    sq2 = iv.sqrt(2)
    r2 = 1 - z * z
    return (
        2 * (2 * sq2 + 1) / iv.sqrt(r2)
        + 8 / iv.sqrt(r2 * (2 - sq2) + 4 * z * z)
        + 8 / iv.sqrt(r2 * (2 + sq2) + 4 * z * z)
        + 8 / iv.sqrt(2 - 2 * z)
        + 8 / iv.sqrt(2 + 2 * z)
        + frac_to_iv(Fraction(1, 2))
    )


def dE_family_iv(z):
    sq2 = iv.sqrt(2)
    r2 = 1 - z * z
    a1 = r2 * (2 - sq2) + 4 * z * z
    a2 = r2 * (2 + sq2) + 4 * z * z
    return (
        2 * (2 * sq2 + 1) * z / (r2 * iv.sqrt(r2))
        - 8 * (2 + sq2) * z / (a1 * iv.sqrt(a1))
        - 8 * (2 - sq2) * z / (a2 * iv.sqrt(a2))
        + 8 / ((2 - 2 * z) * iv.sqrt(2 - 2 * z))
        - 8 / ((2 + 2 * z) * iv.sqrt(2 + 2 * z))
    )


def gsd_levels_iv(z_iv):
    sq2 = iv.sqrt(2)
    r2 = 1 - z_iv * z_iv
    return [
        iv.mpf(-1),                    # 0: PP (x1)
        -r2 * sq2 / 2 - z_iv * z_iv,   # 1: RR_cross_far (x8)
        2 * z_iv * z_iv - 1,           # 2: RR_sq_diag (x4)
        -z_iv,                         # 3: PR_far (x8)
        z_iv * z_iv,                   # 4: RR_sq_side (x8)
        r2 * sq2 / 2 - z_iv * z_iv,    # 5: RR_cross_near (x8)
        z_iv,                          # 6: PR_near (x8)
    ]


def verify_z_star() -> tuple:
    z_lo_iv = frac_to_iv(Z_LO)
    z_hi_iv = frac_to_iv(Z_HI)
    d_lo = dE_family_iv(z_lo_iv)
    d_hi = dE_family_iv(z_hi_iv)
    _require(mpf_to_frac(iv_hi(d_lo)) < 0 and mpf_to_frac(iv_lo(d_hi)) > 0, "dE sign bracket failed for z*")
    z_iv = iv.mpf([iv_lo(z_lo_iv), iv_hi(z_hi_iv)])
    E_iv = E_family_iv(z_iv)
    e_hi_iv = frac_to_iv(E_GSD_HI)
    margin_iv = e_hi_iv - E_iv
    margin_lo_frac = mpf_to_frac(iv_lo(margin_iv))
    _require(margin_lo_frac > 0, "E(z*) upper bound exceeds E_GSD_HI")
    return z_iv, E_iv, dict(
        z_lo=f"{Z_LO.numerator}/{Z_LO.denominator}",
        z_hi=f"{Z_HI.numerator}/{Z_HI.denominator}",
        dE_lo_hi=float(iv_hi(d_lo)),
        dE_hi_lo=float(iv_lo(d_hi)),
        E_star_lo=mp.nstr(iv_lo(E_iv), 25),
        E_star_hi=mp.nstr(iv_hi(E_iv), 25),
        E_gsd_hi=f"{E_GSD_HI.numerator}/{E_GSD_HI.denominator}",
        margin_E_gsd_hi=float(margin_lo_frac),
    )


def verify_cert_out_of_process(cert_path: Path) -> dict:
    proc = subprocess.run(
        [sys.executable, str(HERE / "sym_cap_sdpa.py"), "--verify-cert", str(cert_path)],
        capture_output=True, text=True, check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Out-of-process verification failed for {cert_path}:\n{proc.stderr}\n{proc.stdout}")
    return json.loads(proc.stdout)


def eval_poly_iv(h_iv: list, x):
    acc = iv.mpf(0)
    for c in reversed(h_iv):
        acc = acc * x + c
    return acc


def poly_in_y_iv(h_iv: list) -> list:
    """Compute exact 50-dps interval monomial coefficients of P(y) = 1 - 2*y*H(1 - 2*y^2)."""
    deg_h = len(h_iv) - 1
    u_pow = [iv.mpf(1)]
    hy = [iv.mpf(0)] * (2 * deg_h + 1)
    for k, ck in enumerate(h_iv):
        for j, cj in enumerate(u_pow):
            hy[j] += ck * cj
        if k < deg_h:
            nxt = [iv.mpf(0)] * (len(u_pow) + 2)
            for j, cj in enumerate(u_pow):
                nxt[j] += cj
                nxt[j + 2] -= 2 * cj
            u_pow = nxt
    py = [iv.mpf(0)] * (len(hy) + 1)
    py[0] = iv.mpf(1)
    for j, cj in enumerate(hy):
        py[j + 1] = -2 * cj
    return py


def bernstein_coeffs_iv(poly_iv: list, a: Fraction, b: Fraction) -> list:
    """Convert monomial polynomial P(y) to 50-dps outward-rounded interval Bernstein basis on [a, b]."""
    n = len(poly_iv) - 1
    a_iv = frac_to_iv(a)
    d_iv = frac_to_iv(b - a)
    q = [iv.mpf(0)] * (n + 1)
    for k, ck in enumerate(poly_iv):
        a_pows = [iv.mpf(1)] * (k + 1)
        d_pows = [iv.mpf(1)] * (k + 1)
        for j in range(1, k + 1):
            a_pows[j] = a_pows[j - 1] * a_iv
            d_pows[j] = d_pows[j - 1] * d_iv
        for j in range(k + 1):
            q[j] += ck * math.comb(k, j) * a_pows[k - j] * d_pows[j]
    bern = []
    for r in range(n + 1):
        acc = iv.mpf(0)
        for j in range(r + 1):
            acc += q[j] * frac_to_iv(Fraction(math.comb(r, j), math.comb(n, j)))
        bern.append(acc)
    return bern


def verify_l3(cap_json: dict, z_iv, threshold_y: Fraction, rho_0: Fraction, rho_int: Fraction) -> dict:
    """50-dps interval Bernstein verification of 1 - 2*y*H(1 - 2*y^2) > threshold_y on all 7
    complement segments of [0, 1] outside the 7 exact gyroSqDip(z*) tubes."""
    if rho_0 <= 0 or rho_int <= 0 or threshold_y < 0:
        return dict(ok=False, reason="invalid positive parameter constraint")
    h_iv = [frac_to_iv(Fraction(s)) for s in cap_json["h"]]
    py_iv = poly_in_y_iv(h_iv)
    lvls = gsd_levels_iv(z_iv)
    rho_0_iv = frac_to_iv(rho_0)
    rho_int_iv = frac_to_iv(rho_int)

    # Convert t-tubes to strict interior y-tubes via y = sqrt((1-t)/2), decreasing in t,
    # using outward-rounded iv endpoints converted to exact dyadic Fractions:
    y_tubes = []
    for k in [6, 5, 4, 3, 2, 1]:
        t_hi_inner = mpf_to_frac(iv_lo(frac_to_iv(mpf_to_frac(iv_lo(lvls[k]))) + rho_int_iv))
        t_lo_inner = mpf_to_frac(iv_hi(frac_to_iv(mpf_to_frac(iv_hi(lvls[k]))) - rho_int_iv))
        if not (t_lo_inner < t_hi_inner < Fraction(1)):
            return dict(ok=False, reason=f"degenerate inner t-tube for k={k}")
        ylo_in = mpf_to_frac(iv_hi(iv.sqrt((iv.mpf(1) - frac_to_iv(t_hi_inner)) / 2)))
        yhi_in = mpf_to_frac(iv_lo(iv.sqrt((iv.mpf(1) - frac_to_iv(t_lo_inner)) / 2)))
        if not (ylo_in < yhi_in):
            return dict(ok=False, reason=f"degenerate inner y-tube for k={k}")
        y_tubes.append((k, ylo_in, yhi_in))
    y0_lo = mpf_to_frac(iv_hi(iv.sqrt(iv.mpf(1) - rho_0_iv / 2)))
    if not (Fraction(0) < y0_lo < Fraction(1)):
        return dict(ok=False, reason="degenerate tube 0 y-bound")
    y_tubes.append((0, y0_lo, Fraction(1)))

    segs = [
        (Fraction(0), y_tubes[0][1]),
        (y_tubes[0][2], y_tubes[1][1]),
        (y_tubes[1][2], y_tubes[2][1]),
        (y_tubes[2][2], y_tubes[3][1]),
        (y_tubes[3][2], y_tubes[4][1]),
        (y_tubes[4][2], y_tubes[5][1]),
        (y_tubes[5][2], y_tubes[6][1]),
    ]
    min_certified: Fraction | None = None
    boxes_checked = 0
    min_box_width = Fraction(1, 10**12)
    for pa, pb in segs:
        if not (pa < pb):
            return dict(ok=False, reason="overlapping or empty complement segment")
        stack = [(pa, pb, 0)]
        while stack:
            a, b, depth = stack.pop()
            boxes_checked += 1
            mid = (a + b) / 2
            for pt in (a, mid, b):
                g_pt = eval_poly_iv(py_iv, frac_to_iv(pt))
                if mpf_to_frac(iv_hi(g_pt)) <= threshold_y:
                    return dict(ok=False, fail_point=float(pt), ghi=float(iv_hi(g_pt)),
                                boxes_checked=boxes_checked)
            bern = bernstein_coeffs_iv(py_iv, a, b)
            glo_frac = min(mpf_to_frac(iv_lo(bk)) for bk in bern)
            if glo_frac > threshold_y:
                if min_certified is None or glo_frac < min_certified:
                    min_certified = glo_frac
            else:
                if depth >= 16 or (b - a) < min_box_width:
                    return dict(ok=False, fail_box=(float(a), float(b)), glo=float(glo_frac),
                                boxes_checked=boxes_checked)
                stack.append((mid, b, depth + 1))
                stack.append((a, mid, depth + 1))
    _require(min_certified is not None and min_certified > threshold_y, "L3 min_certified did not beat threshold_y")
    margin_ratio = (
        float(iv_lo(frac_to_iv(min_certified) / frac_to_iv(threshold_y)))
        if threshold_y > 0 else float("inf")
    )
    return dict(
        ok=True,
        pieces=len(segs),
        boxes_checked=boxes_checked,
        min_gap_y_certified=float(min_certified),
        threshold_y=float(threshold_y),
        margin_ratio=margin_ratio,
    )


def verify_l4(z_iv, rho_0: Fraction, rho_int: Fraction) -> dict:
    """50-dps interval Gram det3/det4 elementary rigidity proof (zero DFS!)."""
    if rho_0 <= 0 or rho_int <= 0:
        return dict(ok=False, reason="rho_0 and rho_int must be strictly positive")
    lvls = gsd_levels_iv(z_iv)
    rho_0_iv = frac_to_iv(rho_0)
    rho_int_iv = frac_to_iv(rho_int)
    I0 = iv.mpf([iv_lo(iv.mpf(-1)), iv_hi(iv.mpf(-1) + rho_0_iv)])
    rad = iv.mpf([iv_lo(-rho_int_iv), iv_hi(rho_int_iv)])
    I = [I0] + [lvls[k] + rad for k in range(1, 7)]

    # Check all 7 tubes are strictly pairwise disjoint and non-antipodal colors lie strictly above -4/5
    disjoint_ok = all(mpf_to_frac(iv_hi(I[k])) < mpf_to_frac(iv_lo(I[k + 1])) for k in range(6))
    min_non0 = min(mpf_to_frac(iv_lo(I[k])) for k in range(1, 7))
    anti_force_ok = bool(min_non0 > Fraction(-4, 5))

    # Step 1: Given color-0 pair (8, 9), check valid (c_8x, c_9x) in {0..6}^2 via det3
    valid_PR = []
    for a in range(7):
        for b in range(7):
            if mpf_to_frac(iv_hi(det3_iv(I[0], I[a], I[b]))) >= 0:
                valid_PR.append((a, b))
    pr_ok = (set(valid_PR) == {(3, 6), (6, 3)})

    # Step 2: Valid UU colors & triangles via det3 and det4(pole, x, y, w)
    uu_c = [c for c in range(7) if mpf_to_frac(iv_hi(det3_iv(I[6], I[6], I[c]))) >= 0]
    ul_c = [c for c in range(7) if mpf_to_frac(iv_hi(det3_iv(I[6], I[3], I[c]))) >= 0]
    uu_tris = []
    for a in uu_c:
        for b in uu_c:
            for c in uu_c:
                if a <= b <= c:
                    d3 = det3_iv(I[a], I[b], I[c])
                    d4 = det4_iv(I[6], I[6], I[6], I[a], I[b], I[c])
                    if mpf_to_frac(iv_hi(d3)) >= 0 and mpf_to_frac(iv_lo(d4)) <= 0 <= mpf_to_frac(iv_hi(d4)):
                        uu_tris.append((a, b, c))
    uu_ok = (uu_tris == [(2, 4, 4)])

    # Step 3: Valid UUL pairs with u0-u2=2 via det4(pole, u0, u2, w)
    uul_diag = []
    for a in ul_c:
        for b in ul_c:
            if a <= b:
                d3 = det3_iv(I[2], I[a], I[b])
                d4 = det4_iv(I[6], I[6], I[3], I[2], I[a], I[b])
                if mpf_to_frac(iv_hi(d3)) >= 0 and mpf_to_frac(iv_lo(d4)) <= 0 <= mpf_to_frac(iv_hi(d4)):
                    uul_diag.append((a, b))
    uul_diag_ok = set(uul_diag).issubset({(1, 5), (1, 6)})

    # Step 4: Kill color 6 in U-L via det4(u0, u1, u2, w) == 0
    surv_abc = []
    for a, c in [(1, 5), (5, 1), (1, 6), (6, 1)]:
        for b in [1, 5, 6]:
            d4 = det4_iv(I[4], I[2], I[a], I[4], I[b], I[c])
            if mpf_to_frac(iv_lo(d4)) <= 0 <= mpf_to_frac(iv_hi(d4)):
                surv_abc.append((a, b, c))
    no6_ok = (set(surv_abc) == {(1, 1, 5), (1, 5, 5), (5, 1, 1), (5, 5, 1)})

    # Step 5: Twist uniqueness via det4(u0, u1, w0, w1) for adjacent (color 4) and diagonal (color 2) pairs in L
    d4_ident = det4_iv(I[4], I[5], I[5], I[5], I[5], I[4])
    d4_opp = det4_iv(I[4], I[5], I[1], I[5], I[1], I[4])
    d4_diag = det4_iv(I[4], I[5], I[5], I[5], I[5], I[2])
    twist_ok = (
        mpf_to_frac(iv_lo(d4_ident)) > 0
        and mpf_to_frac(iv_hi(d4_opp)) < 0
        and mpf_to_frac(iv_hi(d4_diag)) < 0
    )

    ok = disjoint_ok and anti_force_ok and pr_ok and uu_ok and uul_diag_ok and no6_ok and twist_ok
    return dict(
        ok=ok,
        disjoint_ok=disjoint_ok,
        min_non0_lo=float(min_non0),
        valid_PR=valid_PR,
        uu_tris=uu_tris,
        uul_diag=uul_diag,
        surv_u012_w=surv_abc,
        d4_ident_lo=float(iv_lo(d4_ident)),
        d4_opp_hi=float(iv_hi(d4_opp)),
        d4_diag_hi=float(iv_hi(d4_diag)),
    )


def verify_l5(z_iv, rho_0: Fraction, rho_int: Fraction, r_ball: Fraction = R_BALL) -> dict:
    """50-dps interval explicit Gram-Schmidt O(3) alignment into ||Y - P||_F <= r_ball."""
    if rho_0 <= 0 or rho_int <= 0 or r_ball <= 0:
        return dict(ok=False, reason="rho_0, rho_int, and r_ball must be strictly positive")
    sq2 = iv.sqrt(2)
    r_iv = iv.sqrt(1 - z_iv * z_iv)
    rho_0_iv = frac_to_iv(rho_0)
    rho_int_iv = frac_to_iv(rho_int)
    rad = iv.mpf([iv_lo(-rho_int_iv), iv_hi(rho_int_iv)])
    s = r_iv / sq2
    P = [
        ( s,  s,  z_iv),
        (-s,  s,  z_iv),
        (-s, -s,  z_iv),
        ( s, -s,  z_iv),
        ( r_iv, iv.mpf(0), -z_iv),
        ( iv.mpf(0), r_iv, -z_iv),
        (-r_iv, iv.mpf(0), -z_iv),
        ( iv.mpf(0), -r_iv, -z_iv),
        ( iv.mpf(0), iv.mpf(0), iv.mpf(1)),
        ( iv.mpf(0), iv.mpf(0), iv.mpf(-1)),
    ]

    def t_box(i, j):
        if i == j:
            return iv.mpf(1)
        if {i, j} == {8, 9}:
            return iv.mpf([iv_lo(iv.mpf(-1)), iv_hi(iv.mpf(-1) + rho_0_iv)])
        return dot3_iv(P[i], P[j]) + rad

    t48, t58, t45 = t_box(4, 8), t_box(5, 8), t_box(4, 5)
    norm_u1_sq = 1 - t48 * t48
    if mpf_to_frac(iv_lo(norm_u1_sq)) <= 0:
        return dict(ok=False, reason="norm_u1_sq non-positive")
    norm_u1 = iv.sqrt(norm_u1_sq)
    alpha = (t45 - t48 * t58) / norm_u1
    gamma = t58
    beta_sq = 1 - gamma * gamma - alpha * alpha
    if mpf_to_frac(iv_lo(beta_sq)) <= 0:
        return dict(ok=False, reason="beta_sq non-positive")
    beta = iv.sqrt(beta_sq)
    _require(mpf_to_frac(iv_lo(norm_u1)) > Fraction(4, 5) and mpf_to_frac(iv_lo(beta)) > Fraction(4, 5), "Gram-Schmidt frame non-degeneracy failed")

    sq_sum_iv = iv.mpf(0)
    for i in range(10):
        if i == 8:
            d2_iv = iv.mpf(0)
        elif i == 9:
            d2_iv = 2 * rho_0_iv
        else:
            ti8, ti4, ti5 = t_box(i, 8), t_box(i, 4), t_box(i, 5)
            c3 = ti8
            c1 = (ti4 - t48 * ti8) / norm_u1
            c2 = (ti5 - alpha * c1 - gamma * c3) / beta
            if i == 4:
                c1, c2 = norm_u1, iv.mpf(0)
            elif i == 5:
                c1, c2 = alpha, beta
            d2_iv = (c1 - P[i][0]) ** 2 + (c2 - P[i][1]) ** 2 + (c3 - P[i][2]) ** 2
        sq_sum_iv += d2_iv
    frob_iv = iv.sqrt(sq_sum_iv)
    sq_sum_hi_frac = mpf_to_frac(iv_hi(sq_sum_iv))
    frob_hi_frac = mpf_to_frac(iv_hi(frob_iv))
    ok = bool(sq_sum_hi_frac <= r_ball * r_ball and frob_hi_frac <= r_ball)
    return dict(
        ok=ok,
        frob_hi=float(frob_hi_frac),
        R_ball=float(r_ball),
        ratio=float(iv_hi(frob_iv / frac_to_iv(r_ball))),
    )


def verify_l6(z_iv, r_ball: Fraction, tau_cap: Fraction = Fraction(1, 200),
              alpha: Fraction = Fraction(1, 100), K_norm: int = 10, K_rot: int = 5) -> dict:
    """50-dps interval 30x30 penalized Bregman-Young Hessian coercivity on ||Y - P||_F <= r_ball."""
    if r_ball <= 0 or tau_cap <= 0:
        return dict(ok=False, reason="r_ball and tau_cap must be strictly positive")
    if not (Fraction(0) < alpha < Fraction(1)) or K_norm < 0 or K_rot < 0:
        return dict(ok=False, reason="invalid alpha or penalty weights")
    r_ball_iv = frac_to_iv(r_ball)
    tau_iv = frac_to_iv(tau_cap)
    tau_min_iv = iv.sqrt(2) * r_ball_iv + r_ball_iv * r_ball_iv / 2
    if mpf_to_frac(iv_lo(tau_iv)) < mpf_to_frac(iv_hi(tau_min_iv)):
        return dict(ok=False, reason="tau_cap too small")

    sq2 = iv.sqrt(2)
    r_iv = iv.sqrt(1 - z_iv * z_iv)
    s = r_iv / sq2
    P = [
        [ s,  s,  z_iv], [-s,  s,  z_iv], [-s, -s,  z_iv], [ s, -s,  z_iv],
        [ r_iv, iv.mpf(0), -z_iv], [ iv.mpf(0), r_iv, -z_iv],
        [-r_iv, iv.mpf(0), -z_iv], [ iv.mpf(0), -r_iv, -z_iv],
        [ iv.mpf(0), iv.mpf(0), iv.mpf(1)], [ iv.mpf(0), iv.mpf(0), iv.mpf(-1)],
    ]
    lams = []
    for i in range(10):
        f = [iv.mpf(0)] * 3
        for j in range(10):
            if j == i:
                continue
            t = dot3_iv(P[i], P[j])
            p1 = 1 / ((2 - 2 * t) * iv.sqrt(2 - 2 * t))
            for a in range(3):
                f[a] += p1 * P[j][a]
        lams.append(dot3_iv(f, P[i]))

    H = [[iv.mpf(0)] * 30 for _ in range(30)]
    for i in range(10):
        for a in range(3):
            H[3 * i + a][3 * i + a] -= lams[i] / 2
    c_max_hi_frac = Fraction(0)
    one_m_a = frac_to_iv(Fraction(1) - alpha)
    three_halves = frac_to_iv(Fraction(3, 2))
    for i in range(10):
        for j in range(i + 1, 10):
            t = dot3_iv(P[i], P[j])
            p1 = 1 / ((2 - 2 * t) * iv.sqrt(2 - 2 * t))
            for a in range(3):
                H[3 * i + a][3 * j + a] += p1 / 2
                H[3 * j + a][3 * i + a] += p1 / 2
            sh_lo = 2 - 2 * (t - tau_iv)
            if mpf_to_frac(iv_lo(sh_lo)) <= 0:
                return dict(ok=False, reason="lower shifted distance non-positive")
            sh_hi = 2 - 2 * (t + tau_iv)
            if mpf_to_frac(iv_lo(sh_hi)) <= 0:
                return dict(ok=False, reason="upper shifted distance non-positive (pole singularity)")
            c_ij = three_halves / (sh_lo * sh_lo * iv.sqrt(sh_lo))
            c_ij_hi_frac = mpf_to_frac(iv_hi(c_ij))
            if c_ij_hi_frac > c_max_hi_frac:
                c_max_hi_frac = c_ij_hi_frac
            ac = one_m_a * c_ij
            v = [iv.mpf(0)] * 30
            for a in range(3):
                v[3 * i + a] = P[j][a]
                v[3 * j + a] = P[i][a]
            for p in range(30):
                if v[p] == 0:
                    continue
                for q in range(30):
                    if v[q] == 0:
                        continue
                    H[p][q] += ac * v[p] * v[q]
    for i in range(10):
        for a in range(3):
            for b in range(3):
                H[3 * i + a][3 * i + b] += K_norm * P[i][a] * P[i][b]
    for a, b in [(0, 1), (0, 2), (1, 2)]:
        v = [iv.mpf(0)] * 30
        for i in range(10):
            v[3 * i + b] = P[i][a]
            v[3 * i + a] = -P[i][b]
        for p in range(30):
            if v[p] == 0:
                continue
            for q in range(30):
                if v[q] == 0:
                    continue
                H[p][q] += K_rot * v[p] * v[q]

    S = 10**6
    H_mid = [[0] * 30 for _ in range(30)]
    for p in range(30):
        for q in range(p, 30):
            mid = (iv_lo(H[p][q]) + iv_hi(H[p][q]) + iv_lo(H[q][p]) + iv_hi(H[q][p])) / 4
            m_int = int(mp.nint(mid * S))
            H_mid[p][q] = m_int
            H_mid[q][p] = m_int
    max_rad_frac = Fraction(0)
    for p in range(30):
        for q in range(30):
            diff_iv = H[p][q] - frac_to_iv(Fraction(H_mid[p][q], S))
            rad_frac = max(abs(mpf_to_frac(iv_lo(diff_iv))), abs(mpf_to_frac(iv_hi(diff_iv))))
            if rad_frac > max_rad_frac:
                max_rad_frac = rad_frac

    err_norm = Fraction(K_norm) * r_ball * r_ball / 4
    err_q = ((Fraction(1) - alpha) / alpha) * c_max_hi_frac * r_ball * r_ball / 2
    err_rad = Fraction(30) * max_rad_frac
    shift_req = err_norm + err_q + err_rad
    shift_rat = Fraction(1, 50)
    net_lb_frac = shift_rat - shift_req
    if net_lb_frac <= 0:
        return dict(ok=False, reason=f"err {float(shift_req)} >= {float(shift_rat)}")
    M_test = [
        [Fraction(H_mid[p][q], S) - (shift_rat if p == q else Fraction(0)) for q in range(30)]
        for p in range(30)
    ]
    pd_ok = is_positive_definite(M_test)
    return dict(
        ok=bool(pd_ok and net_lb_frac > 0),
        r_ball=float(r_ball), c_max_hi=float(c_max_hi_frac),
        err_norm=float(err_norm), err_q=float(err_q), err_rad=float(err_rad),
        shift_certified=float(shift_rat), net_quadratic_lb=float(net_lb_frac),
    )


def run_negative_controls(z_iv, cap_json: dict, anti_json: dict) -> dict:
    ncs = {}
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        # NC1: Tampered claimed_bound in antipodal cert rejected out-of-process (both normal and python3 -O)
        tam1 = json.loads(json.dumps(anti_json))
        tam1["claimed_bound"] = "33"
        p1 = tdp / "nc1.json"
        p1.write_text(json.dumps(tam1))
        proc1 = subprocess.run([sys.executable, str(HERE / "sym_cap_sdpa.py"), "--verify-cert", str(p1), "--no-identity-check"],
                               capture_output=True, text=True)
        proc1_opt = subprocess.run([sys.executable, "-O", str(HERE / "sym_cap_sdpa.py"), "--verify-cert", str(p1), "--no-identity-check"],
                                   capture_output=True, text=True)
        ncs["NC1_tampered_bound"] = dict(
            passed=(
                proc1.returncode != 0 and "Bound mismatch" in proc1.stderr
                and proc1_opt.returncode != 0 and "Bound mismatch" in proc1_opt.stderr
            ),
            exit_code=proc1.returncode,
            exit_code_opt=proc1_opt.returncode,
        )

        # NC2: Inflated forcing gap (1e-6) breaks L3 1D coercivity at rho=5e-5
        r_nc2 = verify_l3(cap_json, z_iv, Fraction(1, 10**6), RHO_0, RHO_INT)
        ncs["NC2_inflated_l3_gap"] = dict(passed=(not r_nc2["ok"]))

        # NC3: Inflated rho_int (1e-2) breaks sharp L4 Gram det4 rigidity
        r_nc3 = verify_l4(z_iv, Fraction(1, 10**4), Fraction(1, 100))
        ncs["NC3_inflated_l4_rho"] = dict(passed=(not r_nc3["ok"]))

        # NC4: Exceeding ball radius (r=0.05) breaks L6 Bregman-Young coercivity
        r_nc4 = verify_l6(z_iv, Fraction(1, 20), tau_cap=Fraction(1, 10))
        ncs["NC4_exceeded_l6_radius"] = dict(passed=(not r_nc4["ok"]))

        # NC5: Tampered PSD block diagonal (-10) rejected out-of-process
        tam5 = json.loads(json.dumps(anti_json))
        tam5["blocks"][0]["utri"][0][0] = "-10"
        p5 = tdp / "nc5.json"
        p5.write_text(json.dumps(tam5))
        proc5 = subprocess.run([sys.executable, str(HERE / "sym_cap_sdpa.py"), "--verify-cert", str(p5), "--no-identity-check"],
                               capture_output=True, text=True)
        ncs["NC5_tampered_psd_diag"] = dict(
            passed=(proc5.returncode != 0 and "EXACT LDL^T FAILED" in proc5.stderr),
            exit_code=proc5.returncode,
        )

        # NC6: Tampered a0 < -1 rejected out-of-process by sym_cap_sdpa.py
        tam6 = json.loads(json.dumps(anti_json))
        tam6["a0"] = "-2"
        p6 = tdp / "nc6.json"
        p6.write_text(json.dumps(tam6))
        proc6 = subprocess.run([sys.executable, str(HERE / "sym_cap_sdpa.py"), "--verify-cert", str(p6), "--no-identity-check"],
                               capture_output=True, text=True)
        ncs["NC6_tampered_a0_below_m1"] = dict(
            passed=(proc6.returncode != 0 and "Invalid a0" in proc6.stderr),
            exit_code=proc6.returncode,
        )

        # NC7: Tampered off-diagonal entry in GLOBAL_CERT F_0 (positive diagonals, indefinite matrix) rejected out-of-process
        tam7 = json.loads(json.dumps(cap_json))
        tam7["blocks"][0]["utri"][0][1] = "1000000"
        p7 = tdp / "nc7.json"
        p7.write_text(json.dumps(tam7))
        proc7 = subprocess.run([sys.executable, str(HERE / "sym_cap_sdpa.py"), "--verify-cert", str(p7), "--no-identity-check"],
                               capture_output=True, text=True)
        ncs["NC7_tampered_global_offdiag_psd"] = dict(
            passed=(proc7.returncode != 0 and "EXACT LDL^T FAILED" in proc7.stderr),
            exit_code=proc7.returncode,
        )

        # NC8: verify_l6 upper-pole singularity guard, tau_cap too small, and non-positive r_ball/tau_cap
        r_nc8_pole = verify_l6(z_iv, R_BALL, tau_cap=Fraction(6, 10))
        r_nc8_tau = verify_l6(z_iv, R_BALL, tau_cap=Fraction(1, 1000))
        r_nc8_nonpos_r = verify_l6(z_iv, Fraction(0), tau_cap=Fraction(1, 200))
        r_nc8_nonpos_tau = verify_l6(z_iv, R_BALL, tau_cap=Fraction(0))
        ncs["NC8_l6_upper_pole_and_tau"] = dict(
            passed=(
                (not r_nc8_pole["ok"]) and "upper" in r_nc8_pole.get("reason", "")
                and (not r_nc8_tau["ok"]) and "tau_cap" in r_nc8_tau.get("reason", "")
                and (not r_nc8_nonpos_r["ok"])
                and (not r_nc8_nonpos_tau["ok"])
            ),
            pole_reason=r_nc8_pole.get("reason"),
            tau_reason=r_nc8_tau.get("reason"),
            nonpos_r_reason=r_nc8_nonpos_r.get("reason"),
            nonpos_tau_reason=r_nc8_nonpos_tau.get("reason"),
        )

    all_pass = all(v["passed"] for v in ncs.values())
    return dict(all_passed=all_pass, count=f"{sum(v['passed'] for v in ncs.values())}/{len(ncs)}", details=ncs)


def main() -> None:
    t0 = time.time()
    print("=== Stage A Closure Verifier for Thomson N=10 (2-Cert Untyped S3 Architecture) ===", flush=True)
    z_iv, E_iv, z_rep = verify_z_star()
    print(f"[z*] Verified z* in [{Z_LO}, {Z_HI}], E(z*) in [{z_rep['E_star_lo']}, {z_rep['E_star_hi']}] <= E_gsd_hi", flush=True)

    print("[Cert 2] Out-of-process verifying antipodal-forcing S3 cap [-4/5, 1] (M=6, K=6)...", flush=True)
    anti_bytes = ANTIPODAL_CERT.read_bytes()
    anti_sha = hashlib.sha256(anti_bytes).hexdigest()
    anti_json = json.loads(anti_bytes.decode("utf-8"))
    c_anti = verify_cert_out_of_process(ANTIPODAL_CERT)
    _require(c_anti["ok"] is True and c_anti.get("identity_checked") is True and c_anti["identity_error"] == 0,
             f"ANTIPODAL_CERT verification failed: {c_anti}")
    _require(c_anti["sha256"] == anti_sha, "TOCTOU SHA-256 mismatch on ANTIPODAL_CERT")
    _require(c_anti["a0"] == "-4/5" and c_anti["n"] == 10, f"Unexpected ANTIPODAL_CERT parameters: a0={c_anti['a0']}, n={c_anti['n']}")
    _require(Fraction(c_anti["certified_exact"]) > E_GSD_HI, "ANTIPODAL_CERT bound does not exceed E_GSD_HI")
    c_anti["cert_path"] = rel_path_str(ANTIPODAL_CERT)
    print(f"  OK: certified = {c_anti['certified_float']:.15f}, margin = +{float(Fraction(c_anti['certified_exact']) - E_GSD_HI):.6e}", flush=True)

    print("[Cert 1] Out-of-process verifying GLOBAL S3 cap [-1, 1] (M=10, K=10)...", flush=True)
    glob_bytes = GLOBAL_CERT.read_bytes()
    glob_sha = hashlib.sha256(glob_bytes).hexdigest()
    cap_json = json.loads(glob_bytes.decode("utf-8"))
    c_glob = verify_cert_out_of_process(GLOBAL_CERT)
    _require(c_glob["ok"] is True and c_glob.get("identity_checked") is True and c_glob["identity_error"] == 0,
             f"GLOBAL_CERT verification failed: {c_glob}")
    _require(c_glob["sha256"] == glob_sha, "TOCTOU SHA-256 mismatch on GLOBAL_CERT")
    _require(c_glob["a0"] == "-1" and c_glob["n"] == 10, f"Unexpected GLOBAL_CERT parameters: a0={c_glob['a0']}, n={c_glob['n']}")
    c_glob["cert_path"] = rel_path_str(GLOBAL_CERT)
    R1 = Fraction(cap_json["R1"])
    R2 = Fraction(cap_json["R2"])
    e_val = Fraction(cap_json["e"])
    Delta_cap = (1 + R2) * E_GSD_HI - (e_val - 45 * R1)
    _require(Delta_cap >= 0, f"Unexpected negative Delta_cap={Delta_cap}")
    thresh_y = 2 * Delta_cap - R2
    _require(thresh_y > 0, f"Unexpected non-positive threshold_y={thresh_y}")
    print(f"  OK: certified = {c_glob['certified_float']:.15f}, 2*Delta_cap-R2 = {float(thresh_y):.3e}", flush=True)

    print("[L3] 50-dps interval 1D tube coercivity (rho_0=1e-7, rho_int=5e-5)...", flush=True)
    l3 = verify_l3(cap_json, z_iv, thresh_y, RHO_0, RHO_INT)
    _require(bool(l3["ok"]), f"L3 FAILED: {l3}")
    print(f"  OK: 7 pieces, {l3['boxes_checked']} boxes, min_gap_y = {l3['min_gap_y_certified']:.3e} ({l3['margin_ratio']:.1f}x margin)", flush=True)

    print("[L4] 50-dps interval elementary Gram det3/det4 rigidity...", flush=True)
    l4 = verify_l4(z_iv, RHO_0, RHO_INT)
    _require(bool(l4["ok"]), f"L4 FAILED: {l4}")
    print(f"  OK: min_non0={l4['min_non0_lo']:.4f} > -0.8, uu_tris={l4['uu_tris']}, surv_u012={l4['surv_u012_w']}", flush=True)

    print("[L5] 50-dps interval explicit Gram-Schmidt O(3) alignment...", flush=True)
    l5 = verify_l5(z_iv, RHO_0, RHO_INT)
    _require(bool(l5["ok"]), f"L5 FAILED: {l5}")
    print(f"  OK: ||Y - P||_F <= {l5['frob_hi']:.6e} <= R_ball={l5['R_ball']:.4f} (ratio={l5['ratio']:.3f})", flush=True)

    print("[L6] 50-dps interval 30x30 penalized Bregman-Young Hessian coercivity...", flush=True)
    l6 = verify_l6(z_iv, R_BALL)
    _require(bool(l6["ok"]), f"L6 FAILED: {l6}")
    print(f"  OK: net quadratic lower bound = {l6['net_quadratic_lb']:.6f} > 0", flush=True)

    print("[NC] Running 8/8 negative tamper controls...", flush=True)
    nc = run_negative_controls(z_iv, cap_json, anti_json)
    _require(bool(nc["all_passed"]), f"Negative controls FAILED: {nc}")
    print(f"  OK: {nc['count']} negative controls passed!", flush=True)

    report = dict(
        problem="Thomson N=10 (D4d gyroelongated square bipyramid)",
        architecture="2-cert-untyped-S3 (M=10,K=10 global [-1,1] + M=6,K=6 antipodal-forcing [-4/5,1])",
        closed=True,
        generated_utc=datetime.now(timezone.utc).isoformat(),
        code_version=code_version(REPO),
        elapsed_s=round(time.time() - t0, 2),
        z_star=z_rep,
        global_cap_M10K10=c_glob,
        antipodal_forcing_M6K6=c_anti,
        l3_coercivity=l3,
        l4_rigidity=l4,
        l5_alignment=l5,
        l6_local_min=l6,
        negative_controls=nc,
    )
    RESULTS.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print(f"\n=== STAGE A CLOSED = TRUE ({report['elapsed_s']}s) -> {rel_path_str(OUT_JSON)} ===", flush=True)


if __name__ == "__main__":
    main()
