#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""exact_utils.py — Pure-Python exact Fraction linear algebra, dyadic rounding,
and SDPA-GMP 7.1.3 I/O utilities for Thomson N=10.
"""
from __future__ import annotations

import math
import re
import subprocess
from fractions import Fraction
from pathlib import Path

F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)
F3 = Fraction(3)

# 50-digit reference constants for Thomson N=10 (D4d gyroSqDip z*)
Z_STAR_10_STR = "0.42268742404398606616840236375168171451755989268582"
E_STAR_10_STR = "32.716949460147588154557057519699940029705341498503"
E_STAR_10 = Fraction("32.716949460147588154557057519699940029705341498503")

PARAM_SDPA = """500\tunsigned int maxIteration;
1.0E-30\tdouble 0.0 < epsilonStar;
1.0E4   double 0.0 < lambdaStar;
2.0   \tdouble 1.0 < omegaStar;
-1.0E5  double lowerBound;
1.0E5   double upperBound;
0.1    \tdouble 0.0 <= betaStar <  1.0;
0.3    \tdouble 0.0 <= betaBar  <  1.0, betaStar <= betaBar;
0.9    \tdouble 0.0 < gammaStar <  1.0;
1.0E-30\tdouble 0.0 < epsilonDash;
200     precision
"""


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def frac_dec(f: Fraction, digits: int = 40) -> str:
    num, den = f.numerator, f.denominator
    sign = "-" if num < 0 else ""
    num = abs(num)
    ip, rem = divmod(num, den)
    out = []
    for _ in range(digits):
        if rem == 0:
            break
        rem *= 10
        d, rem = divmod(rem, den)
        out.append(str(d))
    if not out:
        return f"{sign}{ip}.0"
    return f"{sign}{ip}.{''.join(out)}"


def dyad(x, k: int, floor: bool = False) -> Fraction:
    """Round float or Fraction to 2^-k dyadic grid (floor or nearest)."""
    if isinstance(x, Fraction):
        n = x * (1 << k)
        if floor:
            p = n.numerator // n.denominator
        else:
            p = (2 * n.numerator + n.denominator) // (2 * n.denominator)
        return Fraction(p, 1 << k)
    q = float(1 << k)
    v = x * q
    p = math.floor(v) if floor else int(round(v))
    return Fraction(p, 1 << k)


def ceil_sqrt_rat(q: Fraction, bits: int = 80) -> Fraction:
    """Return a rational w >= sqrt(q) with denominator 2^bits."""
    if q < 0:
        raise ValueError(f"ceil_sqrt_rat requires q >= 0, got {q}")
    num = q.numerator * (1 << (2 * bits))
    den = q.denominator
    q_int = (num + den - 1) // den
    r = math.isqrt(q_int)
    while r * r * den < num:
        r += 1
    if r * r * den < num:
        raise RuntimeError(f"ceil_sqrt_rat postcondition failed for {q}")
    return Fraction(r, 1 << bits)


def is_positive_definite(mat: list[list[Fraction]]) -> bool:
    """Exact pivot-free LDL^T positive definiteness test over Q (Fraction).

    Returns True iff `mat` is symmetric and strictly positive definite (all pivots > 0).
    """
    n = len(mat)
    if n == 0:
        return True
    for i in range(n):
        if len(mat[i]) != n:
            return False
        for j in range(i + 1, n):
            if mat[i][j] != mat[j][i]:
                return False
    L = [[F0] * n for _ in range(n)]
    D = [F0] * n
    for j in range(n):
        s = mat[j][j]
        for k in range(j):
            lk = L[j][k]
            if lk:
                s -= lk * lk * D[k]
        if s <= 0:
            return False
        D[j] = s
        L[j][j] = F1
        inv_dj = F1 / s
        for i in range(j + 1, n):
            t = mat[i][j]
            for k in range(j):
                lik = L[i][k]
                ljk = L[j][k]
                if lik and ljk:
                    t -= lik * ljk * D[k]
            L[i][j] = t * inv_dj
    return True


def repair_psd_fine(Mfr: list[list[Fraction]], k_bits: int):
    """Exact pivot-free LDL^T PD check & minimal dyadic diagonal shift starting at 2^-k_bits."""
    if is_positive_definite(Mfr):
        return Mfr, F0
    n = len(Mfr)
    delta = Fraction(1, 1 << k_bits)
    for _ in range(k_bits + 10):
        out = [[Mfr[i][j] + (delta if i == j else F0) for j in range(n)] for i in range(n)]
        if is_positive_definite(out):
            return out, delta
        delta *= 2
    raise RuntimeError("repair_psd_fine failed to make matrix strictly PD")


def parse_result(path: Path) -> dict:
    """Parse SDPA-GMP 7.1.3 .result file (yMat holds our primal X)."""
    text = path.read_text()

    def grab(pat, flags=0):
        m = re.search(pat, text, flags)
        return m.group(1) if m else None

    info = dict(
        phase_value=grab(r"phase\.value = (\S+)"),
        iteration=int(grab(r"Iteration = (\d+)") or -1),
        mu=float(grab(r"mu = ([0-9.eE+-]+)") or "nan"),
        relative_gap=float(grab(r"relative gap = ([0-9.eE+-]+)") or "nan"),
        p_feas_error=grab(r"p\.feas\.error = ([0-9.eE+-]+)"),
        d_feas_error=grab(r"d\.feas\.error = ([0-9.eE+-]+)"),
        obj_primal=grab(r"objValPrimal = ([0-9.eE+-]+)"),
        obj_dual=grab(r"objValDual = ([0-9.eE+-]+)"),
    )
    mm = re.search(r"yMat = \s*\n\{\n(.*)\n\}", text, re.S)
    if mm is None:
        raise RuntimeError(f"yMat section not found in {path}")
    body = mm.group(1)
    groups, depth, start = [], 0, None
    for idx, ch in enumerate(body):
        if ch == "{":
            if depth == 0:
                start = idx
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0 and start is not None:
                groups.append(body[start:idx + 1])
                start = None
    if not groups:
        raise RuntimeError("Empty top-level groups in yMat")
    lp_str = groups[0]
    if "{" in lp_str[1:-1]:
        raise RuntimeError("First yMat group is not flat LP block")
    lp_vals = [s for s in re.split(r"[{},\s]+", lp_str[1:-1]) if s]
    sdp = []
    for g in groups[1:]:
        rows = re.findall(r"\{([^{}]*)\}", g)
        if not rows:
            raise RuntimeError("No matrix rows found in SDP group")
        sdp.append([[x for x in re.split(r"[,\s]+", r_) if x] for r_ in rows])
    return dict(info=info, lp=[Fraction(s) for s in lp_vals], sdp=sdp)


def code_version(repo: Path) -> str:
    try:
        return subprocess.check_output(
            ["git", "describe", "--always", "--dirty"], cwd=str(repo),
            text=True, stderr=subprocess.DEVNULL
        ).strip()
    except Exception:
        return "unknown"
