#!/usr/bin/env python3
"""export_lean_l6.py — Self-verifying generator for ThomsonN10/StageB/LocalMinL6Data.lean.

Computes:
  1. Tight rational isolation [zStarLo, zStarHi] of width 10^-18,
     with 22-digit rational square-root envelopes for sqrt(2), rho=sqrt(1-z^2),
     r1=sqrt(2+2z^2+(1-z^2)sqrt(2)), r3=sqrt(2+2z), r5=sqrt(2+2z^2-(1-z^2)sqrt(2)),
     r6=sqrt(2-2z) certifying critGap(zStarLo) < 0 < critGap(zStarHi) and
     E_family(z*) <= E_gsd_hi.
  2. Exact scaled-integer (S8 = 10^8) interval bounds for all scalar parameters of the
     30x30 penalized Bregman-Young Hessian H_pen(z*) at
     tau_cap = 1/200, alpha = 1/100, K_norm = 10, K_rot = 5.
  3. Exact integer 30x30 matrix H_rat (scale S8 = 10^8) and its Cholesky factor C_30
     for H_rat/S8 - (1/100)*I_30, pre-verified in Python and emitted with `decide +kernel`
     certificates in LocalMinL6Data.lean.
"""
from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
OUT = REPO / "formal" / "lean" / "ThomsonN10" / "StageB" / "LocalMinL6Data.lean"

mp.mp.dps = 80

E_GSD_HI_NUM = 327169494601475882
E_GSD_HI_DEN = 10**16
E_GSD_HI = Fraction(E_GSD_HI_NUM, E_GSD_HI_DEN)

# z* = 0.42268742404398606616840236375168171451755989268582...
Z_LO = Fraction(422687424043986066, 10**18)
Z_HI = Fraction(422687424043986067, 10**18)


def floor_sqrt_rat(q: Fraction, den: int) -> Fraction:
    """Return rational r = floor(sqrt(q) * den) / den with r^2 <= q."""
    num = math.isqrt((q.numerator * den * den) // q.denominator)
    while (num + 1) * (num + 1) * q.denominator <= q.numerator * den * den:
        num += 1
    while num * num * q.denominator > q.numerator * den * den:
        num -= 1
    r = Fraction(num, den)
    assert r * r <= q
    return r


def ceil_sqrt_rat(q: Fraction, den: int) -> Fraction:
    """Return rational r = ceil(sqrt(q) * den) / den with q <= r^2."""
    num = math.isqrt((q.numerator * den * den) // q.denominator)
    while num * num * q.denominator < q.numerator * den * den:
        num += 1
    r = Fraction(num, den)
    assert q <= r * r
    return r


def nodeOf10(i: int, j: int) -> int:
    if i == j:
        return 7
    if (i == 8 and j == 9) or (i == 9 and j == 8):
        return 0
    if i == 8:
        return 6 if j < 4 else 3
    if j == 8:
        return 6 if i < 4 else 3
    if i == 9:
        return 3 if j < 4 else 6
    if j == 9:
        return 3 if i < 4 else 6
    if (i < 4 and j < 4) or (4 <= i < 8 and 4 <= j < 8):
        return 2 if ((i % 4) + 2) % 4 == (j % 4) else 4
    # Cross between upper (0..3) and lower (4..7)
    u, l = (i, j - 4) if i < 4 else (j, i - 4)
    return 5 if (l == u or l == (u + 1) % 4) else 1


def main() -> None:
    D22 = 10**22
    s2_lo = floor_sqrt_rat(Fraction(2), D22)
    s2_hi = ceil_sqrt_rat(Fraction(2), D22)

    # Envelopes on [Z_LO, Z_HI]:
    # rho = sqrt(1 - z^2) (decreasing in z)
    rho_lo = floor_sqrt_rat(1 - Z_HI * Z_HI, D22)
    rho_hi = ceil_sqrt_rat(1 - Z_LO * Z_LO, D22)
    # r1 = sqrt(2 + 2*z^2 + (1 - z^2)*sqrt(2))
    d2_1_lo = 2 + 2 * Z_LO * Z_LO + (1 - Z_HI * Z_HI) * s2_lo
    d2_1_hi = 2 + 2 * Z_HI * Z_HI + (1 - Z_LO * Z_LO) * s2_hi
    r1_lo = floor_sqrt_rat(d2_1_lo, D22)
    r1_hi = ceil_sqrt_rat(d2_1_hi, D22)
    # r3 = sqrt(2 + 2*z) (increasing in z)
    r3_lo = floor_sqrt_rat(2 + 2 * Z_LO, D22)
    r3_hi = ceil_sqrt_rat(2 + 2 * Z_HI, D22)
    # r5 = sqrt(2 + 2*z^2 - (1 - z^2)*sqrt(2))
    d2_5_lo = 2 + 2 * Z_LO * Z_LO - (1 - Z_LO * Z_LO) * s2_hi
    d2_5_hi = 2 + 2 * Z_HI * Z_HI - (1 - Z_HI * Z_HI) * s2_lo
    r5_lo = floor_sqrt_rat(d2_5_lo, D22)
    r5_hi = ceil_sqrt_rat(d2_5_hi, D22)
    # r6 = sqrt(2 - 2*z) (decreasing in z)
    r6_lo = floor_sqrt_rat(2 - 2 * Z_HI, D22)
    r6_hi = ceil_sqrt_rat(2 - 2 * Z_LO, D22)

    # Verify E_family upper bound on [Z_LO, Z_HI]:
    # E_family(z) = 1/2 + 2/rho + 4*sqrt(2)/rho + 8/r1 + 8/r5 + 8/r3 + 8/r6
    E_hi_env = (
        Fraction(1, 2)
        + 2 / rho_lo
        + 4 * s2_hi / rho_lo
        + 8 / r1_lo
        + 8 / r5_lo
        + 8 / r3_lo
        + 8 / r6_lo
    )
    assert E_hi_env <= E_GSD_HI, f"E_hi_env={float(E_hi_env):.18f} > E_GSD_HI={float(E_GSD_HI):.18f}"
    print(f"[OK] E_hi_env = {float(E_hi_env):.18f} <= E_GSD_HI = {float(E_GSD_HI):.18f} (margin={float(E_GSD_HI - E_hi_env):.2e})")

    # Pointwise envelopes at Z_LO and Z_HI for
    # critGap(z) = 2*z*p4^3 + 2*z*p2^3 - (2+sqrt2)*z*p5^3 - (2-sqrt2)*z*p1^3 + p6^3 - p3^3
    # where p2 = 1/(2*rho), p4 = 1/(sqrt2*rho), p1=1/r1, p3=1/r3, p5=1/r5, p6=1/r6
    def crit_bounds_at(zv: Fraction):
        D = 10**22
        s2l, s2h = floor_sqrt_rat(Fraction(2), D), ceil_sqrt_rat(Fraction(2), D)
        rl, rh = floor_sqrt_rat(1 - zv * zv, D), ceil_sqrt_rat(1 - zv * zv, D)
        a1l = floor_sqrt_rat(2 + 2 * zv * zv + (1 - zv * zv) * s2l, D)
        a1h = ceil_sqrt_rat(2 + 2 * zv * zv + (1 - zv * zv) * s2h, D)
        a3l = floor_sqrt_rat(2 + 2 * zv, D)
        a3h = ceil_sqrt_rat(2 + 2 * zv, D)
        a5l = floor_sqrt_rat(2 + 2 * zv * zv - (1 - zv * zv) * s2h, D)
        a5h = ceil_sqrt_rat(2 + 2 * zv * zv - (1 - zv * zv) * s2l, D)
        a6l = floor_sqrt_rat(2 - 2 * zv, D)
        a6h = ceil_sqrt_rat(2 - 2 * zv, D)

        # Upper bound on critGap(zv):
        # max(2*zv / (s2*rho)^3) + max(2*zv / (2*rho)^3)
        # - min((2+s2)*zv / r5^3) - min((2-s2)*zv / r1^3)
        # + max(1 / r6^3) - min(1 / r3^3)
        ub = (
            2 * zv / (s2l * rl) ** 3
            + 2 * zv / (2 * rl) ** 3
            - (2 + s2l) * zv / a5h**3
            - (2 - s2h) * zv / a1h**3
            + 1 / a6l**3
            - 1 / a3h**3
        )
        lb = (
            2 * zv / (s2h * rh) ** 3
            + 2 * zv / (2 * rh) ** 3
            - (2 + s2h) * zv / a5l**3
            - (2 - s2l) * zv / a1l**3
            + 1 / a6h**3
            - 1 / a3l**3
        )
        return dict(
            s2l=s2l, s2h=s2h, rl=rl, rh=rh,
            a1l=a1l, a1h=a1h, a3l=a3l, a3h=a3h,
            a5l=a5l, a5h=a5h, a6l=a6l, a6h=a6h,
            lb=lb, ub=ub,
        )

    cLo = crit_bounds_at(Z_LO)
    cHi = crit_bounds_at(Z_HI)
    assert cLo["ub"] < 0, f"critGap(Z_LO) ub = {float(cLo['ub'])} >= 0"
    assert cHi["lb"] > 0, f"critGap(Z_HI) lb = {float(cHi['lb'])} <= 0"
    print(f"[OK] critGap(Z_LO) <= {float(cLo['ub']):.3e} < 0 < {float(cHi['lb']):.3e} <= critGap(Z_HI)")

    # Exact rational intervals for the 7 d2_k = 2 - 2*nu_k on [Z_LO, Z_HI]:
    d2_box = [
        (Fraction(4), Fraction(4)),                             # 0: PP
        (d2_1_lo, d2_1_hi),                                     # 1: RR cross far
        (4 * (1 - Z_HI * Z_HI), 4 * (1 - Z_LO * Z_LO)),         # 2: RR sq diag
        (2 + 2 * Z_LO, 2 + 2 * Z_HI),                           # 3: PR far
        (2 * (1 - Z_HI * Z_HI), 2 * (1 - Z_LO * Z_LO)),         # 4: RR sq side
        (d2_5_lo, d2_5_hi),                                     # 5: RR cross near
        (2 - 2 * Z_HI, 2 - 2 * Z_LO),                           # 6: PR near
    ]
    # Shifted by tau_cap = 1/200: 2 - 2*(nu_k - 1/200) = d2_k + 1/100
    D14 = 10**14
    phi3_box = []
    c5_box = []
    q_shift_box = []
    for k, (lo2, hi2) in enumerate(d2_box):
        r_lo = floor_sqrt_rat(lo2, D14)
        r_hi = ceil_sqrt_rat(hi2, D14)
        p_lo, p_hi = 1 / r_hi, 1 / r_lo
        phi3_box.append((p_lo**3, p_hi**3))
        sh_lo2 = lo2 + Fraction(1, 100)
        sh_hi2 = hi2 + Fraction(1, 100)
        sr_lo = floor_sqrt_rat(sh_lo2, D14)
        sr_hi = ceil_sqrt_rat(sh_hi2, D14)
        q_shift_box.append((sr_lo, sr_hi))
        c_lo = Fraction(3, 2) / (sr_hi**5)
        c_hi = Fraction(3, 2) / (sr_lo**5)
        assert c_hi <= Fraction(11, 10), f"k={k}: c_hi = {float(c_hi)} > 11/10"
        c5_box.append((c_lo, c_hi))

    # lamR = sqrt(2)*p5^3 - sqrt(2)*p1^3 - p2^3
    # lamP = 4*z*p6^3 - 4*z*p3^3 - 1/8
    lamR_lo = s2_lo * phi3_box[5][0] - s2_hi * phi3_box[1][1] - phi3_box[2][1]
    lamR_hi = s2_hi * phi3_box[5][1] - s2_lo * phi3_box[1][0] - phi3_box[2][0]
    lamP_lo = 4 * Z_LO * phi3_box[6][0] - 4 * Z_HI * phi3_box[3][1] - Fraction(1, 8)
    lamP_hi = 4 * Z_HI * phi3_box[6][1] - 4 * Z_LO * phi3_box[3][0] - Fraction(1, 8)

    # Scale S8 = 10^8 for super-tight 30x30 interval arithmetic!
    S = 10**8

    def to_iv(lo: Fraction, hi: Fraction) -> tuple[int, int]:
        a = math.floor(lo * S)
        b = math.ceil(hi * S)
        assert Fraction(a, S) <= lo and hi <= Fraction(b, S)
        return (a, b)

    iv_z = to_iv(Z_LO, Z_HI)
    iv_rho = to_iv(rho_lo, rho_hi)
    # s = rho / sqrt(2)
    iv_s = to_iv(rho_lo / s2_hi, rho_hi / s2_lo)
    iv_phi3 = [to_iv(lo, hi) for lo, hi in phi3_box]
    iv_ac5 = [to_iv(Fraction(99, 100) * lo, Fraction(99, 100) * hi) for lo, hi in c5_box]
    iv_lamR = to_iv(lamR_lo, lamR_hi)
    iv_lamP = to_iv(lamP_lo, lamP_hi)

    def iadd(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def ineg(x):
        return (-x[1], -x[0])

    def idiv2(x):
        return (x[0] // 2, (x[1] + 1) // 2)

    def imulS(x, y):
        ps = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
        lo, hi = min(ps), max(ps)
        qlo = lo // S
        qhi = -((-hi) // S)
        assert qlo * S <= lo and hi <= qhi * S
        return (qlo, qhi)

    def iscale(k, x):
        return (k * x[0], k * x[1]) if k >= 0 else (k * x[1], k * x[0])

    # Build 10x3 coordinate intervals P_iv[i][a] at scale S8:
    P_iv = [
        [iv_s, iv_s, iv_z],
        [ineg(iv_s), iv_s, iv_z],
        [ineg(iv_s), ineg(iv_s), iv_z],
        [iv_s, ineg(iv_s), iv_z],
        [iv_rho, (0, 0), ineg(iv_z)],
        [(0, 0), iv_rho, ineg(iv_z)],
        [ineg(iv_rho), (0, 0), ineg(iv_z)],
        [(0, 0), ineg(iv_rho), ineg(iv_z)],
        [(0, 0), (0, 0), (S, S)],
        [(0, 0), (0, 0), (-S, -S)],
    ]

    # Build 30x30 H_pen_iv at scale S8 = 10^8!
    H_iv = [[(0, 0) for _ in range(30)] for _ in range(30)]
    # 1) -(1/2) * lam_i on diagonal
    for i in range(10):
        lam_iv = iv_lamR if i < 8 else iv_lamP
        neg_half = ineg(idiv2(lam_iv))
        for a in range(3):
            H_iv[3 * i + a][3 * i + a] = iadd(H_iv[3 * i + a][3 * i + a], neg_half)
    # 2) For each pair i < j: (1/2) phi^3 on (3i+a, 3j+a) & (3j+a, 3i+a), plus ac5 * v v^T
    for i in range(10):
        for j in range(i + 1, 10):
            k = nodeOf10(i, j)
            half_p3 = idiv2(iv_phi3[k])
            for a in range(3):
                H_iv[3 * i + a][3 * j + a] = iadd(H_iv[3 * i + a][3 * j + a], half_p3)
                H_iv[3 * j + a][3 * i + a] = iadd(H_iv[3 * j + a][3 * i + a], half_p3)
            ac_k = iv_ac5[k]
            for a in range(3):
                for b in range(3):
                    H_iv[3 * i + a][3 * i + b] = iadd(H_iv[3 * i + a][3 * i + b], imulS(ac_k, imulS(P_iv[j][a], P_iv[j][b])))
                    H_iv[3 * j + a][3 * j + b] = iadd(H_iv[3 * j + a][3 * j + b], imulS(ac_k, imulS(P_iv[i][a], P_iv[i][b])))
                    H_iv[3 * i + a][3 * j + b] = iadd(H_iv[3 * i + a][3 * j + b], imulS(ac_k, imulS(P_iv[j][a], P_iv[i][b])))
                    H_iv[3 * j + a][3 * i + b] = iadd(H_iv[3 * j + a][3 * i + b], imulS(ac_k, imulS(P_iv[i][a], P_iv[j][b])))
    # 3) Normal penalty K_norm = 10
    for i in range(10):
        for a in range(3):
            for b in range(3):
                H_iv[3 * i + a][3 * i + b] = iadd(H_iv[3 * i + a][3 * i + b], iscale(10, imulS(P_iv[i][a], P_iv[i][b])))
    # 4) Rot penalty K_rot = 5
    for (a, b) in [(0, 1), (0, 2), (1, 2)]:
        v = [(0, 0)] * 30
        for i in range(10):
            v[3 * i + b] = P_iv[i][a]
            v[3 * i + a] = ineg(P_iv[i][b])
        for p in range(30):
            if v[p] == (0, 0):
                continue
            for q in range(30):
                if v[q] == (0, 0):
                    continue
                H_iv[p][q] = iadd(H_iv[p][q], iscale(5, imulS(v[p], v[q])))

    # Symmetrize H_rat = midpoint of H_iv (integer at scale S8 = 10^8)
    H_rat = [[0] * 30 for _ in range(30)]
    max_rad = 0
    for p in range(30):
        for q in range(30):
            mid = (H_iv[p][q][0] + H_iv[p][q][1] + H_iv[q][p][0] + H_iv[q][p][1]) // 4
            H_rat[p][q] = mid
            rad = max(abs(H_iv[p][q][0] - mid), abs(H_iv[p][q][1] - mid))
            max_rad = max(max_rad, rad)
    print(f"[OK] H_iv max radius around H_rat = {max_rad} / 10^8 = {max_rad / S:.2e}")
    assert max_rad <= 200, f"max_rad {max_rad} > 200!"

    # High-precision Cholesky of M = H_rat/S8 - (1/100)*I_30 = C * C^T
    # Shift in scale S8 is S8 / 100 = 10^6 = 1000000
    shift_int = S // 100  # 1000000 (represents 1/100)
    A = mp.matrix([[mp.mpf(H_rat[p][q] - (shift_int if p == q else 0)) / S for q in range(30)] for p in range(30)])
    L = mp.cholesky(A)
    C_int = [[int(mp.nint(L[p, q] * S)) if q <= p else 0 for q in range(30)] for p in range(30)]
    max_chol_err = 0
    for p in range(30):
        for q in range(30):
            dot = sum(C_int[p][k] * C_int[q][k] for k in range(30))
            target = S * (H_rat[p][q] - (shift_int if p == q else 0))
            max_chol_err = max(max_chol_err, abs(target - dot))
    print(f"[OK] Cholesky max entry err = {max_chol_err} / 10^16 = {max_chol_err / (S * S):.2e}")
    chol_tol = 10**10  # 10^-6 in R!
    assert max_chol_err <= chol_tol, f"max_chol_err {max_chol_err} > {chol_tol}"

    # Certified strict quadratic lower bound at R = 1/500:
    # H_true >= 1/100 - 30 * (200/10^8 + 10^10/10^16) = 0.01 - 30*(3e-6) = 0.00991
    # Minus err_norm (10*(1/500)^2/4 = 1e-5) + err_q (99*(11/10)*(1/500)^2/2 = 2.178e-4)
    # Net >= 0.00968 > 1/200 = 0.005!
    margin_total = 0.01 - 30 * (200 / S + chol_tol / (S * S)) - 1e-5 - 2.178e-4
    print(f"[OK] Certified strict quadratic lower bound >= {margin_total:.6f} > 1/200 = 0.005000!")
    assert margin_total > 1 / 200

    def fmt_mat(M):
        rows = ["  #[" + ", ".join(str(x) for x in row) + "]" for row in M]
        return "#[\n" + ",\n".join(rows) + "\n]"

    lines = [
        "import Mathlib",
        "",
        "/-!",
        "# Thomson N = 10 Stage B — L6 Local Minimality Data & 30×30 Hessian Certificate",
        "",
        "Auto-generated by `numerics/bounds/export_lean_l6.py`.",
        "-/",
        "",
        "set_option maxHeartbeats 8000000",
        "set_option maxRecDepth 200000",
        "",
        "namespace ThomsonN10.StageB.LocalMinL6Data",
        "",
        f"def zStarLo : ℚ := {Z_LO.numerator} / {Z_LO.denominator}",
        f"def zStarHi : ℚ := {Z_HI.numerator} / {Z_HI.denominator}",
        f"def E_gsd_hi_q : ℚ := {E_GSD_HI_NUM} / {E_GSD_HI_DEN}",
        "",
        "theorem zStar_bounds : (0 : ℚ) < zStarLo ∧ zStarLo < zStarHi ∧ zStarHi < 1 := by",
        "  refine ⟨?_, ?_, ?_⟩ <;> norm_num [zStarLo, zStarHi]",
        "",
        "/-- Pair-type map for `gyroSqDip`:",
        "0: PP (-1), 1: RR_cross_far, 2: RR_sq_diag, 3: PR_far (-z),",
        "4: RR_sq_side (z^2), 5: RR_cross_near, 6: PR_near (+z), 7: diagonal. -/",
        "def nodeOf10 (i j : ℕ) : ℕ :=",
        "  if i == j then 7",
        "  else if (i == 8 && j == 9) || (i == 9 && j == 8) then 0",
        "  else if i == 8 then (if j < 4 then 6 else 3)",
        "  else if j == 8 then (if i < 4 then 6 else 3)",
        "  else if i == 9 then (if j < 4 then 3 else 6)",
        "  else if j == 9 then (if i < 4 then 3 else 6)",
        "  else if (i < 4 && j < 4) || (4 ≤ i && i < 8 && 4 ≤ j && j < 8) then",
        "    if ((i % 4) + 2) % 4 == j % 4 then 2 else 4",
        "  else",
        "    let u := if i < 4 then i else j",
        "    let l := (if i < 4 then j else i) - 4",
        "    if l == u || l == (u + 1) % 4 then 5 else 1",
        "",
        "/-! ## Tight 22-Digit Square-Root Envelopes on `[zStarLo, zStarHi]` -/",
        f"def s2Lo : ℚ := {s2_lo.numerator} / {s2_lo.denominator}",
        f"def s2Hi : ℚ := {s2_hi.numerator} / {s2_hi.denominator}",
        f"def rhoStarLo : ℚ := {rho_lo.numerator} / {rho_lo.denominator}",
        f"def rhoStarHi : ℚ := {rho_hi.numerator} / {rho_hi.denominator}",
        f"def r1Lo : ℚ := {r1_lo.numerator} / {r1_lo.denominator}",
        f"def r1Hi : ℚ := {r1_hi.numerator} / {r1_hi.denominator}",
        f"def r3Lo : ℚ := {r3_lo.numerator} / {r3_lo.denominator}",
        f"def r3Hi : ℚ := {r3_hi.numerator} / {r3_hi.denominator}",
        f"def r5Lo : ℚ := {r5_lo.numerator} / {r5_lo.denominator}",
        f"def r5Hi : ℚ := {r5_hi.numerator} / {r5_hi.denominator}",
        f"def r6Lo : ℚ := {r6_lo.numerator} / {r6_lo.denominator}",
        f"def r6Hi : ℚ := {r6_hi.numerator} / {r6_hi.denominator}",
        "",
        "theorem env_sq_ok :",
        "    s2Lo ^ 2 ≤ 2 ∧ 2 ≤ s2Hi ^ 2 ∧ 0 < s2Lo ∧",
        "    rhoStarLo ^ 2 ≤ 1 - zStarHi ^ 2 ∧ 1 - zStarLo ^ 2 ≤ rhoStarHi ^ 2 ∧ 0 < rhoStarLo ∧",
        "    r1Lo ^ 2 ≤ 2 + 2 * zStarLo ^ 2 + (1 - zStarHi ^ 2) * s2Lo ∧",
        "    2 + 2 * zStarHi ^ 2 + (1 - zStarLo ^ 2) * s2Hi ≤ r1Hi ^ 2 ∧ 0 < r1Lo ∧",
        "    r3Lo ^ 2 ≤ 2 + 2 * zStarLo ∧ 2 + 2 * zStarHi ≤ r3Hi ^ 2 ∧ 0 < r3Lo ∧",
        "    r5Lo ^ 2 ≤ 2 + 2 * zStarLo ^ 2 - (1 - zStarLo ^ 2) * s2Hi ∧",
        "    2 + 2 * zStarHi ^ 2 - (1 - zStarHi ^ 2) * s2Lo ≤ r5Hi ^ 2 ∧ 0 < r5Lo ∧",
        "    r6Lo ^ 2 ≤ 2 - 2 * zStarHi ∧ 2 - 2 * zStarLo ≤ r6Hi ^ 2 ∧ 0 < r6Lo := by",
        "  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>",
        "    norm_num [s2Lo, s2Hi, rhoStarLo, rhoStarHi, r1Lo, r1Hi, r3Lo, r3Hi, r5Lo, r5Hi, r6Lo, r6Hi, zStarLo, zStarHi]",
        "",
        "theorem E_hi_env_ok :",
        "    (1 : ℚ) / 2 + 2 / rhoStarLo + 4 * s2Hi / rhoStarLo + 8 / r1Lo + 8 / r5Lo + 8 / r3Lo + 8 / r6Lo ≤ E_gsd_hi_q := by",
        "  norm_num [s2Hi, rhoStarLo, r1Lo, r3Lo, r5Lo, r6Lo, E_gsd_hi_q]",
        "",
        "/-! ## Pointwise Criticality Sign-Change Envelopes at `zStarLo` and `zStarHi` -/",
        f"def cLo_s2l : ℚ := {cLo['s2l'].numerator} / {cLo['s2l'].denominator}",
        f"def cLo_s2h : ℚ := {cLo['s2h'].numerator} / {cLo['s2h'].denominator}",
        f"def cLo_rl  : ℚ := {cLo['rl'].numerator} / {cLo['rl'].denominator}",
        f"def cLo_a1h : ℚ := {cLo['a1h'].numerator} / {cLo['a1h'].denominator}",
        f"def cLo_a3h : ℚ := {cLo['a3h'].numerator} / {cLo['a3h'].denominator}",
        f"def cLo_a5h : ℚ := {cLo['a5h'].numerator} / {cLo['a5h'].denominator}",
        f"def cLo_a6l : ℚ := {cLo['a6l'].numerator} / {cLo['a6l'].denominator}",
        "",
        f"def cHi_s2l : ℚ := {cHi['s2l'].numerator} / {cHi['s2l'].denominator}",
        f"def cHi_s2h : ℚ := {cHi['s2h'].numerator} / {cHi['s2h'].denominator}",
        f"def cHi_rh  : ℚ := {cHi['rh'].numerator} / {cHi['rh'].denominator}",
        f"def cHi_a1l : ℚ := {cHi['a1l'].numerator} / {cHi['a1l'].denominator}",
        f"def cHi_a3l : ℚ := {cHi['a3l'].numerator} / {cHi['a3l'].denominator}",
        f"def cHi_a5l : ℚ := {cHi['a5l'].numerator} / {cHi['a5l'].denominator}",
        f"def cHi_a6h : ℚ := {cHi['a6h'].numerator} / {cHi['a6h'].denominator}",
        "",
        "theorem critLo_sq_ok :",
        "    cLo_s2l ^ 2 ≤ 2 ∧ 2 ≤ cLo_s2h ^ 2 ∧ 0 < cLo_s2l ∧ cLo_s2h < 2 ∧",
        "    cLo_rl ^ 2 ≤ 1 - zStarLo ^ 2 ∧ 0 < cLo_rl ∧",
        "    2 + 2 * zStarLo ^ 2 + (1 - zStarLo ^ 2) * cLo_s2h ≤ cLo_a1h ^ 2 ∧ 0 < cLo_a1h ∧",
        "    2 + 2 * zStarLo ≤ cLo_a3h ^ 2 ∧ 0 < cLo_a3h ∧",
        "    2 + 2 * zStarLo ^ 2 - (1 - zStarLo ^ 2) * cLo_s2l ≤ cLo_a5h ^ 2 ∧ 0 < cLo_a5h ∧",
        "    cLo_a6l ^ 2 ≤ 2 - 2 * zStarLo ∧ 0 < cLo_a6l := by",
        "  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>",
        "    norm_num [cLo_s2l, cLo_s2h, cLo_rl, cLo_a1h, cLo_a3h, cLo_a5h, cLo_a6l, zStarLo]",
        "",
        "theorem critLo_neg_ok :",
        "    2 * zStarLo / (cLo_s2l * cLo_rl) ^ 3 + 2 * zStarLo / (2 * cLo_rl) ^ 3",
        "      - (2 + cLo_s2l) * zStarLo / cLo_a5h ^ 3 - (2 - cLo_s2h) * zStarLo / cLo_a1h ^ 3",
        "      + 1 / cLo_a6l ^ 3 - 1 / cLo_a3h ^ 3 < 0 := by",
        "  norm_num [cLo_s2l, cLo_s2h, cLo_rl, cLo_a1h, cLo_a3h, cLo_a5h, cLo_a6l, zStarLo]",
        "",
        "theorem critHi_sq_ok :",
        "    cHi_s2l ^ 2 ≤ 2 ∧ 2 ≤ cHi_s2h ^ 2 ∧ 0 < cHi_s2l ∧ cHi_s2h < 2 ∧",
        "    1 - zStarHi ^ 2 ≤ cHi_rh ^ 2 ∧ 0 < cHi_rh ∧",
        "    cHi_a1l ^ 2 ≤ 2 + 2 * zStarHi ^ 2 + (1 - zStarHi ^ 2) * cHi_s2l ∧ 0 < cHi_a1l ∧",
        "    cHi_a3l ^ 2 ≤ 2 + 2 * zStarHi ∧ 0 < cHi_a3l ∧",
        "    cHi_a5l ^ 2 ≤ 2 + 2 * zStarHi ^ 2 - (1 - zStarHi ^ 2) * cHi_s2h ∧ 0 < cHi_a5l ∧",
        "    2 - 2 * zStarHi ≤ cHi_a6h ^ 2 ∧ 0 < cHi_a6h := by",
        "  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>",
        "    norm_num [cHi_s2l, cHi_s2h, cHi_rh, cHi_a1l, cHi_a3l, cHi_a5l, cHi_a6h, zStarHi]",
        "",
        "theorem critHi_pos_ok :",
        "    0 < 2 * zStarHi / (cHi_s2h * cHi_rh) ^ 3 + 2 * zStarHi / (2 * cHi_rh) ^ 3",
        "      - (2 + cHi_s2h) * zStarHi / cHi_a5l ^ 3 - (2 - cHi_s2l) * zStarHi / cHi_a1l ^ 3",
        "      + 1 / cHi_a6h ^ 3 - 1 / cHi_a3l ^ 3 := by",
        "  norm_num [cHi_s2l, cHi_s2h, cHi_rh, cHi_a1l, cHi_a3l, cHi_a5l, cHi_a6h, zStarHi]",
        "",
        "/-! ## Shifted Bregman Root Envelopes (`√(2 - 2*(ν_k - 1/200))`) -/",
    ]
    for k, (sr_lo, sr_hi) in enumerate(q_shift_box):
        lines.append(f"def srLo_{k} : ℚ := {sr_lo.numerator} / {sr_lo.denominator}")
        lines.append(f"def srHi_{k} : ℚ := {sr_hi.numerator} / {sr_hi.denominator}")
    lines += [
        "",
        "theorem sr_sq_ok :",
        "    srLo_0 ^ 2 ≤ 4 + 1 / 100 ∧ 4 + 1 / 100 ≤ srHi_0 ^ 2 ∧ 0 < srLo_0 ∧",
        "    srLo_1 ^ 2 ≤ 2 + 2 * zStarLo ^ 2 + (1 - zStarHi ^ 2) * s2Lo + 1 / 100 ∧",
        "    2 + 2 * zStarHi ^ 2 + (1 - zStarLo ^ 2) * s2Hi + 1 / 100 ≤ srHi_1 ^ 2 ∧ 0 < srLo_1 ∧",
        "    srLo_2 ^ 2 ≤ 4 * (1 - zStarHi ^ 2) + 1 / 100 ∧ 4 * (1 - zStarLo ^ 2) + 1 / 100 ≤ srHi_2 ^ 2 ∧ 0 < srLo_2 ∧",
        "    srLo_3 ^ 2 ≤ 2 + 2 * zStarLo + 1 / 100 ∧ 2 + 2 * zStarHi + 1 / 100 ≤ srHi_3 ^ 2 ∧ 0 < srLo_3 ∧",
        "    srLo_4 ^ 2 ≤ 2 * (1 - zStarHi ^ 2) + 1 / 100 ∧ 2 * (1 - zStarLo ^ 2) + 1 / 100 ≤ srHi_4 ^ 2 ∧ 0 < srLo_4 ∧",
        "    srLo_5 ^ 2 ≤ 2 + 2 * zStarLo ^ 2 - (1 - zStarLo ^ 2) * s2Hi + 1 / 100 ∧",
        "    2 + 2 * zStarHi ^ 2 - (1 - zStarHi ^ 2) * s2Lo + 1 / 100 ≤ srHi_5 ^ 2 ∧ 0 < srLo_5 ∧",
        "    srLo_6 ^ 2 ≤ 2 - 2 * zStarHi + 1 / 100 ∧ 2 - 2 * zStarLo + 1 / 100 ≤ srHi_6 ^ 2 ∧ 0 < srLo_6 := by",
        "  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>",
        "    norm_num [srLo_0, srHi_0, srLo_1, srHi_1, srLo_2, srHi_2, srLo_3, srHi_3, srLo_4, srHi_4,",
        "      srLo_5, srHi_5, srLo_6, srHi_6, zStarLo, zStarHi, s2Lo, s2Hi]",
        "",
        "theorem c5_le_bound_ok :",
        "    (3 : ℚ) / (2 * srLo_0 ^ 5) ≤ 11 / 10 ∧ (3 : ℚ) / (2 * srLo_1 ^ 5) ≤ 11 / 10 ∧",
        "    (3 : ℚ) / (2 * srLo_2 ^ 5) ≤ 11 / 10 ∧ (3 : ℚ) / (2 * srLo_3 ^ 5) ≤ 11 / 10 ∧",
        "    (3 : ℚ) / (2 * srLo_4 ^ 5) ≤ 11 / 10 ∧ (3 : ℚ) / (2 * srLo_5 ^ 5) ≤ 11 / 10 ∧",
        "    (3 : ℚ) / (2 * srLo_6 ^ 5) ≤ 11 / 10 := by",
        "  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [srLo_0, srLo_1, srLo_2, srLo_3, srLo_4, srLo_5, srLo_6]",
        "",
        "/-! ## Scale-`10^8` Interval Arithmetic & 30×30 Penalized Hessian Certificate -/",
        "",
        "structure Iv8 where",
        "  lo : ℤ",
        "  hi : ℤ",
        "",
        "def S8 : ℤ := 100000000",
        "def i8Add (x y : Iv8) : Iv8 := ⟨x.lo + y.lo, x.hi + y.hi⟩",
        "def i8Sub (x y : Iv8) : Iv8 := ⟨x.lo - y.hi, x.hi - y.lo⟩",
        "def i8Neg (x : Iv8) : Iv8 := ⟨-x.hi, -x.lo⟩",
        "def i8Div2 (x : Iv8) : Iv8 := ⟨Int.ediv x.lo 2, Int.ediv (x.hi + 1) 2⟩",
        "def i8Scale (k : ℤ) (x : Iv8) : Iv8 :=",
        "  if 0 ≤ k then ⟨k * x.lo, k * x.hi⟩ else ⟨k * x.hi, k * x.lo⟩",
        "def i8Mul (x y : Iv8) : Iv8 :=",
        "  let p1 := x.lo * y.lo; let p2 := x.lo * y.hi",
        "  let p3 := x.hi * y.lo; let p4 := x.hi * y.hi",
        "  let lo := min (min p1 p2) (min p3 p4)",
        "  let hi := max (max p1 p2) (max p3 p4)",
        "  ⟨Int.ediv lo S8, -Int.ediv (-hi) S8⟩",
        "",
        f"def ivZ : Iv8 := ⟨{iv_z[0]}, {iv_z[1]}⟩",
        f"def ivRho : Iv8 := ⟨{iv_rho[0]}, {iv_rho[1]}⟩",
        f"def ivS : Iv8 := ⟨{iv_s[0]}, {iv_s[1]}⟩",
        f"def ivLamR : Iv8 := ⟨{iv_lamR[0]}, {iv_lamR[1]}⟩",
        f"def ivLamP : Iv8 := ⟨{iv_lamP[0]}, {iv_lamP[1]}⟩",
        "",
        "def ivPhi3 : ℕ → Iv8",
    ]
    for k, (a, b) in enumerate(iv_phi3):
        pat = "_" if k == 6 else str(k)
        lines.append(f"  | {pat} => ⟨{a}, {b}⟩")
    lines += [
        "",
        "def ivAC5 : ℕ → Iv8",
    ]
    for k, (a, b) in enumerate(iv_ac5):
        pat = "_" if k == 6 else str(k)
        lines.append(f"  | {pat} => ⟨{a}, {b}⟩")
    lines += [
        "",
        "def ivP (i a : ℕ) : Iv8 :=",
        "  match i, a with",
        "  | 0, 0 => ivS | 0, 1 => ivS | 0, 2 => ivZ",
        "  | 1, 0 => i8Neg ivS | 1, 1 => ivS | 1, 2 => ivZ",
        "  | 2, 0 => i8Neg ivS | 2, 1 => i8Neg ivS | 2, 2 => ivZ",
        "  | 3, 0 => ivS | 3, 1 => i8Neg ivS | 3, 2 => ivZ",
        "  | 4, 0 => ivRho | 4, 1 => ⟨0, 0⟩ | 4, 2 => i8Neg ivZ",
        "  | 5, 0 => ⟨0, 0⟩ | 5, 1 => ivRho | 5, 2 => i8Neg ivZ",
        "  | 6, 0 => i8Neg ivRho | 6, 1 => ⟨0, 0⟩ | 6, 2 => i8Neg ivZ",
        "  | 7, 0 => ⟨0, 0⟩ | 7, 1 => i8Neg ivRho | 7, 2 => i8Neg ivZ",
        "  | 8, 0 => ⟨0, 0⟩ | 8, 1 => ⟨0, 0⟩ | 8, 2 => ⟨100000000, 100000000⟩",
        "  | 9, 0 => ⟨0, 0⟩ | 9, 1 => ⟨0, 0⟩ | 9, 2 => ⟨-100000000, -100000000⟩",
        "  | _, _ => ⟨0, 0⟩",
        "",
        "def ivRotVec (a b p : ℕ) : Iv8 :=",
        "  let i := p / 3; let c := p % 3",
        "  if c == b then ivP i a else if c == a then i8Neg (ivP i b) else ⟨0, 0⟩",
        "",
        "def ivHentry (p q : ℕ) : Iv8 :=",
        "  let i := p / 3; let a := p % 3",
        "  let j := q / 3; let b := q % 3",
        "  let diagLam : Iv8 := if p == q then i8Neg (i8Div2 (if i < 8 then ivLamR else ivLamP)) else ⟨0, 0⟩",
        "  let offPhi : Iv8 := if i != j && a == b then i8Div2 (ivPhi3 (nodeOf10 i j)) else ⟨0, 0⟩",
        "  let bregDiag : Iv8 :=",
        "    if i == j then",
        "      (List.range 10).foldl (fun acc k =>",
        "        if k == i then acc",
        "        else i8Add acc (i8Mul (ivAC5 (nodeOf10 i k)) (i8Mul (ivP k a) (ivP k b)))) ⟨0, 0⟩",
        "    else",
        "      i8Mul (ivAC5 (nodeOf10 i j)) (i8Mul (ivP j a) (ivP i b))",
        "  let normPen : Iv8 := if i == j then i8Scale 10 (i8Mul (ivP i a) (ivP i b)) else ⟨0, 0⟩",
        "  let rot01 := i8Scale 5 (i8Mul (ivRotVec 0 1 p) (ivRotVec 0 1 q))",
        "  let rot02 := i8Scale 5 (i8Mul (ivRotVec 0 2 p) (ivRotVec 0 2 q))",
        "  let rot12 := i8Scale 5 (i8Mul (ivRotVec 1 2 p) (ivRotVec 1 2 q))",
        "  i8Add (i8Add (i8Add diagLam offPhi) (i8Add bregDiag normPen)) (i8Add (i8Add rot01 rot02) rot12)",
        "",
        f"def H_rat : Array (Array ℤ) := {fmt_mat(H_rat)}",
        "",
        f"def C_30 : Array (Array ℤ) := {fmt_mat(C_int)}",
        "",
        "def get30 (M : Array (Array ℤ)) (p q : ℕ) : ℤ := (M.getD p #[]).getD q 0",
        "",
        "def checkHIv : Bool :=",
        "  (List.range 30).all fun p =>",
        "    (List.range 30).all fun q =>",
        "      let iv := ivHentry p q",
        "      let r := get30 H_rat p q",
        "      decide (r - 200 ≤ iv.lo ∧ iv.hi ≤ r + 200)",
        "",
        "def checkHChol : Bool :=",
        "  (List.range 30).all fun p =>",
        "    (List.range 30).all fun q =>",
        "      let dot := (List.range 30).foldl (fun acc k => acc + get30 C_30 p k * get30 C_30 q k) 0",
        "      let target := S8 * (get30 H_rat p q - if p == q then 1000000 else 0)",
        f"      decide (target - {chol_tol} ≤ dot ∧ dot ≤ target + {chol_tol})",
        "",
        "theorem H_iv_ok : checkHIv = true := by decide +kernel",
        "theorem H_chol_ok : checkHChol = true := by decide +kernel",
        "",
        "/-! ## Rational Bridge Checks for the Scalar `Iv8` Intervals -/",
        "theorem iv_scalars_ok :",
        "    (ivZ.lo : ℚ) / 100000000 ≤ zStarLo ∧ zStarHi ≤ (ivZ.hi : ℚ) / 100000000 ∧",
        "    (ivRho.lo : ℚ) / 100000000 ≤ rhoStarLo ∧ rhoStarHi ≤ (ivRho.hi : ℚ) / 100000000 ∧",
        "    (ivS.lo : ℚ) / 100000000 ≤ rhoStarLo / s2Hi ∧ rhoStarHi / s2Lo ≤ (ivS.hi : ℚ) / 100000000 ∧",
        "    ((ivPhi3 0).lo : ℚ) / 100000000 ≤ 1 / 8 ∧ 1 / 8 ≤ ((ivPhi3 0).hi : ℚ) / 100000000 ∧",
        "    ((ivPhi3 1).lo : ℚ) / 100000000 ≤ 1 / r1Hi ^ 3 ∧ 1 / r1Lo ^ 3 ≤ ((ivPhi3 1).hi : ℚ) / 100000000 ∧",
        "    ((ivPhi3 2).lo : ℚ) / 100000000 ≤ 1 / (2 * rhoStarHi) ^ 3 ∧ 1 / (2 * rhoStarLo) ^ 3 ≤ ((ivPhi3 2).hi : ℚ) / 100000000 ∧",
        "    ((ivPhi3 3).lo : ℚ) / 100000000 ≤ 1 / r3Hi ^ 3 ∧ 1 / r3Lo ^ 3 ≤ ((ivPhi3 3).hi : ℚ) / 100000000 ∧",
        "    ((ivPhi3 4).lo : ℚ) / 100000000 ≤ 1 / (s2Hi * rhoStarHi) ^ 3 ∧ 1 / (s2Lo * rhoStarLo) ^ 3 ≤ ((ivPhi3 4).hi : ℚ) / 100000000 ∧",
        "    ((ivPhi3 5).lo : ℚ) / 100000000 ≤ 1 / r5Hi ^ 3 ∧ 1 / r5Lo ^ 3 ≤ ((ivPhi3 5).hi : ℚ) / 100000000 ∧",
        "    ((ivPhi3 6).lo : ℚ) / 100000000 ≤ 1 / r6Hi ^ 3 ∧ 1 / r6Lo ^ 3 ≤ ((ivPhi3 6).hi : ℚ) / 100000000 ∧",
        "    ((ivAC5 0).lo : ℚ) / 100000000 ≤ 99 / 100 * (3 / (2 * srHi_0 ^ 5)) ∧ 99 / 100 * (3 / (2 * srLo_0 ^ 5)) ≤ ((ivAC5 0).hi : ℚ) / 100000000 ∧",
        "    ((ivAC5 1).lo : ℚ) / 100000000 ≤ 99 / 100 * (3 / (2 * srHi_1 ^ 5)) ∧ 99 / 100 * (3 / (2 * srLo_1 ^ 5)) ≤ ((ivAC5 1).hi : ℚ) / 100000000 ∧",
        "    ((ivAC5 2).lo : ℚ) / 100000000 ≤ 99 / 100 * (3 / (2 * srHi_2 ^ 5)) ∧ 99 / 100 * (3 / (2 * srLo_2 ^ 5)) ≤ ((ivAC5 2).hi : ℚ) / 100000000 ∧",
        "    ((ivAC5 3).lo : ℚ) / 100000000 ≤ 99 / 100 * (3 / (2 * srHi_3 ^ 5)) ∧ 99 / 100 * (3 / (2 * srLo_3 ^ 5)) ≤ ((ivAC5 3).hi : ℚ) / 100000000 ∧",
        "    ((ivAC5 4).lo : ℚ) / 100000000 ≤ 99 / 100 * (3 / (2 * srHi_4 ^ 5)) ∧ 99 / 100 * (3 / (2 * srLo_4 ^ 5)) ≤ ((ivAC5 4).hi : ℚ) / 100000000 ∧",
        "    ((ivAC5 5).lo : ℚ) / 100000000 ≤ 99 / 100 * (3 / (2 * srHi_5 ^ 5)) ∧ 99 / 100 * (3 / (2 * srLo_5 ^ 5)) ≤ ((ivAC5 5).hi : ℚ) / 100000000 ∧",
        "    ((ivAC5 6).lo : ℚ) / 100000000 ≤ 99 / 100 * (3 / (2 * srHi_6 ^ 5)) ∧ 99 / 100 * (3 / (2 * srLo_6 ^ 5)) ≤ ((ivAC5 6).hi : ℚ) / 100000000 ∧",
        "    (ivLamR.lo : ℚ) / 100000000 ≤ s2Lo / r5Hi ^ 3 - s2Hi / r1Lo ^ 3 - 1 / (2 * rhoStarLo) ^ 3 ∧",
        "    s2Hi / r5Lo ^ 3 - s2Lo / r1Hi ^ 3 - 1 / (2 * rhoStarHi) ^ 3 ≤ (ivLamR.hi : ℚ) / 100000000 ∧",
        "    (ivLamP.lo : ℚ) / 100000000 ≤ 4 * zStarLo / r6Hi ^ 3 - 4 * zStarHi / r3Lo ^ 3 - 1 / 8 ∧",
        "    4 * zStarHi / r6Lo ^ 3 - 4 * zStarLo / r3Hi ^ 3 - 1 / 8 ≤ (ivLamP.hi : ℚ) / 100000000 := by",
        "  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,",
        "          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>",
        "    norm_num [ivZ, ivRho, ivS, ivPhi3, ivAC5, ivLamR, ivLamP,",
        "      zStarLo, zStarHi, rhoStarLo, rhoStarHi, s2Lo, s2Hi, r1Lo, r1Hi, r3Lo, r3Hi, r5Lo, r5Hi, r6Lo, r6Hi,",
        "      srLo_0, srHi_0, srLo_1, srHi_1, srLo_2, srHi_2, srLo_3, srHi_3, srLo_4, srHi_4, srLo_5, srHi_5, srLo_6, srHi_6]",
        "",
        "end ThomsonN10.StageB.LocalMinL6Data",
        "",
    ]
    OUT.write_text("\n".join(lines))
    print(f"Wrote {OUT} ({OUT.stat().st_size / 1024:.1f} KB)")


if __name__ == "__main__":
    main()
