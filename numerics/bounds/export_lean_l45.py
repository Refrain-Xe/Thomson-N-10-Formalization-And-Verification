#!/usr/bin/env python3
"""export_lean_l45.py — Self-verifying generator for ThomsonN10/StageB/RigidityL45Data.lean.

Generates and pre-verifies:
  1. Scale-10^8 (`Iv8`) exact integer interval containers `tubeIv (0..6)` for the 7 tubes
     ([-1, -1 + 10^-7] and nu_k(z) +- 1/20000 for z in [zStarLo, zStarHi]).
  2. Exact `decide +kernel` certificates for ALL L4 Gram det3/det4 elementary rigidity lemmas:
     - pairwise disjointness of the 7 tubes
     - non-antipodal tubes strictly > -4/5
     - valid pole-ring color pairs `{(3,6), (6,3)}` via det3
     - valid intra-ring triangles `{(2,4,4), (4,2,4), (4,4,2)}` via det3 + det4
     - valid cross-ring diagonal pairs via det3 + det4
     - killing color 6 in U-L via det4(u0, u1, u2, w)
     - twist uniqueness via det4(u0, u1, w, w') for BOTH adjacent (color 4) and diagonal (color 2) pairs
  3. Exact `decide +kernel` certificate for L5 explicit Gram-Schmidt O(3) alignment into
     `sum_i ||g(y i) - gsdPt z i||^2 <= (1/500)^2`.
"""
from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
OUT = REPO / "formal" / "lean" / "ThomsonN10" / "StageB" / "RigidityL45Data.lean"

Z_LO = Fraction(422687424043986066, 10**18)
Z_HI = Fraction(422687424043986067, 10**18)
RHO_0 = Fraction(1, 10**7)
RHO_INT = Fraction(1, 20000)

S8 = 10**8


def floor_sqrt_rat(q: Fraction, den: int) -> Fraction:
    num = math.isqrt((q.numerator * den * den) // q.denominator)
    while (num + 1) * (num + 1) * q.denominator <= q.numerator * den * den:
        num += 1
    while num * num * q.denominator > q.numerator * den * den:
        num -= 1
    return Fraction(num, den)


def ceil_sqrt_rat(q: Fraction, den: int) -> Fraction:
    num = math.isqrt((q.numerator * den * den) // q.denominator)
    while num * num * q.denominator < q.numerator * den * den:
        num += 1
    return Fraction(num, den)


def to_iv8(lo: Fraction, hi: Fraction) -> tuple[int, int]:
    a = math.floor(lo * S8)
    b = math.ceil(hi * S8)
    assert Fraction(a, S8) <= lo and hi <= Fraction(b, S8)
    return (a, b)


# Exact Iv8 arithmetic matching Lean LocalMinL6Data.Iv8
def iadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def isub(x, y):
    return (x[0] - y[1], x[1] - y[0])


def ineg(x):
    return (-x[1], -x[0])


def iscale(k, x):
    return (k * x[0], k * x[1]) if k >= 0 else (k * x[1], k * x[0])


def imul(x, y):
    ps = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    lo, hi = min(ps), max(ps)
    return (lo // S8, -((-hi) // S8))


def isq(x):
    if x[0] <= 0 <= x[1]:
        m = max(-x[0], x[1])
        return (0, -((-(m * m)) // S8))
    return imul(x, x)


def idiv_pos(x, y):
    """Interval division x / y assuming y.lo > 0."""
    assert y[0] > 0
    # x / y in [min(x.lo/y.lo, x.lo/y.hi, x.hi/y.lo, x.hi/y.hi), max(...)]
    # Exact scale S8: (x * S8) / y
    # If x.lo >= 0: lo = floor(x.lo * S8 / y.hi), hi = ceil(x.hi * S8 / y.lo)
    # In general check all 4 corners:
    lo_cands = []
    hi_cands = []
    for xv in (x[0], x[1]):
        for yv in (y[0], y[1]):
            lo_cands.append((xv * S8) // yv)
            hi_cands.append(-((-(xv * S8)) // yv))
    return (min(lo_cands), max(hi_cands))


def isqrt_pos(x):
    """Interval sqrt(x) assuming x.lo > 0.
    For r = x / S8, sqrt(r) * S8 = sqrt(x * S8)."""
    assert x[0] > 0
    lo = math.isqrt(x[0] * S8)
    assert lo * lo <= x[0] * S8
    hi = math.isqrt(x[1] * S8)
    if hi * hi < x[1] * S8:
        hi += 1
    assert hi * hi >= x[1] * S8
    return (lo, hi)


def det3_iv(a, b, c):
    one = (S8, S8)
    t1 = iadd(one, iscale(2, imul(imul(a, b), c)))
    t2 = iadd(iadd(isq(a), isq(b)), isq(c))
    return isub(t1, t2)


def det4_iv(g01, g02, g03, g12, g13, g23):
    one = (S8, S8)
    s2 = iadd(iadd(isq(g01), isq(g02)), iadd(isq(g03), iadd(isq(g12), iadd(isq(g13), isq(g23)))))
    s3 = iadd(
        iadd(imul(imul(g01, g02), g12), imul(imul(g01, g03), g13)),
        iadd(imul(imul(g02, g03), g23), imul(imul(g12, g13), g23)),
    )
    p01_23 = imul(g01, g23)
    p02_13 = imul(g02, g13)
    p03_12 = imul(g03, g12)
    s4a = iadd(isq(p01_23), iadd(isq(p02_13), isq(p03_12)))
    s4b = iadd(
        imul(p01_23, p02_13),
        iadd(imul(p01_23, p03_12), imul(p02_13, p03_12)),
    )
    return isub(iadd(iadd(isub(one, s2), iscale(2, s3)), s4a), iscale(2, s4b))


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
    u, l = (i, j - 4) if i < 4 else (j, i - 4)
    return 5 if (l == u or l == (u + 1) % 4) else 1


def main() -> None:
    D22 = 10**22
    s2_lo = floor_sqrt_rat(Fraction(2), D22)
    s2_hi = ceil_sqrt_rat(Fraction(2), D22)
    rho_lo = floor_sqrt_rat(1 - Z_HI * Z_HI, D22)
    rho_hi = ceil_sqrt_rat(1 - Z_LO * Z_LO, D22)

    # Exact rational nu intervals on [Z_LO, Z_HI]
    nu_box = [
        (Fraction(-1), Fraction(-1)),
        (-((1 - Z_LO * Z_LO) * s2_hi / 2 + Z_HI * Z_HI), -((1 - Z_HI * Z_HI) * s2_lo / 2 + Z_LO * Z_LO)),
        (2 * Z_LO * Z_LO - 1, 2 * Z_HI * Z_HI - 1),
        (-Z_HI, -Z_LO),
        (Z_LO * Z_LO, Z_HI * Z_HI),
        ((1 - Z_HI * Z_HI) * s2_lo / 2 - Z_HI * Z_HI, (1 - Z_LO * Z_LO) * s2_hi / 2 - Z_LO * Z_LO),
        (Z_LO, Z_HI),
    ]

    # Scale-10^8 tube intervals
    tube_iv = [to_iv8(Fraction(-1), Fraction(-1) + RHO_0)]
    for k in range(1, 7):
        tube_iv.append(to_iv8(nu_box[k][0] - RHO_INT, nu_box[k][1] + RHO_INT))

    print("Tube intervals (scale 10^8):")
    for k, iv in enumerate(tube_iv):
        print(f"  k={k}: [{iv[0]}, {iv[1]}]  ([{iv[0]/S8:.8f}, {iv[1]/S8:.8f}])")

    # 1. Pairwise disjointness (strictly increasing) & non-0 > -4/5
    for k in range(6):
        assert tube_iv[k][1] < tube_iv[k + 1][0], f"Overlap at {k}"
    assert tube_iv[1][0] > -80000000, "tube 1 not > -4/5!"
    print("[OK] Tubes strictly disjoint and tubes 1..6 strictly > -4/5")

    # 2. Pole-ring pairs via det3(I0, Ia, Ib) >= 0
    pr_valid = []
    for a in range(7):
        for b in range(7):
            if det3_iv(tube_iv[0], tube_iv[a], tube_iv[b])[1] >= 0:
                pr_valid.append((a, b))
    assert set(pr_valid) == {(3, 6), (6, 3)}, f"Unexpected PR pairs: {pr_valid}"
    print(f"[OK] PR pairs = {pr_valid}")

    # 3. Intra-ring triangles via det3 + det4(6, 6, 6, a, b, c)
    uu_tris = []
    for a in range(7):
        for b in range(7):
            for c in range(7):
                if (
                    det3_iv(tube_iv[6], tube_iv[6], tube_iv[a])[1] >= 0
                    and det3_iv(tube_iv[6], tube_iv[6], tube_iv[b])[1] >= 0
                    and det3_iv(tube_iv[6], tube_iv[6], tube_iv[c])[1] >= 0
                    and det3_iv(tube_iv[a], tube_iv[b], tube_iv[c])[1] >= 0
                ):
                    d4 = det4_iv(tube_iv[6], tube_iv[6], tube_iv[6], tube_iv[a], tube_iv[b], tube_iv[c])
                    if d4[0] <= 0 <= d4[1]:
                        uu_tris.append((a, b, c))
    assert set(uu_tris) == {(2, 4, 4), (4, 2, 4), (4, 4, 2)}, f"Unexpected UU tris: {uu_tris}"
    print(f"[OK] UU triangles = {uu_tris}")

    # 4. UUL diagonal pairs (pole=8: p-u0=6, p-u2=6, p-w=3, u0-u2=2, u0-w=a, u2-w=b)
    uul_diag = []
    for a in range(7):
        for b in range(7):
            if (
                det3_iv(tube_iv[6], tube_iv[3], tube_iv[a])[1] >= 0
                and det3_iv(tube_iv[6], tube_iv[3], tube_iv[b])[1] >= 0
                and det3_iv(tube_iv[2], tube_iv[a], tube_iv[b])[1] >= 0
            ):
                d4 = det4_iv(tube_iv[6], tube_iv[6], tube_iv[3], tube_iv[2], tube_iv[a], tube_iv[b])
                if d4[0] <= 0 <= d4[1]:
                    uul_diag.append((a, b))
    assert set(uul_diag).issubset({(1, 5), (5, 1), (1, 6), (6, 1)}), f"Unexpected uul_diag: {uul_diag}"
    print(f"[OK] UUL diag pairs = {uul_diag}")

    # 5. Kill color 6 via det4(u0, u1, u2, w): edges (u0u1=4, u0u2=2, u0w=a, u1u2=4, u1w=b, u2w=c)
    surv_abc = []
    for a, c in [(1, 5), (5, 1), (1, 6), (6, 1)]:
        for b in [1, 5, 6]:
            d4 = det4_iv(tube_iv[4], tube_iv[2], tube_iv[a], tube_iv[4], tube_iv[b], tube_iv[c])
            if d4[0] <= 0 <= d4[1]:
                surv_abc.append((a, b, c))
    assert set(surv_abc) == {(1, 1, 5), (1, 5, 5), (5, 1, 1), (5, 5, 1)}, f"Unexpected surv_abc: {surv_abc}"
    print(f"[OK] U012-w surviving triples = {surv_abc}")

    # 6. Twist uniqueness via det4(u0, u1, w, w'):
    #    - same pattern, adj (c=4): (4, 5, 5, 5, 5, 4) -> lo > 0
    #    - opp pattern, adj (c=4):  (4, 5, 1, 5, 1, 4) -> hi < 0
    #    - same pattern, diag (c=2): (4, 5, 5, 5, 5, 2) -> lo > 0? Let's check!
    d4_same_adj = det4_iv(tube_iv[4], tube_iv[5], tube_iv[5], tube_iv[5], tube_iv[5], tube_iv[4])
    d4_opp_adj = det4_iv(tube_iv[4], tube_iv[5], tube_iv[1], tube_iv[5], tube_iv[1], tube_iv[4])
    d4_same_diag = det4_iv(tube_iv[4], tube_iv[5], tube_iv[5], tube_iv[5], tube_iv[5], tube_iv[2])
    print(f"  d4_same_adj  = [{d4_same_adj[0]/S8:.6f}, {d4_same_adj[1]/S8:.6f}]")
    print(f"  d4_opp_adj   = [{d4_opp_adj[0]/S8:.6f}, {d4_opp_adj[1]/S8:.6f}]")
    print(f"  d4_same_diag = [{d4_same_diag[0]/S8:.6f}, {d4_same_diag[1]/S8:.6f}]")
    assert d4_same_adj[0] > 0, "d4_same_adj not > 0!"
    assert d4_opp_adj[1] < 0, "d4_opp_adj not < 0!"
    assert d4_same_diag[0] > 0 or d4_same_diag[1] < 0, "d4_same_diag contains 0!"
    print("[OK] Twist uniqueness det4 checks ALL strict!")

    # 7. L5 Gram-Schmidt alignment Frobenius ball check at scale S8:
    iv_z = to_iv8(Z_LO, Z_HI)
    iv_rho = to_iv8(rho_lo, rho_hi)
    iv_s = to_iv8(rho_lo / s2_hi, rho_hi / s2_lo)
    P_iv = [
        [iv_s, iv_s, iv_z],
        [ineg(iv_s), iv_s, iv_z],
        [ineg(iv_s), ineg(iv_s), iv_z],
        [iv_s, ineg(iv_s), iv_z],
        [iv_rho, (0, 0), ineg(iv_z)],
        [(0, 0), iv_rho, ineg(iv_z)],
        [ineg(iv_rho), (0, 0), ineg(iv_z)],
        [(0, 0), ineg(iv_rho), ineg(iv_z)],
        [(0, 0), (0, 0), (S8, S8)],
        [(0, 0), (0, 0), (-S8, -S8)],
    ]

    def t_iv(i: int, j: int):
        if i == j:
            return (S8, S8)
        return tube_iv[nodeOf10(i, j)]

    one = (S8, S8)
    t48, t58, t45 = t_iv(4, 8), t_iv(5, 8), t_iv(4, 5)
    u1_sq = isub(one, isq(t48))
    assert u1_sq[0] > 0
    norm_u1 = isqrt_pos(u1_sq)
    alpha = idiv_pos(isub(t45, imul(t48, t58)), norm_u1)
    gamma = t58
    beta_sq = isub(isub(one, isq(gamma)), isq(alpha))
    assert beta_sq[0] > 0
    beta = isqrt_pos(beta_sq)

    sum_sq = (0, 0)
    for i in range(10):
        if i == 8:
            d2 = (0, 0)
        elif i == 9:
            # ||g(y9) - (0,0,-1)||^2 = ||y9 + y8||^2 = 2 + 2*<y8, y9> <= 2 * 10^-7 = 20 / S8
            d2 = (0, 20)
        else:
            ti8, ti4, ti5 = t_iv(i, 8), t_iv(i, 4), t_iv(i, 5)
            c3 = ti8
            if i == 4:
                c1, c2 = norm_u1, (0, 0)
            elif i == 5:
                c1, c2 = alpha, beta
            else:
                c1 = idiv_pos(isub(ti4, imul(t48, ti8)), norm_u1)
                c2 = idiv_pos(isub(isub(ti5, imul(alpha, c1)), imul(gamma, c3)), beta)
            d2 = iadd(iadd(isq(isub(c1, P_iv[i][0])), isq(isub(c2, P_iv[i][1]))), isq(isub(c3, P_iv[i][2])))
        sum_sq = iadd(sum_sq, d2)
    # R = 1/500 => R^2 = 1/250000 = 400 / 10^8
    print(f"[OK] L5 sum ||g(y_i) - P_i||^2 <= {sum_sq[1]} / 10^8 = {sum_sq[1]/S8:.3e} <= (1/500)^2 = {400/S8:.3e}")
    assert sum_sq[1] <= 400, f"L5 sum_sq[1]={sum_sq[1]} > 400!"

    # Emit RigidityL45Data.lean
    lines = [
        "import ThomsonN10.StageB.LocalMinL6Data",
        "",
        "/-!",
        "# Thomson N = 10 Stage B — L4 Gram Rigidity & L5 Gram-Schmidt Alignment Data",
        "",
        "Auto-generated by `numerics/bounds/export_lean_l45.py`.",
        "All interval tables use exact scale-`10^8` (`Iv8`) integer arithmetic verified by `decide +kernel`.",
        "-/",
        "",
        "set_option maxHeartbeats 8000000",
        "set_option maxRecDepth 200000",
        "",
        "namespace ThomsonN10.StageB.RigidityL45Data",
        "",
        "open ThomsonN10.StageB.LocalMinL6Data",
        "",
        "/-- Exact scale-`10^8` interval square (`x ∈ [lo, hi]/S8 ⟹ x^2 ∈ (i8Sq x)/S8`). -/",
        "def i8Sq (x : Iv8) : Iv8 :=",
        "  if x.lo ≤ 0 && 0 ≤ x.hi then",
        "    let m := max (-x.lo) x.hi",
        "    ⟨0, -Int.ediv (-(m * m)) S8⟩",
        "  else i8Mul x x",
        "",
        "/-- Exact scale-`10^8` interval division `x / y` (sound whenever `0 < y.lo`). -/",
        "def i8DivPos (x y : Iv8) : Iv8 :=",
        "  let a1 := Int.ediv (x.lo * S8) y.lo",
        "  let a2 := Int.ediv (x.lo * S8) y.hi",
        "  let a3 := Int.ediv (x.hi * S8) y.lo",
        "  let a4 := Int.ediv (x.hi * S8) y.hi",
        "  let b1 := -Int.ediv (-(x.lo * S8)) y.lo",
        "  let b2 := -Int.ediv (-(x.lo * S8)) y.hi",
        "  let b3 := -Int.ediv (-(x.hi * S8)) y.lo",
        "  let b4 := -Int.ediv (-(x.hi * S8)) y.hi",
        "  ⟨min (min a1 a2) (min a3 a4), max (max b1 b2) (max b3 b4)⟩",
        "",
        "/-- Exact scale-`10^8` interval square root (sound whenever `0 < x.lo`). -/",
        "def i8SqrtPos (x : Iv8) : Iv8 :=",
        "  let lo : ℤ := (Nat.sqrt (x.lo.toNat * S8.toNat) : ℤ)",
        "  let h0 : ℕ := Nat.sqrt (x.hi.toNat * S8.toNat)",
        "  let hi : ℤ := if h0 * h0 < x.hi.toNat * S8.toNat then (h0 + 1 : ℤ) else (h0 : ℤ)",
        "  ⟨lo, hi⟩",
        "",
        "def i8Det3 (a b c : Iv8) : Iv8 :=",
        "  let one : Iv8 := ⟨S8, S8⟩",
        "  let t1 := i8Add one (i8Scale 2 (i8Mul (i8Mul a b) c))",
        "  let t2 := i8Add (i8Add (i8Sq a) (i8Sq b)) (i8Sq c)",
        "  i8Sub t1 t2",
        "",
        "def i8Det4 (g01 g02 g03 g12 g13 g23 : Iv8) : Iv8 :=",
        "  let one : Iv8 := ⟨S8, S8⟩",
        "  let s2 := i8Add (i8Add (i8Sq g01) (i8Sq g02))",
        "    (i8Add (i8Sq g03) (i8Add (i8Sq g12) (i8Add (i8Sq g13) (i8Sq g23))))",
        "  let s3 := i8Add (i8Add (i8Mul (i8Mul g01 g02) g12) (i8Mul (i8Mul g01 g03) g13))",
        "    (i8Add (i8Mul (i8Mul g02 g03) g23) (i8Mul (i8Mul g12 g13) g23))",
        "  let p01_23 := i8Mul g01 g23",
        "  let p02_13 := i8Mul g02 g13",
        "  let p03_12 := i8Mul g03 g12",
        "  let s4a := i8Add (i8Sq p01_23) (i8Add (i8Sq p02_13) (i8Sq p03_12))",
        "  let s4b := i8Add (i8Mul p01_23 p02_13) (i8Add (i8Mul p01_23 p03_12) (i8Mul p02_13 p03_12))",
        "  i8Sub (i8Add (i8Add (i8Sub one s2) (i8Scale 2 s3)) s4a) (i8Scale 2 s4b)",
        "",
        "/-- Scale-`10^8` intervals containing the 7 inner-product tubes of `gyroSqDip z` on `[zStarLo, zStarHi]`. -/",
        "def tubeIv : ℕ → Iv8",
    ]
    for k, (lo, hi) in enumerate(tube_iv):
        pat = "_" if k == 6 else str(k)
        lines.append(f"  | {pat} => ⟨{lo}, {hi}⟩")

    lines += [
        "",
        "/-! ## Rational Bridge Checks: Exact `gyroSqDip` Tubes Lie Inside `tubeIv k` -/",
        "theorem tubeIv_bridge_ok :",
        "    ((tubeIv 0).lo : ℚ) / 100000000 ≤ -1 ∧ -1 + 1 / 10000000 ≤ ((tubeIv 0).hi : ℚ) / 100000000 ∧",
        "    ((tubeIv 1).lo : ℚ) / 100000000 ≤ -((1 - zStarLo ^ 2) * s2Hi / 2 + zStarHi ^ 2) - 1 / 20000 ∧",
        "    -((1 - zStarHi ^ 2) * s2Lo / 2 + zStarLo ^ 2) + 1 / 20000 ≤ ((tubeIv 1).hi : ℚ) / 100000000 ∧",
        "    ((tubeIv 2).lo : ℚ) / 100000000 ≤ (2 * zStarLo ^ 2 - 1) - 1 / 20000 ∧",
        "    (2 * zStarHi ^ 2 - 1) + 1 / 20000 ≤ ((tubeIv 2).hi : ℚ) / 100000000 ∧",
        "    ((tubeIv 3).lo : ℚ) / 100000000 ≤ -zStarHi - 1 / 20000 ∧",
        "    -zStarLo + 1 / 20000 ≤ ((tubeIv 3).hi : ℚ) / 100000000 ∧",
        "    ((tubeIv 4).lo : ℚ) / 100000000 ≤ zStarLo ^ 2 - 1 / 20000 ∧",
        "    zStarHi ^ 2 + 1 / 20000 ≤ ((tubeIv 4).hi : ℚ) / 100000000 ∧",
        "    ((tubeIv 5).lo : ℚ) / 100000000 ≤ ((1 - zStarHi ^ 2) * s2Lo / 2 - zStarHi ^ 2) - 1 / 20000 ∧",
        "    ((1 - zStarLo ^ 2) * s2Hi / 2 - zStarLo ^ 2) + 1 / 20000 ≤ ((tubeIv 5).hi : ℚ) / 100000000 ∧",
        "    ((tubeIv 6).lo : ℚ) / 100000000 ≤ zStarLo - 1 / 20000 ∧",
        "    zStarHi + 1 / 20000 ≤ ((tubeIv 6).hi : ℚ) / 100000000 := by",
        "  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>",
        "    norm_num [tubeIv, zStarLo, zStarHi, s2Lo, s2Hi]",
        "",
        "/-! ## L4 Kernel-Verified Gram `det3` / `det4` Rigidity Certificates -/",
        "",
        "def checkTubeDisjoint : Bool :=",
        "  ((List.range 6).all fun k => decide ((tubeIv k).hi < (tubeIv (k + 1)).lo)) &&",
        "  decide (-80000000 < (tubeIv 1).lo)",
        "",
        "theorem checkTubeDisjoint_ok : checkTubeDisjoint = true := by decide +kernel",
        "",
        "theorem tubeIv_disjoint_ok :",
        "    (∀ k : Fin 6, (tubeIv k.1).hi < (tubeIv (k.1 + 1)).lo) ∧ -80000000 < (tubeIv 1).lo := by",
        "  have h := checkTubeDisjoint_ok",
        "  unfold checkTubeDisjoint at h",
        "  rw [Bool.and_eq_true, List.all_eq_true] at h",
        "  refine ⟨fun k => ?_, of_decide_eq_true h.2⟩",
        "  exact of_decide_eq_true (h.1 k.1 (List.mem_range.mpr k.2))",
        "",
        "def checkPRPairs : Bool :=",
        "  (List.range 7).all fun a => (List.range 7).all fun b =>",
        "    if 0 ≤ (i8Det3 (tubeIv 0) (tubeIv a) (tubeIv b)).hi then",
        "      (a == 3 && b == 6) || (a == 6 && b == 3)",
        "    else true",
        "",
        "theorem checkPRPairs_ok : checkPRPairs = true := by decide +kernel",
        "",
        "theorem pr_pairs_ok :",
        "    ∀ a b : Fin 7, 0 ≤ (i8Det3 (tubeIv 0) (tubeIv a.1) (tubeIv b.1)).hi →",
        "      (a.1 = 3 ∧ b.1 = 6) ∨ (a.1 = 6 ∧ b.1 = 3) := by",
        "  intro a b hdet",
        "  have h := checkPRPairs_ok",
        "  unfold checkPRPairs at h",
        "  rw [List.all_eq_true] at h",
        "  have ha := h a.1 (List.mem_range.mpr a.2)",
        "  rw [List.all_eq_true] at ha",
        "  have hb := ha b.1 (List.mem_range.mpr b.2)",
        "  simp only [hdet, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb",
        "  exact hb",
        "",
        "def checkUUTri : Bool :=",
        "  (List.range 7).all fun a => (List.range 7).all fun b => (List.range 7).all fun c =>",
        "    if 0 ≤ (i8Det3 (tubeIv 6) (tubeIv 6) (tubeIv a)).hi &&",
        "       0 ≤ (i8Det3 (tubeIv 6) (tubeIv 6) (tubeIv b)).hi &&",
        "       0 ≤ (i8Det3 (tubeIv 6) (tubeIv 6) (tubeIv c)).hi &&",
        "       0 ≤ (i8Det3 (tubeIv a) (tubeIv b) (tubeIv c)).hi &&",
        "       (i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 6) (tubeIv a) (tubeIv b) (tubeIv c)).lo ≤ 0 &&",
        "       0 ≤ (i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 6) (tubeIv a) (tubeIv b) (tubeIv c)).hi then",
        "      (a == 2 && b == 4 && c == 4) || (a == 4 && b == 2 && c == 4) || (a == 4 && b == 4 && c == 2)",
        "    else true",
        "",
        "theorem checkUUTri_ok : checkUUTri = true := by decide +kernel",
        "",
        "theorem uu_tri_ok :",
        "    ∀ a b c : Fin 7,",
        "      0 ≤ (i8Det3 (tubeIv 6) (tubeIv 6) (tubeIv a.1)).hi →",
        "      0 ≤ (i8Det3 (tubeIv 6) (tubeIv 6) (tubeIv b.1)).hi →",
        "      0 ≤ (i8Det3 (tubeIv 6) (tubeIv 6) (tubeIv c.1)).hi →",
        "      0 ≤ (i8Det3 (tubeIv a.1) (tubeIv b.1) (tubeIv c.1)).hi →",
        "      (i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 6) (tubeIv a.1) (tubeIv b.1) (tubeIv c.1)).lo ≤ 0 →",
        "      0 ≤ (i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 6) (tubeIv a.1) (tubeIv b.1) (tubeIv c.1)).hi →",
        "      (a.1 = 2 ∧ b.1 = 4 ∧ c.1 = 4) ∨ (a.1 = 4 ∧ b.1 = 2 ∧ c.1 = 4) ∨ (a.1 = 4 ∧ b.1 = 4 ∧ c.1 = 2) := by",
        "  intro a b c h1 h2 h3 h4 h5 h6",
        "  have h := checkUUTri_ok",
        "  unfold checkUUTri at h",
        "  rw [List.all_eq_true] at h",
        "  have ha := h a.1 (List.mem_range.mpr a.2)",
        "  rw [List.all_eq_true] at ha",
        "  have hb := ha b.1 (List.mem_range.mpr b.2)",
        "  rw [List.all_eq_true] at hb",
        "  have hc := hb c.1 (List.mem_range.mpr c.2)",
        "  have hcond :",
        "      (decide (0 ≤ (i8Det3 (tubeIv 6) (tubeIv 6) (tubeIv a.1)).hi) &&",
        "       decide (0 ≤ (i8Det3 (tubeIv 6) (tubeIv 6) (tubeIv b.1)).hi) &&",
        "       decide (0 ≤ (i8Det3 (tubeIv 6) (tubeIv 6) (tubeIv c.1)).hi) &&",
        "       decide (0 ≤ (i8Det3 (tubeIv a.1) (tubeIv b.1) (tubeIv c.1)).hi) &&",
        "       decide ((i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 6) (tubeIv a.1) (tubeIv b.1) (tubeIv c.1)).lo ≤ 0) &&",
        "       decide (0 ≤ (i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 6) (tubeIv a.1) (tubeIv b.1) (tubeIv c.1)).hi)) = true := by",
        "    simp [h1, h2, h3, h4, h5, h6]",
        "  simp only [hcond, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc",
        "  rcases hc with (⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩",
        "  · exact Or.inl ⟨ha, hb, hc⟩",
        "  · exact Or.inr (Or.inl ⟨ha, hb, hc⟩)",
        "  · exact Or.inr (Or.inr ⟨ha, hb, hc⟩)",
        "",
        "def checkUULDiag : Bool :=",
        "  (List.range 7).all fun a => (List.range 7).all fun b =>",
        "    if 0 ≤ (i8Det3 (tubeIv 6) (tubeIv 3) (tubeIv a)).hi &&",
        "       0 ≤ (i8Det3 (tubeIv 6) (tubeIv 3) (tubeIv b)).hi &&",
        "       0 ≤ (i8Det3 (tubeIv 2) (tubeIv a) (tubeIv b)).hi &&",
        "       (i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 3) (tubeIv 2) (tubeIv a) (tubeIv b)).lo ≤ 0 &&",
        "       0 ≤ (i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 3) (tubeIv 2) (tubeIv a) (tubeIv b)).hi then",
        "      (a == 1 && b == 5) || (a == 5 && b == 1) || (a == 1 && b == 6) || (a == 6 && b == 1)",
        "    else true",
        "",
        "theorem checkUULDiag_ok : checkUULDiag = true := by decide +kernel",
        "",
        "theorem uul_diag_ok :",
        "    ∀ a b : Fin 7,",
        "      0 ≤ (i8Det3 (tubeIv 6) (tubeIv 3) (tubeIv a.1)).hi →",
        "      0 ≤ (i8Det3 (tubeIv 6) (tubeIv 3) (tubeIv b.1)).hi →",
        "      0 ≤ (i8Det3 (tubeIv 2) (tubeIv a.1) (tubeIv b.1)).hi →",
        "      (i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 3) (tubeIv 2) (tubeIv a.1) (tubeIv b.1)).lo ≤ 0 →",
        "      0 ≤ (i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 3) (tubeIv 2) (tubeIv a.1) (tubeIv b.1)).hi →",
        "      (a.1 = 1 ∧ b.1 = 5) ∨ (a.1 = 5 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 6) ∨ (a.1 = 6 ∧ b.1 = 1) := by",
        "  intro a b h1 h2 h3 h4 h5",
        "  have h := checkUULDiag_ok",
        "  unfold checkUULDiag at h",
        "  rw [List.all_eq_true] at h",
        "  have ha := h a.1 (List.mem_range.mpr a.2)",
        "  rw [List.all_eq_true] at ha",
        "  have hb := ha b.1 (List.mem_range.mpr b.2)",
        "  have hcond :",
        "      (decide (0 ≤ (i8Det3 (tubeIv 6) (tubeIv 3) (tubeIv a.1)).hi) &&",
        "       decide (0 ≤ (i8Det3 (tubeIv 6) (tubeIv 3) (tubeIv b.1)).hi) &&",
        "       decide (0 ≤ (i8Det3 (tubeIv 2) (tubeIv a.1) (tubeIv b.1)).hi) &&",
        "       decide ((i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 3) (tubeIv 2) (tubeIv a.1) (tubeIv b.1)).lo ≤ 0) &&",
        "       decide (0 ≤ (i8Det4 (tubeIv 6) (tubeIv 6) (tubeIv 3) (tubeIv 2) (tubeIv a.1) (tubeIv b.1)).hi)) = true := by",
        "    simp [h1, h2, h3, h4, h5]",
        "  simp only [hcond, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb",
        "  rcases hb with ((h' | h') | h') | h'",
        "  · exact Or.inl h'",
        "  · exact Or.inr (Or.inl h')",
        "  · exact Or.inr (Or.inr (Or.inl h'))",
        "  · exact Or.inr (Or.inr (Or.inr h'))",
        "",
        "def checkU012W : Bool :=",
        "  (List.range 7).all fun a => (List.range 7).all fun b => (List.range 7).all fun c =>",
        "    if ((a == 1 && c == 5) || (a == 5 && c == 1) || (a == 1 && c == 6) || (a == 6 && c == 1)) &&",
        "       (b == 1 || b == 5 || b == 6) &&",
        "       (i8Det4 (tubeIv 4) (tubeIv 2) (tubeIv a) (tubeIv 4) (tubeIv b) (tubeIv c)).lo ≤ 0 &&",
        "       0 ≤ (i8Det4 (tubeIv 4) (tubeIv 2) (tubeIv a) (tubeIv 4) (tubeIv b) (tubeIv c)).hi then",
        "      (a == 1 && b == 1 && c == 5) || (a == 1 && b == 5 && c == 5) ||",
        "      (a == 5 && b == 1 && c == 1) || (a == 5 && b == 5 && c == 1)",
        "    else true",
        "",
        "theorem checkU012W_ok : checkU012W = true := by decide +kernel",
        "",
        "theorem u012w_ok :",
        "    ∀ a b c : Fin 7,",
        "      ((a.1 = 1 ∧ c.1 = 5) ∨ (a.1 = 5 ∧ c.1 = 1) ∨ (a.1 = 1 ∧ c.1 = 6) ∨ (a.1 = 6 ∧ c.1 = 1)) →",
        "      (b.1 = 1 ∨ b.1 = 5 ∨ b.1 = 6) →",
        "      (i8Det4 (tubeIv 4) (tubeIv 2) (tubeIv a.1) (tubeIv 4) (tubeIv b.1) (tubeIv c.1)).lo ≤ 0 →",
        "      0 ≤ (i8Det4 (tubeIv 4) (tubeIv 2) (tubeIv a.1) (tubeIv 4) (tubeIv b.1) (tubeIv c.1)).hi →",
        "      (a.1 = 1 ∧ b.1 = 1 ∧ c.1 = 5) ∨ (a.1 = 1 ∧ b.1 = 5 ∧ c.1 = 5) ∨",
        "      (a.1 = 5 ∧ b.1 = 1 ∧ c.1 = 1) ∨ (a.1 = 5 ∧ b.1 = 5 ∧ c.1 = 1) := by",
        "  intro a b c hac hb hlo hhi",
        "  have h := checkU012W_ok",
        "  unfold checkU012W at h",
        "  rw [List.all_eq_true] at h",
        "  have ha := h a.1 (List.mem_range.mpr a.2)",
        "  rw [List.all_eq_true] at ha",
        "  have hbb := ha b.1 (List.mem_range.mpr b.2)",
        "  rw [List.all_eq_true] at hbb",
        "  have hc := hbb c.1 (List.mem_range.mpr c.2)",
        "  have hcond1 : ((a.1 == 1 && c.1 == 5) || (a.1 == 5 && c.1 == 1) ||",
        "                 (a.1 == 1 && c.1 == 6) || (a.1 == 6 && c.1 == 1)) = true := by",
        "    rcases hac with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]",
        "  have hcond2 : (b.1 == 1 || b.1 == 5 || b.1 == 6) = true := by",
        "    rcases hb with h1 | h1 | h1 <;> simp [h1]",
        "  have hcond :",
        "      (((a.1 == 1 && c.1 == 5) || (a.1 == 5 && c.1 == 1) ||",
        "        (a.1 == 1 && c.1 == 6) || (a.1 == 6 && c.1 == 1)) &&",
        "       (b.1 == 1 || b.1 == 5 || b.1 == 6) &&",
        "       decide ((i8Det4 (tubeIv 4) (tubeIv 2) (tubeIv a.1) (tubeIv 4) (tubeIv b.1) (tubeIv c.1)).lo ≤ 0) &&",
        "       decide (0 ≤ (i8Det4 (tubeIv 4) (tubeIv 2) (tubeIv a.1) (tubeIv 4) (tubeIv b.1) (tubeIv c.1)).hi)) = true := by",
        "    simp [hcond1, hcond2, hlo, hhi]",
        "  simp only [hcond, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc",
        "  rcases hc with ((⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩) | ⟨⟨ha, hb⟩, hc⟩",
        "  · exact Or.inl ⟨ha, hb, hc⟩",
        "  · exact Or.inr (Or.inl ⟨ha, hb, hc⟩)",
        "  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hc⟩))",
        "  · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hc⟩))",
        "",
        "theorem twist_ok :",
        "    0 < (i8Det4 (tubeIv 4) (tubeIv 5) (tubeIv 5) (tubeIv 5) (tubeIv 5) (tubeIv 4)).lo ∧",
        "    (i8Det4 (tubeIv 4) (tubeIv 5) (tubeIv 1) (tubeIv 5) (tubeIv 1) (tubeIv 4)).hi < 0 ∧",
        ("    0 < (i8Det4 (tubeIv 4) (tubeIv 5) (tubeIv 5) (tubeIv 5) (tubeIv 5) (tubeIv 2)).lo := by"
         if d4_same_diag[0] > 0 else
         "    (i8Det4 (tubeIv 4) (tubeIv 5) (tubeIv 5) (tubeIv 5) (tubeIv 5) (tubeIv 2)).hi < 0 := by"),
        "  decide +kernel",
        "",
        "/-! ## L5 Kernel-Verified Explicit Gram-Schmidt Frobenius Ball Certificate -/",
        "",
        "def l5_tIv (i j : ℕ) : Iv8 := if i == j then ⟨S8, S8⟩ else tubeIv (nodeOf10 i j)",
        "def l5_t48 : Iv8 := l5_tIv 4 8",
        "def l5_t58 : Iv8 := l5_tIv 5 8",
        "def l5_t45 : Iv8 := l5_tIv 4 5",
        "def l5_u1Sq : Iv8 := i8Sub ⟨S8, S8⟩ (i8Sq l5_t48)",
        "def l5_normU1 : Iv8 := i8SqrtPos l5_u1Sq",
        "def l5_alpha : Iv8 := i8DivPos (i8Sub l5_t45 (i8Mul l5_t48 l5_t58)) l5_normU1",
        "def l5_betaSq : Iv8 := i8Sub (i8Sub ⟨S8, S8⟩ (i8Sq l5_t58)) (i8Sq l5_alpha)",
        "def l5_beta : Iv8 := i8SqrtPos l5_betaSq",
        "",
        "def l5_c1 (i : ℕ) : Iv8 :=",
        "  if i == 4 then l5_normU1",
        "  else if i == 5 then l5_alpha",
        "  else i8DivPos (i8Sub (l5_tIv i 4) (i8Mul l5_t48 (l5_tIv i 8))) l5_normU1",
        "",
        "def l5_c2 (i : ℕ) : Iv8 :=",
        "  if i == 4 then ⟨0, 0⟩",
        "  else if i == 5 then l5_beta",
        "  else i8DivPos (i8Sub (i8Sub (l5_tIv i 5) (i8Mul l5_alpha (l5_c1 i))) (i8Mul l5_t58 (l5_tIv i 8))) l5_beta",
        "",
        "def l5_c3 (i : ℕ) : Iv8 := l5_tIv i 8",
        "",
        "def l5_d2 (i : ℕ) : Iv8 :=",
        "  if i == 8 then ⟨0, 0⟩",
        "  else if i == 9 then ⟨0, 20⟩",
        "  else i8Add (i8Add (i8Sq (i8Sub (l5_c1 i) (ivP i 0))) (i8Sq (i8Sub (l5_c2 i) (ivP i 1))))",
        "    (i8Sq (i8Sub (l5_c3 i) (ivP i 2)))",
        "",
        "def l5_frobSq : Iv8 :=",
        "  (List.range 10).foldl (fun acc i => i8Add acc (l5_d2 i)) ⟨0, 0⟩",
        "",
        "theorem l5_gs_ok :",
        "    0 < l5_u1Sq.lo ∧ 0 < l5_normU1.lo ∧ 0 < l5_betaSq.lo ∧ 0 < l5_beta.lo ∧",
        "    l5_frobSq.hi ≤ 400 := by",
        "  decide +kernel",
        "",
        "end ThomsonN10.StageB.RigidityL45Data",
        "",
    ]
    OUT.write_text("\n".join(lines))
    print(f"Wrote {OUT} ({OUT.stat().st_size / 1024:.1f} KB)")


if __name__ == "__main__":
    main()
