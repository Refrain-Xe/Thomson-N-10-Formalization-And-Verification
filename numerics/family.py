"""One-dimensional optimisation of the D4d gyroelongated square bipyramid family.

The family gyroSqDip(z) (see energy.py, mirroring `gyroSqDip` in
formal/lean/ComparatorChallenges/ThomsonN10.lean) has a single parameter z in (0, 1): two
squares of radius sqrt(1 - z^2) at heights +-z, rotated by pi/4 against each other, plus a
pole at each of (0, 0, +-1). This script

  1. minimises the Coulomb energy of the family over z (bounded Brent + Newton polish),
  2. cross-checks the energy against the closed form
         E(z) = 2(2*sqrt(2)+1)/sqrt(1-z^2)
                + 8/sqrt((1-z^2)(2-sqrt(2)) + 4 z^2)
                + 8/sqrt((1-z^2)(2+sqrt(2)) + 4 z^2)
                + 8/sqrt(2-2z) + 8/sqrt(2+2z) + 1/2,
  3. verifies that the family minimum agrees with the global optimiser's best energy from
     reference_config.json (written by optimize.py), and that the reference configuration's
     pairwise-distance multiset matches the family configuration at z* (rotation-invariant
     geometric agreement), and
  4. prints the stationarity residual dE/dz(z*).

Run:  python3 family.py          (after optimize.py, from the numerics/ directory)
"""
from __future__ import annotations

import json
import os
import sys

import numpy as np
from scipy.optimize import minimize_scalar

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from energy import coulomb_energy, gyro_sq_dip  # noqa: E402

SQ2 = np.sqrt(2.0)


def family_energy_closed_form(z: float) -> float:
    """Closed form of the Coulomb energy of gyroSqDip(z), from the seven distance types:
    square sides (8x, sqrt(2) r), square diagonals (4x, 2r), near/far cross-square pairs
    (8x each), square-to-near-pole pairs (8x, sqrt(2-2z)), square-to-far-pole pairs
    (8x, sqrt(2+2z)), pole-pole (1x), with r = sqrt(1-z^2)."""
    r2 = 1.0 - z * z
    return float(2.0 * (2.0 * SQ2 + 1.0) / np.sqrt(r2)
                 + 8.0 / np.sqrt(r2 * (2.0 - SQ2) + 4.0 * z * z)
                 + 8.0 / np.sqrt(r2 * (2.0 + SQ2) + 4.0 * z * z)
                 + 8.0 / np.sqrt(2.0 - 2.0 * z)
                 + 8.0 / np.sqrt(2.0 + 2.0 * z)
                 + 0.5)


def family_energy(z: float) -> float:
    return coulomb_energy(gyro_sq_dip(z))


def dist_multiset(X):
    diff = np.asarray(X)[:, None, :] - np.asarray(X)[None, :, :]
    d2 = np.sqrt(np.sum(diff * diff, axis=-1))
    iu = np.triu_indices(len(X), k=1)
    return np.sort(d2[iu])


def main():
    # 1. minimise over z in (0, 1)
    res = minimize_scalar(family_energy, bounds=(1e-9, 1.0 - 1e-9), method="bounded",
                          options={"xatol": 1e-13})
    z = float(res.x)
    h = 1e-6  # Newton polish on the derivative (central differences)
    for _ in range(200):
        fp, f0, fm = family_energy(z + h), family_energy(z), family_energy(z - h)
        d1 = (fp - fm) / (2 * h)
        d2n = (fp - 2 * f0 + fm) / (h * h)
        step = d1 / d2n if d2n != 0 else 0.0
        z -= step
        if not 1e-9 < z < 1.0 - 1e-9:
            z = min(max(z, 1e-9), 1.0 - 1e-9)
            break
        if abs(step) < 1e-15:
            break
    E_fam = family_energy(z)
    d1 = (family_energy(z + h) - family_energy(z - h)) / (2 * h)
    print(f"family optimum:  z*  = {z:.17g}")
    print(f"                 E(z*) = {E_fam:.17g}")
    print(f"                 dE/dz(z*) = {d1:.3e}   (stationarity residual)")
    print(f"closed form at z*:      {family_energy_closed_form(z):.17g}  "
          f"(diff {abs(family_energy_closed_form(z) - E_fam):.2e})")

    # 2. agree with the global optimiser
    cfg_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "reference_config.json")
    if not os.path.exists(cfg_path):
        print("reference_config.json missing: run optimize.py first", file=sys.stderr)
        sys.exit(1)
    with open(cfg_path) as f:
        cfg = json.load(f)
    E_glob = coulomb_energy(np.array(cfg["points"]))
    gap = E_glob - E_fam
    print(f"global optimiser: E_glob = {E_glob:.17g}")
    print(f"energy gap E_glob - E(z*) = {gap:.3e}  (family <= global expected)")

    Xg, Xf = np.array(cfg["points"]), gyro_sq_dip(z)
    dm = np.max(np.abs(dist_multiset(Xg) - dist_multiset(Xf)))
    print(f"sorted pairwise distance profiles agree to {dm:.3e}")

    ok = abs(gap) < 1e-9 and dm < 1e-6 and abs(family_energy_closed_form(z) - E_fam) < 1e-9
    if not ok:
        print("FAMILY CHECK FAILED (tolerances: |gap| < 1e-9, distances < 1e-6, "
              "closed form < 1e-9)", file=sys.stderr)
        sys.exit(1)
    print("FAMILY CHECK OK: the D4d family optimum coincides with the global optimum "
          "found by multi-start optimisation")
    return z, E_fam


if __name__ == "__main__":
    main()
