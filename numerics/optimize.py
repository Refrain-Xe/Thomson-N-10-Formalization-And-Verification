"""Global numerical optimisation for the Thomson problem, N = 10.

Finds the minimum of the Coulomb energy E(x) = sum_{i<j} 1/||x_i - x_j|| over configurations
of 10 distinct points on the unit sphere, by multi-start local optimisation (>= 40 random
starts, fixed seed, so the run is reproducible). The best configuration found is polished to
tight tolerance and written to reference_config.json with 17 significant digits.

The script finally asserts |E_best - 32.71694946| < 1e-6 and exits with code 1 if that fails
(the known literature minimum for N = 10, attained by the D4d gyroelongated square bipyramid).
The reference energy is loaded at start-up from thomson-workflow/data/energies.json (the
three-source verified source of truth) when that file is reachable, with the documented
in-repo constant as a cross-checked fallback.
That assertion lives in `acceptance_gate`, which `--selftest` also exercises as a negative
control: fed a deliberately wrong reference (true value +- 0.5) the gate MUST exit(1);
--selftest exits 0 with PASS only when the assertion fired as required.

Run:  python3 optimize.py               (real run, from the numerics/ directory)
      python3 optimize.py --selftest    (negative control of the acceptance assertion)
"""
from __future__ import annotations

import json
import os
import sys

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from energy import coulomb_energy  # noqa: E402

N = 10
N_STARTS = 64  # random starts (>= 40 required by the acceptance standard)
SEED = 20261002
TOLERANCE = 1e-6

# Reference energy E_1(10) = 32.716949460. Single source of truth (three-source verified:
# Wikipedia, Wales-Ulker CCD, Deeter, plus independent local recompute; status "confirmed";
# highPrecision 32.716949460148): thomson-workflow/data/energies.json, two directories up.
# The constant below is only the fallback for standalone clones of this repository; whenever
# energies.json is reachable it is loaded from there, and a mismatch with the fallback aborts
# the run instead of silently picking a side (energies.json wins disputes, and a change there
# is a human decision, cf. the N=11 erratum recorded in that file).
REFERENCE_ENERGY_FALLBACK = 32.71694946  # literature minimum E_1(10), Erber & Hockney / Wales & Ulker
ENERGIES_JSON = os.path.normpath(os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "..", "..",
    "thomson-workflow", "data", "energies.json"))


def load_reference_energy():
    """Return (value, source) for the reference energy E_1(N), preferring the verified
    energies.json over the in-repo fallback constant."""
    if os.path.exists(ENERGIES_JSON):
        with open(ENERGIES_JSON) as f:
            entry = json.load(f)["energies"][str(N)]
        value = float(entry["value"])
        if abs(value - REFERENCE_ENERGY_FALLBACK) > 5e-13:
            raise SystemExit(
                f"CONFLICT: {ENERGIES_JSON} lists E_1({N}) = {entry['value']} (status "
                f"{entry.get('status', '?')}), but this script's fallback constant is "
                f"{REFERENCE_ENERGY_FALLBACK}. energies.json is the source of truth: "
                "reconcile the two by hand instead of running against a stale reference.")
        return value, ENERGIES_JSON
    return REFERENCE_ENERGY_FALLBACK, None


REFERENCE_ENERGY, REFERENCE_ENERGY_SOURCE = load_reference_energy()


def points_from_angles(p):
    """Map 2n angles (theta_1..theta_n, phi_1..phi_n) to n unit vectors."""
    th = p[:N]
    ph = p[N:]
    return np.stack([np.sin(th) * np.cos(ph), np.sin(th) * np.sin(ph), np.cos(th)], axis=1)


def energy_and_grad_angles(p):
    """Coulomb energy and its gradient w.r.t. the angle parametrisation."""
    X = points_from_angles(p)
    diff = X[:, None, :] - X[None, :, :]
    d3 = np.sum(diff * diff, axis=-1) ** 1.5  # ||x_i - x_j||^3, 0 on the diagonal
    np.fill_diagonal(d3, np.inf)
    G = -diff / d3[:, :, None]                # dE/dx_i = sum_j -(x_i - x_j)/d_ij^3
    gX = np.sum(G, axis=1)                    # summed over j (diagonal is 0)
    th = p[:N]
    ph = p[N:]
    st, ct, sp, cp = np.sin(th), np.cos(th), np.sin(ph), np.cos(ph)
    dxdth = np.stack([ct * cp, ct * sp, -st], axis=1)
    dxdph = np.stack([-st * sp, st * cp, np.zeros(N)], axis=1)
    return coulomb_energy(X), np.concatenate([np.sum(gX * dxdth, axis=1),
                                              np.sum(gX * dxdph, axis=1)])


def local_minimise(p0):
    """One local minimisation from the angle vector p0; returns (energy, points)."""
    res = minimize(energy_and_grad_angles, p0, jac=True, method="L-BFGS-B",
                   options={"maxiter": 20000, "ftol": 1e-16, "gtol": 1e-14})
    X = points_from_angles(res.x)

    # Polish on the sphere with SLSQP over Cartesian coordinates + norm constraints.
    def cart_E_and_grad(flat):
        Y = flat.reshape(N, 3)
        diff = Y[:, None, :] - Y[None, :, :]
        d2 = np.sum(diff * diff, axis=-1)          # ||x_i - x_j||^2
        np.fill_diagonal(d2, np.inf)               # so that the diagonal never contributes
        d3 = d2 ** 1.5                             # ||x_i - x_j||^3, for the gradient
        inv_d = 1.0 / np.sqrt(d2)
        g = np.sum(-diff / d3[:, :, None], axis=1)  # dE/dx_i = sum_j -(x_i - x_j)/d_ij^3
        return float(np.sum(inv_d) / 2.0), g.ravel()

    def con_fun(flat):
        return np.sum(flat.reshape(N, 3) ** 2, axis=1) - 1.0

    def con_jac(flat):
        J = np.zeros((N, N * 3))
        for i in range(N):
            J[i, 3 * i:3 * i + 3] = 2.0 * flat[3 * i:3 * i + 3]
        return J

    cons = [{"type": "eq", "fun": con_fun, "jac": con_jac}]
    flat, E_cur = X.ravel(), coulomb_energy(X)
    for _ in range(8):  # re-run SLSQP from its own output until the energy stops improving
        res2 = minimize(cart_E_and_grad, flat, jac=True, method="SLSQP", constraints=cons,
                        options={"maxiter": 3000, "ftol": 1e-18})
        Y = res2.x.reshape(N, 3)
        E_new = coulomb_energy(Y)
        if E_new > E_cur - 1e-16:
            break
        flat, E_cur = res2.x, E_new
    Y = flat.reshape(N, 3)
    E = coulomb_energy(Y)
    return (E, Y) if E <= coulomb_energy(X) else (coulomb_energy(X), X)


def canonical_orientation(Y):
    """Rotate (an isometry, so the energy is unchanged) so that the configuration is in the
    canonical frame of the D4d family: antipodal pair on the z-axis, the square at positive
    height has vertices at angles pi/4 + k*pi/2. Returns the rotated points."""
    Y = np.array(Y, dtype=float)
    diff = Y[:, None, :] - Y[None, :, :]
    d2 = np.sum(diff * diff, axis=-1)
    np.fill_diagonal(d2, -1.0)
    i, j = np.unravel_index(np.argmax(d2), d2.shape)  # the most distant (antipodal) pair
    a = Y[i] / np.linalg.norm(Y[i])
    # Rodrigues rotation sending a -> e3 = (0, 0, 1).
    e3 = np.array([0.0, 0.0, 1.0])
    v = np.cross(a, e3)
    s = np.linalg.norm(v)
    c = float(a @ e3)
    if s < 1e-12:
        R = np.eye(3) if c > 0 else np.diag([1.0, -1.0, -1.0])
    else:
        vx = np.array([[0.0, -v[2], v[1]], [v[2], 0.0, -v[0]], [-v[1], v[0], 0.0]])
        R = np.eye(3) + vx + vx @ vx * ((1.0 - c) / (s * s))
    Z = Y @ R.T
    # Fix which pole is north: the square of the gyroelongated bipyramid nearer each pole;
    # make the densest half (4 square vertices + pole) the upper one -- by symmetry either
    # choice is fine, so just orient so that the first non-pole point has positive height.
    heights = Z[:, 2]
    poles = np.argsort(-np.abs(heights))[:2]
    others = np.array([k for k in range(len(Z)) if k not in poles])
    if np.mean(heights[others]) < 0:
        Z = -Z  # rotate by pi about a horizontal axis (still an isometry)
    # Rotate about z so that a lower-square vertex sits at angle 0 (the upper square then
    # sits at +-pi/4 + k*pi/2 depending on the chirality found; both are O(3)-equivalent).
    non_poles = Z[np.abs(Z[:, 2]) < 0.99]
    lo = non_poles[non_poles[:, 2] < 0]
    if len(lo):
        ang = np.arctan2(lo[0, 1], lo[0, 0])
        c0, s0 = np.cos(-ang), np.sin(-ang)
        Rz = np.array([[c0, -s0, 0.0], [s0, c0, 0.0], [0.0, 0.0, 1.0]])
        Z = Z @ Rz.T
    return Z


def acceptance_gate(E: float, reference: float, tolerance: float) -> None:
    """The acceptance assertion: exit code 1 unless |E - reference| < tolerance.

    The single code path shared by the real run and --selftest, so the negative control
    exercises exactly the assertion the real run relies on (it is not vacuous)."""
    if not abs(E - reference) < tolerance:
        print(f"ACCEPTANCE FAILED: |E_best - {reference}| >= {tolerance}", file=sys.stderr)
        sys.exit(1)
    print(f"ACCEPTANCE OK: |E_best - {reference}| < {tolerance}")


def main():
    rng = np.random.default_rng(SEED)
    best_E, best_X = np.inf, None
    print(f"multi-start L-BFGS-B + SLSQP polish: {N_STARTS} random starts, seed {SEED}")
    for k in range(N_STARTS):
        p0 = np.concatenate([np.arccos(1 - 2 * rng.random(N)), 2 * np.pi * rng.random(N)])
        E, X = local_minimise(p0)
        if E < best_E:
            best_E, best_X = E, X
        if (k + 1) % 8 == 0 or k == 0:
            print(f"  start {k + 1:3d}/{N_STARTS}: best so far {best_E:.12f}")

    # Enforce exact normalisation and a canonical orientation of the reported configuration
    # (the rotation is an isometry; energies are recomputed afterwards, 17 significant digits).
    best_X = np.array([v / np.linalg.norm(v) for v in best_X])
    best_X = canonical_orientation(best_X)
    E_final = coulomb_energy(best_X)
    out = {
        "n": N,
        "energy": float(f"{E_final:.17g}"),
        "points": [[float(f"{c:.17g}") for c in row] for row in best_X],
        "energy_ref": REFERENCE_ENERGY,
        "energy_ref_source": ("thomson-workflow/data/energies.json" if REFERENCE_ENERGY_SOURCE
                              else "in-repo fallback (energies.json not found)"),
        "abs_deviation": abs(E_final - REFERENCE_ENERGY),
        "n_starts": N_STARTS,
        "seed": SEED,
        "note": "best of 64 random-start local optimisations; expected D4d gyroelongated "
                "square bipyramid (two squares at heights +-z, two poles)",
    }
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "reference_config.json"), "w") as f:
        json.dump(out, f, indent=2)
        f.write("\n")
    print(f"best energy  E = {E_final:.17g}")
    print(f"reference    E_ref = {REFERENCE_ENERGY} "
          f"(from {'energies.json' if REFERENCE_ENERGY_SOURCE else 'in-repo fallback'}), "
          f"|E - E_ref| = {abs(E_final - REFERENCE_ENERGY):.3e}")
    print("wrote reference_config.json")
    acceptance_gate(E_final, REFERENCE_ENERGY, TOLERANCE)


def selftest():
    """Negative control of the acceptance assertion (--selftest; no optimisation is re-run).

    Walks the very same `acceptance_gate` code path the real run uses, but against a
    deliberately wrong reference energy (true value - 0.5 and + 0.5): the assertion MUST
    trigger (exit code 1) for both, and the true pair must be accepted. Only then exit 0
    with PASS -- proving the acceptance gate genuinely rejects wrong values instead of
    passing vacuously. E_computed stands in for the optimiser's result: recomputed from
    the coordinates the real run wrote (reference_config.json) when that file exists,
    otherwise the reference value itself."""
    cfg = os.path.join(os.path.dirname(os.path.abspath(__file__)), "reference_config.json")
    if os.path.exists(cfg):
        with open(cfg) as f:
            pts = np.array(json.load(f)["points"], dtype=float)
        E_computed = coulomb_energy(pts)
        print(f"selftest: E recomputed from reference_config.json = {E_computed:.17g}")
    else:
        E_computed = REFERENCE_ENERGY
        print(f"selftest: no reference_config.json; E taken as the reference value "
              f"{REFERENCE_ENERGY}")
    for delta in (-0.5, 0.5):
        wrong = REFERENCE_ENERGY + delta
        try:
            acceptance_gate(E_computed, wrong, TOLERANCE)
        except SystemExit as exc:
            if exc.code != 1:
                raise
            print(f"selftest: gate correctly rejected the wrong reference {wrong} "
                  f"(delta {delta:+}) with exit code 1")
        else:
            print(f"SELFTEST FAILED: the gate ACCEPTED E = {E_computed:.17g} against the "
                  f"deliberately wrong reference {wrong} (delta {delta:+}); the acceptance "
                  "assertion did not trigger", file=sys.stderr)
            sys.exit(1)
    # Positive control: the very same gate must accept the true pair.
    acceptance_gate(E_computed, REFERENCE_ENERGY, TOLERANCE)
    print("PASS: the acceptance assertion rejects wrong references (|delta| = 0.5, both "
          "signs) and accepts the true one -- it has teeth")
    sys.exit(0)


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser(
        description="Global numerical optimisation for the Thomson problem, N = 10")
    ap.add_argument("--selftest", action="store_true",
                    help="negative control: run the acceptance assertion with a "
                         "deliberately wrong reference energy (true value +- 0.5); "
                         "exit 0 with PASS only if the assertion triggers")
    args = ap.parse_args()
    if args.selftest:
        selftest()
    else:
        main()
