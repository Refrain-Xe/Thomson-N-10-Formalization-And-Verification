"""Coulomb energy for the Thomson problem.

energy(X) = sum_{i<j} 1 / ||x_i - x_j||   for X an n x 3 array of points on the unit sphere.

This module is imported by optimize.py and family.py; it can also be run directly to
check the energy of a configuration stored in reference_config.json:

    python3 energy.py reference_config.json
"""
from __future__ import annotations

import json
import sys

import numpy as np


def coulomb_energy(X) -> float:
    """Return sum_{i<j} 1/||x_i - x_j|| for the n x 3 coordinates `X`."""
    X = np.asarray(X, dtype=float)
    if X.ndim != 2 or X.shape[1] != 3:
        raise ValueError(f"expected an n x 3 array, got shape {X.shape}")
    diff = X[:, None, :] - X[None, :, :]
    dist = np.sqrt(np.sum(diff * diff, axis=-1))
    # Zero the diagonal so that the strict upper triangle carries exactly the pairs i < j.
    np.fill_diagonal(dist, np.inf)
    return float(np.sum(1.0 / dist) / 2.0)


def gyro_sq_dip(z: float):
    """The D4d gyroelongated square bipyramid family, as an n = 10 configuration.

    Indices 0-3: upper square, radius sqrt(1 - z^2), angles pi/4 + k*pi/2, height z.
    Indices 4-7: lower square, radius sqrt(1 - z^2), angles k*pi/2, height -z.
    Index 8:     north pole (0, 0, 1).
    Index 9:     south pole (0, 0, -1).

    This is the Python twin of `gyroSqDip` in
    formal/lean/ComparatorChallenges/ThomsonN10.lean; the two must stay in sync.
    """
    if not 0.0 < z < 1.0:
        raise ValueError(f"z must lie in (0, 1), got {z}")
    r = np.sqrt(1.0 - z * z)
    pts = []
    for k in range(4):  # upper square, rotated by pi/4
        theta = np.pi / 4 + k * np.pi / 2
        pts.append([r * np.cos(theta), r * np.sin(theta), z])
    for k in range(4):  # lower square
        theta = k * np.pi / 2
        pts.append([r * np.cos(theta), r * np.sin(theta), -z])
    pts.append([0.0, 0.0, 1.0])   # index 8: north pole
    pts.append([0.0, 0.0, -1.0])  # index 9: south pole
    return np.array(pts)


if __name__ == "__main__":
    path = sys.argv[1] if len(sys.argv) > 1 else "reference_config.json"
    with open(path) as f:
        data = json.load(f)
    X = np.array(data["points"] if isinstance(data, dict) else data, dtype=float)
    print(f"{len(X)} points, Coulomb energy = {coulomb_energy(X):.17g}")
