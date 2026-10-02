import Mathlib

/-!
# Thomson problem for N = 10 — solution (placeholder, foundation stage)

This file will contain the proof of

* `thomson_ten_M0`       : every 10-point configuration has Coulomb energy at least `45 / 2 = 22.5`;
* `thomson_ten_M1`       : every 10-point configuration has Coulomb energy at least `517 / 16 = 32.3125`;
* `thomson_ten`          : some gyroelongated square bipyramid `gyroSqDip z`, `z ∈ (0, 1)`, is a
  global minimiser (numerically `z ≈ 0.422687424`, energy `≈ 32.716949460`);
* `thomson_ten_unique`   : every global minimiser is such a bipyramid up to a linear isometry of
  `ℝ³` and a relabelling of the points,

against the statements fixed in `ComparatorChallenges/ThomsonN10.lean`. That file also carries the
definitions (`R3`, `SphereConfig`, `coulombEnergy`, `cyl`, `gyroSqDip`) and the admissibility
lemmas (`gyroSqDip_injective`, `gyroSqDip_mem`) ported from the N = 7 repository; when real proof
content is added here, those definitions and lemmas must be restated in this file first,
byte-identical, exactly as the N = 7 package does (lines 1–310 of its solution and challenge
files coincide; `scripts/check.sh` then compares the elaborated statements).

Nothing is proved yet. Keep this file free of unproved declarations, compiler-trust escapes,
extra postulates, hidden values and metaprogramming: the token scan of `scripts/check.sh`
(step 2) is a raw text scan of this file and fails the whole check on any hit.

Planned structure (see `notes/strategy.md` at the repository root): a polynomial minorant of the
Coulomb potential interpolated at the inner products of `gyroSqDip z*`, a three-point semidefinite
identity (Cohn–Woo / KLT), slab splitting for the far-from-optimal configurations, and a rigidity
argument in a tubular neighbourhood of the candidate, with exact rational certificates checked in
the Lean kernel.
-/
