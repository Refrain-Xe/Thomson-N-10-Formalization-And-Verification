/-!
# Thomson N = 10 Stage B — Mathlib-Free Pure Integer Kernel Engine (`PolyKronCore`)

Contains all pure `Int`/`Nat`/`List`/`Array` definitions for:
- 1D integer polynomials, zero-Δ 1D Cholesky SOS, and Bernstein positivity (`BPiece.check`);
- 3D sparse integer polynomials (`Poly3`), bitshift Kronecker evaluators (`kev3Shift`, `kev3`),
  zero-Δ 3D Cholesky blocks (`CholPlainBlk`, `CholStdBlk`, `CholHarmBlk`), and `ℓ¹` bounds;
- Binary bit-trie (`Trie Int`) and fast 2D-Kronecker-at-fixed-`T` evaluators (`PolyKronFast`).

Importing zero Mathlib modules allows all 23 data and slice certificate modules to be compiled
and kernel-checked via `decide +kernel` with minimal memory and startup latency.
The real-valued semantics and soundness theorems live in `PolyKron.lean` and `PolyKronFast.lean`.
-/

namespace ThomsonN10.StageB.PolyKron

/-! ## Section 1: 1D Integer Polynomials & Exact Bernstein Check -/

def pevalZ : List Int → Int → Int
  | [], _ => 0
  | a :: as, y => a + y * pevalZ as y

def l1List (p : List Int) : Nat :=
  p.foldl (fun acc a => acc + a.natAbs) 0

def padd : List Int → List Int → List Int
  | [], q => q
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: padd as bs

def pscale (c : Int) (p : List Int) : List Int := p.map (c * ·)

def pneg (p : List Int) : List Int := p.map (- ·)

def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => padd (pscale a q) (0 :: pmul as q)

def ppow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => pmul p (ppow p n)

def chol1DPoly (cols : List (List Int)) : List Int :=
  cols.foldl (fun acc col => padd acc (pmul col col)) []

/-- Bernstein sum `∑_i β_i a^i b^(n-i)`. -/
def bernSum (a b : List Int) (n : Nat) : Nat → List Nat → List Int
  | _, [] => []
  | i, β :: bs =>
    padd (pscale (β : Int) (pmul (ppow a i) (ppow b (n - i)))) (bernSum a b n (i + 1) bs)

structure BPiece where
  u1 : Int
  u2 : Nat
  w1 : Int
  w2 : Nat
  Lam : Nat
  β : List Nat

def BPiece.diff (P : List Int) (c : BPiece) : List Int :=
  padd (pscale (c.Lam : Int) P)
    (pneg (bernSum [-c.u1, (c.u2 : Int)] [c.w1, -(c.w2 : Int)] (c.β.length - 1) 0 c.β))

def BPiece.check (P : List Int) (c : BPiece) : Bool :=
  0 < c.Lam && 0 < c.u2 && 0 < c.w2 && (c.diff P).all (· == 0)

/-! ## Section 2: 3D Sparse Polynomials & Bitshift Kronecker Evaluators -/

/-- Sparse 3-variable integer polynomial as a list of `(coeff, a, b, d)` meaning `c * u^a * v^b * t^d`. -/
abbrev Poly3 := List (Int × Nat × Nat × Nat)

/-- Fast GMP Kronecker evaluation of `p` at `(2^eu, 2^ev, 2^et)` using `Nat.shiftLeft 1`. -/
def kev3Shift (eu ev et : Nat) (p : Poly3) : Int :=
  p.foldl (fun acc x => acc + x.1 * ((Nat.shiftLeft 1 (eu * x.2.1 + ev * x.2.2.1 + et * x.2.2.2) : Nat) : Int)) 0

/-- Fast GMP Kronecker evaluation of `p` at `(2^w, 2^(w*D), 2^(w*D*D))` using `Nat.shiftLeft 1`. -/
def kev3 (w D : Nat) (p : Poly3) : Int :=
  p.foldl (fun acc x => acc + x.1 * ((Nat.shiftLeft 1 (w * (x.2.1 + D * x.2.2.1 + D * D * x.2.2.2)) : Nat) : Int)) 0

/-- ℓ¹ coefficient bound of a sparse 3D polynomial. -/
def l1Poly3 (p : Poly3) : Nat :=
  p.foldl (fun acc x => acc + x.1.natAbs) 0

/-! ## Section 3: Zero-Δ Cholesky 3D SOS Blocks (Plain & `S₃` Standard Irrep) -/

/-- A plain zero-Δ Cholesky SOS block `mult * mp(u,v,t) * ∑_q (∑_i col[i] * basis[i](u,v,t))²`. -/
structure CholPlainBlk where
  mult : Nat
  mp : Poly3
  basis : Array Poly3
  cols : Array (List (Nat × Int))

def cholPlainKev (w D : Nat) (blk : CholPlainBlk) : Int :=
  let bvals := blk.basis.map (kev3 w D)
  let sumSq := blk.cols.foldl (fun acc col =>
    let s := col.foldl (fun a x => a + x.2 * bvals.getD x.1 0) 0
    acc + s * s) 0
  (blk.mult : Int) * kev3 w D blk.mp * sumSq

def cholPlainKevShift (eu ev et : Nat) (blk : CholPlainBlk) : Int :=
  let bvals := blk.basis.map (kev3Shift eu ev et)
  let sumSq := blk.cols.foldl (fun acc col =>
    let s := col.foldl (fun a x => a + x.2 * bvals.getD x.1 0) 0
    acc + s * s) 0
  (blk.mult : Int) * kev3Shift eu ev et blk.mp * sumSq

/-- An `S₃` standard-irrep zero-Δ Cholesky SOS block:
`mp(u,v,t) * ∑_q ((∑_i col[i] * e1[i])² + 3 * (∑_i col[i] * e2[i])²)`. -/
structure CholStdBlk where
  mp : Poly3
  e1 : Array Poly3
  e2 : Array Poly3
  cols : Array (List (Nat × Int))

def cholStdKev (w D : Nat) (blk : CholStdBlk) : Int :=
  let v1 := blk.e1.map (kev3 w D)
  let v2 := blk.e2.map (kev3 w D)
  let sumSq := blk.cols.foldl (fun acc col =>
    let s1 := col.foldl (fun a x => a + x.2 * v1.getD x.1 0) 0
    let s2 := col.foldl (fun a x => a + x.2 * v2.getD x.1 0) 0
    acc + s1 * s1 + 3 * (s2 * s2)) 0
  kev3 w D blk.mp * sumSq

/-- Compute upper bound on ℓ¹ coefficient norm of a `CholPlainBlk`. -/
def cholPlainL1 (blk : CholPlainBlk) : Nat :=
  let bl1 := blk.basis.map l1Poly3
  let sumSq := blk.cols.foldl (fun acc col =>
    let s := col.foldl (fun a x => a + x.2.natAbs * bl1.getD x.1 0) 0
    acc + s * s) 0
  blk.mult * l1Poly3 blk.mp * sumSq

/-- Compute upper bound on ℓ¹ coefficient norm of a `CholStdBlk`. -/
def cholStdL1 (blk : CholStdBlk) : Nat :=
  let l1_1 := blk.e1.map l1Poly3
  let l1_2 := blk.e2.map l1Poly3
  let sumSq := blk.cols.foldl (fun acc col =>
    let s1 := col.foldl (fun a x => a + x.2.natAbs * l1_1.getD x.1 0) 0
    let s2 := col.foldl (fun a x => a + x.2.natAbs * l1_2.getD x.1 0) 0
    acc + (s1 * s1 + 3 * (s2 * s2))) 0
  l1Poly3 blk.mp * sumSq

/-! ## Section 4: Zero-Δ Cholesky Harmonic Blocks (`q3Z`, `q3L1`, `CholHarmBlk`) -/

/-- Exact integer evaluation of `Q3 k` at `(U, V, T) ∈ ℤ³`. -/
def q3Z : Nat → Int → Int → Int → Int
  | 0, _, _, _ => 1
  | 1, u, v, t => t - u * v
  | k + 2, u, v, t =>
      2 * (t - u * v) * q3Z (k + 1) u v t - (1 - u * u) * (1 - v * v) * q3Z k u v t

/-- ℓ¹ coefficient bound of `Q3 k(u, v, t)`. -/
def q3L1 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | k + 2 => 4 * q3L1 (k + 1) + 4 * q3L1 k

/-- A harmonic zero-Δ Cholesky block of order `k` with `m` monomial degrees `0..m-1`.
Each column `col` is a sparse list of `(a, c)` meaning `∑ c * u^a`. -/
structure CholHarmBlk where
  k : Nat
  m : Nat
  cols : Array (List (Nat × Int))

/-- Ultra-fast bitshift Kronecker evaluation of a `CholHarmBlk` at `(2^eu, 2^ev, 2^et)`. -/
def harmColKevShift (e : Nat) (col : List (Nat × Int)) : Int :=
  col.foldl (fun acc p => acc + p.2 * ((Nat.shiftLeft 1 (e * p.1) : Nat) : Int)) 0

def harmBlkKevShift (eu ev et : Nat) (blk : CholHarmBlk) : Int :=
  let U : Int := ((Nat.shiftLeft 1 eu : Nat) : Int)
  let V : Int := ((Nat.shiftLeft 1 ev : Nat) : Int)
  let T : Int := ((Nat.shiftLeft 1 et : Nat) : Int)
  let qk := q3Z blk.k U V T
  let sumProd := blk.cols.foldl (fun acc col =>
    acc + harmColKevShift eu col * harmColKevShift ev col) 0
  qk * sumProd

def harmListKevShift (eu ev et : Nat) (blks : List CholHarmBlk) : Int :=
  blks.foldl (fun acc blk => acc + harmBlkKevShift eu ev et blk) 0

/-- ℓ¹ bound for a harmonic block and a list of harmonic blocks. -/
def harmBlkL1 (blk : CholHarmBlk) : Nat :=
  let sumSq := blk.cols.foldl (fun acc col =>
    let s := col.foldl (fun a p => a + p.2.natAbs) 0
    acc + s * s) 0
  q3L1 blk.k * sumSq

def harmListL1 (blks : List CholHarmBlk) : Nat :=
  blks.foldl (fun acc blk => acc + harmBlkL1 blk) 0

end ThomsonN10.StageB.PolyKron

namespace ThomsonN10.StageB.PolyKronFast

open ThomsonN10.StageB.PolyKron

/-! ## Section 5: Binary Bit-Trie (`Trie Int`) & Fast 2D-Kronecker-at-Fixed-`T` Evaluators -/

inductive Trie (α : Type) where
  | empty : Trie α
  | leaf : α → Trie α
  | node : Trie α → Trie α → Trie α

def splitEO {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let p := splitEO rest
    (a :: p.1, b :: p.2)

def Trie.ofList : Nat → List Int → Trie Int
  | _, [] => .empty
  | _, [a] => .leaf a
  | 0, _ => .empty
  | fuel + 1, l =>
    let p := splitEO l
    .node (Trie.ofList fuel p.1) (Trie.ofList fuel p.2)

def Trie.get : Trie Int → Nat → Int
  | .empty, _ => 0
  | .leaf v, 0 => v
  | .leaf _, _ + 1 => 0
  | .node e o, n => if n % 2 == 0 then e.get (n / 2) else o.get (n / 2)

/-- Exact integer evaluation of `Poly3` at `(2^eu, 2^ev, T)` via a single bitshift per term. -/
def kev2T (eu ev : Nat) (T : Int) (p : Poly3) : Int :=
  p.foldl (fun acc x =>
    acc + x.1 * T ^ x.2.2.2 * ((Nat.shiftLeft 1 (eu * x.2.1 + ev * x.2.2.1) : Nat) : Int)) 0

/-- Exact integer evaluation of `Poly3` at `(T, 2^eu, 2^ev)` (for the 3rd `S₂` permutation). -/
def kev2T_tuv (eu ev : Nat) (T : Int) (p : Poly3) : Int :=
  p.foldl (fun acc x =>
    acc + x.1 * T ^ x.2.1 * ((Nat.shiftLeft 1 (eu * x.2.2.1 + ev * x.2.2.2) : Nat) : Int)) 0

/-- Evaluate a list of sparse columns against a precomputed basis `Trie Int` (plain SOS block). -/
def evalPlainCols (tr : Trie Int) (cols : List (List (Nat × Int))) : Int :=
  cols.foldl (fun acc col =>
    let s := col.foldl (fun a x => a + x.2 * tr.get x.1) 0
    acc + s * s) 0

/-- Evaluate a list of sparse columns against two precomputed basis tries (`S₃` std SOS block). -/
def evalStdCols (tr1 tr2 : Trie Int) (cols : List (List (Nat × Int))) : Int :=
  cols.foldl (fun acc col =>
    let s1 := col.foldl (fun a x => a + x.2 * tr1.get x.1) 0
    let s2 := col.foldl (fun a x => a + x.2 * tr2.get x.1) 0
    acc + s1 * s1 + 3 * (s2 * s2)) 0

def cholPlainKev2T (eu ev : Nat) (T : Int) (blk : CholPlainBlk) : Int :=
  let tr := Trie.ofList 8 (blk.basis.toList.map (kev2T eu ev T))
  (blk.mult : Int) * kev2T eu ev T blk.mp * evalPlainCols tr blk.cols.toList

def cholPlainKev2T_tuv (eu ev : Nat) (T : Int) (blk : CholPlainBlk) : Int :=
  let tr := Trie.ofList 8 (blk.basis.toList.map (kev2T_tuv eu ev T))
  (blk.mult : Int) * kev2T_tuv eu ev T blk.mp * evalPlainCols tr blk.cols.toList

def cholStdKev2T (eu ev : Nat) (T : Int) (blk : CholStdBlk) : Int :=
  let tr1 := Trie.ofList 8 (blk.e1.toList.map (kev2T eu ev T))
  let tr2 := Trie.ofList 8 (blk.e2.toList.map (kev2T eu ev T))
  kev2T eu ev T blk.mp * evalStdCols tr1 tr2 blk.cols.toList

/-- Exact integer harmonic evaluation at `(U, V, T) ∈ ℤ³`. -/
def harmColEvZ (x : Int) (col : List (Nat × Int)) : Int :=
  col.foldl (fun a p => a + p.2 * x ^ p.1) 0

/-- Harmonic block evaluated at `(2^eu, 2^ev, T)`. -/
def harmBlkKev2T (eu ev : Nat) (T : Int) (blk : CholHarmBlk) : Int :=
  let U : Int := ((Nat.shiftLeft 1 eu : Nat) : Int)
  let V : Int := ((Nat.shiftLeft 1 ev : Nat) : Int)
  q3Z blk.k U V T * blk.cols.foldl (fun acc col => acc + harmColKevShift eu col * harmColKevShift ev col) 0

def harmListKev2T (eu ev : Nat) (T : Int) (blks : List CholHarmBlk) : Int :=
  blks.foldl (fun acc blk => acc + harmBlkKev2T eu ev T blk) 0

/-- Harmonic block evaluated at `(2^eu, T, 2^ev)`. -/
def harmBlkKev2T_utv (eu ev : Nat) (T : Int) (blk : CholHarmBlk) : Int :=
  let U : Int := ((Nat.shiftLeft 1 eu : Nat) : Int)
  let V : Int := ((Nat.shiftLeft 1 ev : Nat) : Int)
  q3Z blk.k U T V * blk.cols.foldl (fun acc col => acc + harmColKevShift eu col * harmColEvZ T col) 0

def harmListKev2T_utv (eu ev : Nat) (T : Int) (blks : List CholHarmBlk) : Int :=
  blks.foldl (fun acc blk => acc + harmBlkKev2T_utv eu ev T blk) 0

/-- Harmonic block evaluated at arbitrary integers `(U, V, T)`. -/
def harmBlkEvZ (U V T : Int) (blk : CholHarmBlk) : Int :=
  q3Z blk.k U V T * blk.cols.foldl (fun acc col => acc + harmColEvZ U col * harmColEvZ V col) 0

def harmListEvZ (U V T : Int) (blks : List CholHarmBlk) : Int :=
  blks.foldl (fun acc blk => acc + harmBlkEvZ U V T blk) 0

def cholPlainL1Fast (B : Nat) (blk : CholPlainBlk) : Nat :=
  blk.mult * l1Poly3 blk.mp * (B * B * blk.cols.toList.foldl (fun acc col =>
    let s := col.foldl (fun a x => a + x.2.natAbs) 0
    acc + s * s) 0)

def cholStdL1Fast (B1 B2 : Nat) (blk : CholStdBlk) : Nat :=
  l1Poly3 blk.mp * ((B1 * B1 + 3 * (B2 * B2)) * blk.cols.toList.foldl (fun acc col =>
    let s := col.foldl (fun a x => a + x.2.natAbs) 0
    acc + s * s) 0)

end ThomsonN10.StageB.PolyKronFast
