/-
  Azari's TTI number of trees: basic definitions.
  Reference: `../cloud-session/PROOF.md` (section numbers below refer to it).
-/
import Mathlib

open Finset BigOperators

namespace TTI

/-! ## The three-piece function `g` (PROOF.md §2) -/

/-- `g a b x = (x - b)^+ - min x a`. -/
def g (a b x : ℤ) : ℤ := max (x - b) 0 - min x a

/-! ## Multipliers `(a, b) = mult(n, k)` (PROOF.md §2) -/

/-- `h = ⌊n/2⌋`. -/
def half (n : ℕ) : ℕ := n / 2

/-- First multiplier `a`. -/
def multA (n k : ℕ) : ℤ :=
  if n % 2 = 0 then
    let j : ℤ := ((k + 1) / 2 : ℕ) - 1
    j * (j + 1)
  else if k % 2 = 1 then
    let j : ℤ := ((k - 1) / 2 : ℕ)
    j * (j + 1)
  else
    let j : ℤ := (k / 2 : ℕ)
    j * j

/-- Second multiplier `b`. -/
def multB (n k : ℕ) : ℤ :=
  let h : ℤ := (n / 2 : ℕ)
  if n % 2 = 0 then
    let j : ℤ := ((k + 1) / 2 : ℕ) - 1
    (h - j) * (h - j - 1)
  else if k % 2 = 1 then
    let j : ℤ := ((k - 1) / 2 : ℕ)
    (h - j) ^ 2
  else
    let j : ℤ := (k / 2 : ℕ)
    (h + 1 - j) * (h - j)

/-! ## Chain, star, and the forest bound (PROOF.md §3)

Here `n` is the number of vertices of the whole tree (as an integer), thresholds `a b`
are arbitrary, `s` is an offset. -/

/-- Chain of `t` vertices hanging at offset `s`:
`C(t,s) = ∑_{i=1}^t g(s + i(n - 2t + i - 1))`, written with `i = i' + 1`, `i' < t`. -/
def C (a b n : ℤ) (t : ℕ) (s : ℤ) : ℤ :=
  ∑ i ∈ range t, g a b (s + ((i : ℤ) + 1) * (n - 2 * t + i))

/-- Star of `c` vertices (centre plus `c-1` leaves) at offset `s`. -/
def S (a b n : ℤ) (c : ℕ) (s : ℤ) : ℤ :=
  g a b (s + n - 2 * c) + ((c : ℤ) - 1) * g a b (s + 2 * n - 2 * c - 2)

/-- `FM(t,s) = max(C(t,s), t · g(s + n - 2))`. -/
def FM (a b n : ℤ) (t : ℕ) (s : ℤ) : ℤ :=
  max (C a b n t s) ((t : ℤ) * g a b (s + n - 2))

/-! ## Graph side -/

variable {n : ℕ}

/-- Transmission `σ(v) = ∑_x d(v,x)`. -/
noncomputable def sigma (T : SimpleGraph (Fin n)) (v : Fin n) : ℤ :=
  ∑ x, (T.dist v x : ℤ)

/-- `A(f) = ∑_{u<v} |f u - f v|` for any function on `Fin n`. -/
def sumAbs (f : Fin n → ℤ) : ℤ :=
  ∑ u, ∑ v ∈ Ioi u, |f u - f v|

/-- Azari's TTI number `A(T) = ∑_{u<v} |σ(u) - σ(v)|`. -/
noncomputable def A (T : SimpleGraph (Fin n)) : ℤ := sumAbs (sigma T)

/-- All differences `∑_X f - ∑_Y f` over pairs of `k`-subsets. -/
def kDiffs (f : Fin n → ℤ) (k : ℕ) : Finset ℤ :=
  ((powersetCard k univ) ×ˢ (powersetCard k univ)).image
    (fun p => (∑ x ∈ p.1, f x) - ∑ y ∈ p.2, f y)

lemma kDiffs_nonempty (f : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) : (kDiffs f k).Nonempty := by
  unfold kDiffs
  apply Nonempty.image
  apply Nonempty.product <;>
    exact powersetCard_nonempty.mpr (by simpa using hk)

/-- `D_k(f)` = (sum of the `k` largest values) − (sum of the `k` smallest values),
defined as the maximum of `∑_X f - ∑_Y f` over `k`-subsets `X, Y`.
Junk value `0` when `k > n`. -/
def Dk (f : Fin n → ℤ) (k : ℕ) : ℤ :=
  if hk : k ≤ n then (kDiffs f k).max' (kDiffs_nonempty f hk) else 0

end TTI
