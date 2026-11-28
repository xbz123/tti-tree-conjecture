/-
  Key Lemma ⇒ D_k bound (PROOF.md §2).
-/
import TTI.SortedSums

open Finset BigOperators

namespace TTI

variable {n : ℕ}

/-- If `∑_v g(f v - m) ≤ 0`, then every `∑_X f - ∑_Y f` with `|X| = |Y| = k` is at most `b k + a (n - k)`. -/
theorem diff_le_of_key (f : Fin n → ℤ) (m a b : ℤ)
    (hkey : ∑ v, g a b (f v - m) ≤ 0) {k : ℕ} {X Y : Finset (Fin n)}
    (hX : X.card = k) (hY : Y.card = k) :
    (∑ x ∈ X, f x) - ∑ y ∈ Y, f y ≤ b * k + a * ((n : ℤ) - k) := by
  have hkn : k ≤ n := by
    have := card_le_univ Y
    rw [Fintype.card_fin] at this; omega
  set φ : Fin n → ℤ := fun v => f v - m with hφ
  have hkey' : ∑ v, g a b (φ v) ≤ 0 := hkey
  have hshift : (∑ x ∈ X, f x) - ∑ y ∈ Y, f y = (∑ x ∈ X, φ x) - ∑ y ∈ Y, φ y := by
    simp only [hφ, sum_sub_distrib, sum_const, hX, hY]
    ring
  -- top set: φ ≤ b + (φ - b)^+
  have h1 : ∑ x ∈ X, φ x ≤ b * k + ∑ v, max (φ v - b) 0 := by
    calc ∑ x ∈ X, φ x ≤ ∑ x ∈ X, (b + max (φ x - b) 0) := by
            apply sum_le_sum
            intro x _
            have := le_max_left (φ x - b) 0
            linarith
      _ = b * k + ∑ x ∈ X, max (φ x - b) 0 := by
            rw [sum_add_distrib, sum_const, hX, nsmul_eq_mul, mul_comm]
      _ ≤ b * k + ∑ v, max (φ v - b) 0 := by
            have := sum_le_sum_of_subset_of_nonneg (subset_univ X)
              (fun v _ _ => le_max_right (φ v - b) 0)
            linarith
  -- bottom set: φ ≥ min φ a
  have h2 : ∑ y ∈ Y, min (φ y) a ≤ ∑ y ∈ Y, φ y :=
    sum_le_sum fun y _ => min_le_left _ _
  -- the Key Lemma
  have h3 : ∑ v, max (φ v - b) 0 ≤ ∑ v, min (φ v) a := by
    have : ∑ v, g a b (φ v) = ∑ v, max (φ v - b) 0 - ∑ v, min (φ v) a := by
      simp only [g, sum_sub_distrib]
    linarith
  -- outside Y, min φ a ≤ a
  have h4 : ∑ v, min (φ v) a ≤ ∑ y ∈ Y, min (φ y) a + a * ((n : ℤ) - k) := by
    rw [← sum_add_sum_compl Y]
    have h5 : ∑ v ∈ Yᶜ, min (φ v) a ≤ ∑ _v ∈ Yᶜ, a := sum_le_sum fun _ _ => min_le_right _ _
    rw [sum_const, card_compl, hY, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hkn] at h5
    linarith
  rw [hshift]
  linarith

/-- `D_k(f) ≤ b k + a (n - k)` under the Key Lemma. -/
theorem Dk_le_of_key (f : Fin n → ℤ) (m a b : ℤ)
    (hkey : ∑ v, g a b (f v - m) ≤ 0) {k : ℕ} (hk : k ≤ n) :
    Dk f k ≤ b * k + a * ((n : ℤ) - k) := by
  obtain ⟨X, Y, hX, hY, hD⟩ := Dk_attained f hk
  rw [hD]
  exact diff_le_of_key f m a b hkey hX hY

end TTI
