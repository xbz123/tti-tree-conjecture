/-
  Main theorem: the path uniquely maximises Azari's TTI number among trees on n vertices.
  Assembles the other files.
-/
import TTI.KeyToDk
import TTI.Induction
import TTI.Bridge
import TTI.Path
import TTI.Uniqueness

open Finset BigOperators

namespace TTI

variable {n : ℕ}

/-- Key Lemma (PROOF.md §2) for the actual multipliers. -/
theorem key_lemma (T : SimpleGraph (Fin n)) (hT : T.IsTree) {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) :
    ∃ c : Fin n, ∑ v, g (multA n k) (multB n k) (sigma T v - sigma T c) ≤ 0 := by
  obtain ⟨c, bs, hbs, hF⟩ := centroid_branches T hT
  obtain ⟨ha, hab⟩ := mult_nonneg_le n k hk1 hk
  refine ⟨c, ?_⟩
  rw [hF]
  apply key_branches (TF_of _ _ _ ha hab) ha (le_trans ha hab) _ bs hbs
  intro z hz1 hz
  exact ineq_Z n k hk1 hk z hz1 (by exact_mod_cast hz)

/-- `D_k(T) ≤ D_k(P_n)` for `1 ≤ k ≤ n/2`. -/
theorem Dk_le_path_half (T : SimpleGraph (Fin n)) (hT : T.IsTree) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) :
    Dk (sigma T) k ≤ Dk (sigma (SimpleGraph.pathGraph n)) k := by
  obtain ⟨c, hc⟩ := key_lemma T hT hk1 hk
  rw [Dk_path hk1 hk]
  exact Dk_le_of_key (sigma T) (sigma T c) _ _ hc (by omega)

/-- `D_k(T) ≤ D_k(P_n)` for `1 ≤ k ≤ n - 1`. -/
theorem Dk_le_path (T : SimpleGraph (Fin n)) (hT : T.IsTree) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n - 1) :
    Dk (sigma T) k ≤ Dk (sigma (SimpleGraph.pathGraph n)) k := by
  by_cases h2 : 2 * k ≤ n
  · exact Dk_le_path_half T hT hk1 h2
  · rw [Dk_symm (sigma T) (by omega), Dk_symm (sigma (SimpleGraph.pathGraph n)) (by omega)]
    exact Dk_le_path_half T hT (by omega) (by omega)

/-- **Main inequality.** `A(T) ≤ A(P_n)` for every tree `T` on `n` vertices. -/
theorem A_le_path (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    A T ≤ A (SimpleGraph.pathGraph n) := by
  unfold A
  rw [sumAbs_eq_sum_Dk, sumAbs_eq_sum_Dk]
  apply sum_le_sum
  intro k hk
  rw [mem_Icc] at hk
  exact Dk_le_path T hT hk.1 hk.2

/-- **Uniqueness.** `A(T) = A(P_n)` iff `T` is a path. -/
theorem A_eq_path_iff (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    A T = A (SimpleGraph.pathGraph n) ↔ Nonempty (T ≃g SimpleGraph.pathGraph n) := by
  constructor
  · intro hA
    by_cases hn : n ≤ 3
    · exact small_tree_path hn T hT
    · push Not at hn
      -- equality of the sums plus termwise ≤ gives termwise equality
      have hall : ∀ k ∈ Icc 1 (n - 1),
          Dk (sigma T) k = Dk (sigma (SimpleGraph.pathGraph n)) k := by
        have hle : ∀ k ∈ Icc 1 (n - 1),
            Dk (sigma T) k ≤ Dk (sigma (SimpleGraph.pathGraph n)) k := fun k hk => by
          rw [mem_Icc] at hk; exact Dk_le_path T hT hk.1 hk.2
        have hsum : ∑ k ∈ Icc 1 (n - 1), Dk (sigma T) k =
            ∑ k ∈ Icc 1 (n - 1), Dk (sigma (SimpleGraph.pathGraph n)) k := by
          unfold A at hA
          rwa [sumAbs_eq_sum_Dk, sumAbs_eq_sum_Dk] at hA
        exact (sum_eq_sum_iff_of_le hle).mp hsum
      exact eq_D1_D2_path (by omega) T hT
        (hall 1 (by rw [mem_Icc]; omega)) (hall 2 (by rw [mem_Icc]; omega))
  · rintro ⟨e⟩
    exact A_iso e

end TTI
