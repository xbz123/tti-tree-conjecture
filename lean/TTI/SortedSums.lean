/-
  Generic facts about a function on `Fin n` (PROOF.md §1).
-/
import TTI.Defs

open Finset BigOperators

namespace TTI

variable {n : ℕ}

/-- Every difference `∑_X f - ∑_Y f` with `|X| = |Y| = k` is at most `D_k`. -/
lemma diff_le_Dk (f : Fin n → ℤ) {k : ℕ} {X Y : Finset (Fin n)} (hX : X.card = k) (hY : Y.card = k) :
    (∑ x ∈ X, f x) - ∑ y ∈ Y, f y ≤ Dk f k := by
  have hk : k ≤ n := by
    have := card_le_univ X
    rw [Fintype.card_fin] at this; omega
  unfold Dk
  rw [dite_eq_left hk]
  apply le_max'
  unfold kDiffs
  rw [mem_image]
  exact ⟨(X, Y), by simp [mem_product, mem_powersetCard, hX, hY], rfl⟩

/-- `D_k` is attained by some pair of `k`-subsets. -/
lemma Dk_attained (f : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) :
    ∃ X Y : Finset (Fin n), X.card = k ∧ Y.card = k ∧ Dk f k = (∑ x ∈ X, f x) - ∑ y ∈ Y, f y := by
  unfold Dk
  rw [dite_eq_left hk]
  obtain ⟨p, hp, hpe⟩ := mem_image.mp (max'_mem (kDiffs f k) (kDiffs_nonempty f hk))
  simp only [mem_product, mem_powersetCard] at hp
  exact ⟨p.1, p.2, hp.1.2, hp.2.2, hpe.symm⟩

/-- `D_k = D_{n-k}`: take complements of both sets (`∑_X f - ∑_Y f = ∑_{Yᶜ} f - ∑_{Xᶜ} f`). -/
theorem Dk_symm (f : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) : Dk f k = Dk f (n - k) := by
  have key : ∀ X Y : Finset (Fin n),
      (∑ x ∈ X, f x) - ∑ y ∈ Y, f y = (∑ x ∈ Yᶜ, f x) - ∑ y ∈ Xᶜ, f y := by
    intro X Y
    have h1 := sum_add_sum_compl X f
    have h2 := sum_add_sum_compl Y f
    linarith
  apply le_antisymm
  · obtain ⟨X, Y, hX, hY, hD⟩ := Dk_attained f hk
    rw [hD, key]
    apply diff_le_Dk <;> simp [card_compl, hX, hY]
  · obtain ⟨X, Y, hX, hY, hD⟩ := Dk_attained f (Nat.sub_le n k)
    rw [hD, key]
    apply diff_le_Dk <;> simp [card_compl, hX, hY] <;> omega

/-- `2 ∑_{u<v} |f u - f v| = ∑_u ∑_v |f u - f v|`. -/
lemma two_mul_sumAbs (f : Fin n → ℤ) : 2 * sumAbs f = ∑ u, ∑ v, |f u - f v| := by
  have hsplit : ∀ u : Fin n,
      ∑ v, |f u - f v| = ∑ v ∈ Ioi u, |f u - f v| + ∑ v ∈ Iio u, |f u - f v| := by
    intro u
    have e : (univ : Finset (Fin n)) = (Ioi u ∪ Iio u) ∪ {u} := by
      ext v
      simp only [mem_univ, mem_union, mem_Ioi, mem_Iio, mem_singleton, true_iff]
      rcases lt_trichotomy u v with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h.symm
      · exact Or.inl (Or.inr h)
    have d1 : Disjoint (Ioi u) (Iio u) :=
      disjoint_left.mpr fun a ha hb => by
        rw [mem_Ioi] at ha; rw [mem_Iio] at hb; exact lt_asymm ha hb
    have d2 : Disjoint (Ioi u ∪ Iio u) {u} := disjoint_singleton_right.mpr (by simp)
    rw [e, sum_union d2, sum_union d1]
    simp
  have hcomm : ∑ u, ∑ v ∈ Iio u, |f u - f v| = ∑ v, ∑ u ∈ Ioi v, |f v - f u| := by
    rw [sum_comm' (t' := univ) (s' := fun v => Ioi v) (fun x y => by simp)]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    exact abs_sub_comm _ _
  unfold sumAbs
  rw [sum_congr rfl (fun u _ => hsplit u), sum_add_distrib, hcomm]
  ring

/-- `sumAbs` is invariant under permuting the vertices. -/
lemma sumAbs_comp_perm (f : Fin n → ℤ) (e : Fin n ≃ Fin n) : sumAbs (f ∘ e) = sumAbs f := by
  have h1 := two_mul_sumAbs (f ∘ e)
  have h2 := two_mul_sumAbs f
  have h3 : ∑ u, ∑ v, |(f ∘ e) u - (f ∘ e) v| = ∑ u, ∑ v, |f u - f v| := by
    simp only [Function.comp]
    rw [← Equiv.sum_comp e (fun u => ∑ v, |f u - f v|)]
    apply sum_congr rfl
    intro u _
    exact Equiv.sum_comp e (fun v => |f (e u) - f v|)
  linarith

/-! ## Top and bottom `k`-sums -/

/-- Exchange argument: if every value inside `X` dominates every value outside `X`,
then `X` has the largest sum among sets of the same size. -/
lemma sum_le_of_dominates (f : Fin n → ℤ) {X Z : Finset (Fin n)} (hc : Z.card = X.card)
    (hX : ∀ x ∈ X, ∀ y ∉ X, f y ≤ f x) : ∑ z ∈ Z, f z ≤ ∑ x ∈ X, f x := by
  classical
  have hZ := sum_filter_add_sum_filter_not Z (fun z => z ∈ X) f
  have hXs := sum_filter_add_sum_filter_not X (fun x => x ∈ Z) f
  have hint : Z.filter (fun z => z ∈ X) = X.filter (fun x => x ∈ Z) := by
    ext v; simp [and_comm]
  have hcZ := card_filter_add_card_filter_not (s := Z) (fun z => z ∈ X)
  have hcX := card_filter_add_card_filter_not (s := X) (fun x => x ∈ Z)
  rw [hint] at hcZ hZ
  have hAB : (Z.filter fun z => z ∉ X).card = (X.filter fun x => x ∉ Z).card := by omega
  have key : ∑ z ∈ Z.filter (fun z => z ∉ X), f z ≤ ∑ x ∈ X.filter (fun x => x ∉ Z), f x := by
    rcases (X.filter fun x => x ∉ Z).eq_empty_or_nonempty with hB | hB
    · have hA : (Z.filter fun z => z ∉ X) = ∅ := by
        rw [← card_eq_zero, hAB, hB, card_empty]
      rw [hA, hB]
    · obtain ⟨x0, hx0, hmin⟩ := exists_min_image _ f hB
      have hx0X : x0 ∈ X := (mem_filter.mp hx0).1
      calc ∑ z ∈ Z.filter (fun z => z ∉ X), f z
          ≤ (Z.filter fun z => z ∉ X).card • f x0 :=
            sum_le_card_nsmul _ f (f x0) (fun z hz => hX x0 hx0X z (mem_filter.mp hz).2)
        _ = (X.filter fun x => x ∉ Z).card • f x0 := by rw [hAB]
        _ ≤ ∑ x ∈ X.filter (fun x => x ∉ Z), f x := card_nsmul_le_sum _ f (f x0) hmin
  linarith

/-- If `X` (resp. `Y`) consists of `k` largest (resp. smallest) values, `D_k = ∑_X f - ∑_Y f`. -/
lemma Dk_eq_of_dominates (f : Fin n → ℤ) {k : ℕ} {X Y : Finset (Fin n)}
    (hX : X.card = k) (hY : Y.card = k)
    (hXd : ∀ x ∈ X, ∀ y ∉ X, f y ≤ f x) (hYd : ∀ y ∈ Y, ∀ z ∉ Y, f y ≤ f z) :
    Dk f k = (∑ x ∈ X, f x) - ∑ y ∈ Y, f y := by
  have hk : k ≤ n := by
    have := card_le_univ X
    rw [Fintype.card_fin] at this; omega
  apply le_antisymm
  · obtain ⟨X', Y', hX', hY', hD⟩ := Dk_attained f hk
    rw [hD]
    have h1 := sum_le_of_dominates f (hX'.trans hX.symm) hXd
    have h2 := sum_le_of_dominates (fun v => -f v) (hY'.trans hY.symm)
      (fun y hy z hz => neg_le_neg (hYd y hy z hz))
    simp only [sum_neg_distrib] at h2
    linarith
  · exact diff_le_Dk f hX hY

/-- `D_k` is invariant under permuting the vertices. -/
lemma Dk_comp_perm (f : Fin n → ℤ) (e : Fin n ≃ Fin n) (k : ℕ) : Dk (f ∘ e) k = Dk f k := by
  by_cases hk : k ≤ n
  · apply le_antisymm
    · obtain ⟨X, Y, hX, hY, hD⟩ := Dk_attained (f ∘ e) hk
      rw [hD]
      have := diff_le_Dk f (k := k) (X := X.map e.toEmbedding) (Y := Y.map e.toEmbedding)
        (by simp [hX]) (by simp [hY])
      simpa [sum_map] using this
    · obtain ⟨X, Y, hX, hY, hD⟩ := Dk_attained f hk
      rw [hD]
      have := diff_le_Dk (f ∘ e) (k := k) (X := X.map e.symm.toEmbedding) (Y := Y.map e.symm.toEmbedding)
        (by simp [hX]) (by simp [hY])
      simpa [sum_map] using this
  · simp [Dk, hk]

/-- Counting a filter of `Fin n` through the values. -/
lemma card_filter_fin (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter (fun i : Fin n => p i.val)).card = ((range n).filter p).card := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [mem_map, mem_filter, mem_univ, true_and, mem_range, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨a, h, rfl⟩; exact ⟨a.isLt, h⟩
  · rintro ⟨hm, h⟩; exact ⟨⟨m, hm⟩, h, rfl⟩

/-- The sorted case of `sumAbs_eq_sum_Dk`: both sides equal `∑_i (i - (n-1-i)) g_i`. -/
lemma sumAbs_eq_sum_Dk_of_monotone (g : Fin n → ℤ) (hg : Monotone g) :
    sumAbs g = ∑ k ∈ Icc 1 (n - 1), Dk g k := by
  have hD : ∀ k ∈ Icc 1 (n - 1), Dk g k =
      (∑ i ∈ univ.filter (fun i : Fin n => n - k ≤ i.val), g i) -
        ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), g i := by
    intro k hk
    rw [mem_Icc] at hk
    apply Dk_eq_of_dominates
    · rw [card_filter_fin (fun m => n - k ≤ m)]
      have : (range n).filter (fun m => n - k ≤ m) = Ico (n - k) n := by
        ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [this, Nat.card_Ico]; omega
    · rw [card_filter_fin (fun m => m < k)]
      have : (range n).filter (fun m => m < k) = range k := by
        ext m; simp only [mem_filter, mem_range]; omega
      rw [this, card_range]
    · intro x hx y hy
      simp only [mem_filter, mem_univ, true_and, not_le] at hx hy
      exact hg (Fin.le_iff_val_le_val.mpr (by omega))
    · intro y hy z hz
      simp only [mem_filter, mem_univ, true_and, not_lt] at hy hz
      exact hg (Fin.le_iff_val_le_val.mpr (by omega))
  have htop : ∑ k ∈ Icc 1 (n - 1), ∑ i ∈ univ.filter (fun i : Fin n => n - k ≤ i.val), g i =
      ∑ i : Fin n, ((i : ℕ) : ℤ) * g i := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : ((Icc 1 (n - 1)).filter (fun k => n - k ≤ i.val)).card = i.val := by
      have : (Icc 1 (n - 1)).filter (fun k => n - k ≤ i.val) = Icc (n - i.val) (n - 1) := by
        ext k; simp only [mem_filter, mem_Icc]; have := i.isLt; omega
      rw [this, Nat.card_Icc]; have := i.isLt; omega
    rw [hc]
  have hbot : ∑ k ∈ Icc 1 (n - 1), ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), g i =
      ∑ i : Fin n, ((n - 1 - i : ℕ) : ℤ) * g i := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : ((Icc 1 (n - 1)).filter (fun k => i.val < k)).card = n - 1 - i.val := by
      have : (Icc 1 (n - 1)).filter (fun k => i.val < k) = Icc (i.val + 1) (n - 1) := by
        ext k; simp only [mem_filter, mem_Icc]; omega
      rw [this, Nat.card_Icc]; omega
    rw [hc]
  have hrhs : sumAbs g =
      ∑ i : Fin n, ((i : ℕ) : ℤ) * g i - ∑ i : Fin n, ((n - 1 - i : ℕ) : ℤ) * g i := by
    unfold sumAbs
    have hu : ∀ u : Fin n,
        ∑ v ∈ Ioi u, |g u - g v| = ∑ v ∈ Ioi u, g v - (Ioi u).card • g u := by
      intro u
      have : ∀ v ∈ Ioi u, |g u - g v| = g v - g u := fun v hv => by
        rw [abs_of_nonpos (sub_nonpos.mpr (hg (le_of_lt (mem_Ioi.mp hv))))]; ring
      rw [sum_congr rfl this, sum_sub_distrib, sum_const]
    rw [sum_congr rfl (fun u _ => hu u), sum_sub_distrib]
    congr 1
    · rw [sum_comm' (t' := univ) (s' := fun v => Iio v) (fun x y => by simp)]
      apply sum_congr rfl
      intro v _
      rw [sum_const, Fin.card_Iio, nsmul_eq_mul]
    · apply sum_congr rfl
      intro u _
      rw [Fin.card_Ioi, nsmul_eq_mul]
  rw [hrhs, sum_congr rfl hD, sum_sub_distrib, htop, hbot]

/-- `∑_{u<v} |f u - f v| = ∑_{k=1}^{n-1} D_k(f)`: sort, then compare coefficients. -/
theorem sumAbs_eq_sum_Dk (f : Fin n → ℤ) :
    sumAbs f = ∑ k ∈ Icc 1 (n - 1), Dk f k := by
  rw [← sumAbs_comp_perm f (Tuple.sort f),
    ← sum_congr rfl (fun k _ => Dk_comp_perm f (Tuple.sort f) k)]
  exact sumAbs_eq_sum_Dk_of_monotone _ (Tuple.monotone_sort f)

end TTI
