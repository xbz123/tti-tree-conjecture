/-
  The path P_n (PROOF.md §2, identity (E)).
-/
import TTI.SortedSums

open Finset BigOperators

namespace TTI

variable {n : ℕ}

/-- Distance in the path: `d(i, j) = |i - j|`. -/
theorem pathGraph_dist (i j : Fin n) :
    ((SimpleGraph.pathGraph n).dist i j : ℤ) = |(i : ℤ) - j| := by
  -- every walk moves the index by one per step
  have hlow : ∀ (u v : Fin n) (w : (SimpleGraph.pathGraph n).Walk u v),
      |(u : ℤ) - v| ≤ w.length := by
    intro u v w
    induction w with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.pathGraph_adj] at h
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      rw [abs_le] at ih ⊢
      constructor <;> omega
  -- the monotone walk realises the bound
  have hup : ∀ (m : ℕ) (u v : Fin n), v.val = u.val + m →
      ∃ w : (SimpleGraph.pathGraph n).Walk u v, w.length = m := by
    intro m
    induction m with
    | zero =>
      intro u v huv
      have : u = v := Fin.ext (by omega)
      subst this
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ m ih =>
      intro u v huv
      obtain ⟨w, hw⟩ := ih u ⟨u.val + m, by omega⟩ rfl
      have hadj : (SimpleGraph.pathGraph n).Adj ⟨u.val + m, by omega⟩ v := by
        rw [SimpleGraph.pathGraph_adj]; left; simp; omega
      exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat, hw]⟩
  have hconn : (SimpleGraph.pathGraph n).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by have := i.pos; omega)
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist i j
  have h1 := hlow i j p
  rw [hp] at h1
  rcases le_total i.val j.val with h | h
  · obtain ⟨q, hq⟩ := hup (j.val - i.val) i j (by omega)
    have h2 := SimpleGraph.dist_le q
    rw [hq] at h2
    have h2' : ((SimpleGraph.pathGraph n).dist i j : ℤ) ≤ ((j.val - i.val : ℕ) : ℤ) := by
      exact_mod_cast h2
    rcases abs_cases ((i : ℤ) - j) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at h1 ⊢ <;> omega
  · obtain ⟨q, hq⟩ := hup (i.val - j.val) j i (by omega)
    have h2 := SimpleGraph.dist_le q
    rw [hq, SimpleGraph.dist_comm] at h2
    have h2' : ((SimpleGraph.pathGraph n).dist i j : ℤ) ≤ ((i.val - j.val : ℕ) : ℤ) := by
      exact_mod_cast h2
    rcases abs_cases ((i : ℤ) - j) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] at h1 ⊢ <;> omega

/-- `2 ∑_{x<m} |i - x|` in closed form. -/
lemma two_sum_abs_range (i m : ℕ) :
    2 * ∑ x ∈ range m, |(i : ℤ) - x| =
      if m ≤ i then (m : ℤ) * (2 * i - m + 1)
      else (i : ℤ) * (i + 1) + ((m : ℤ) - 1 - i) * (m - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    by_cases h1 : m + 1 ≤ i
    · rw [ite_eq_left (by omega : m ≤ i), ite_eq_left h1, abs_of_nonneg (by omega)]
      push_cast; ring
    · rw [ite_eq_right h1]
      by_cases h2 : m ≤ i
      · have : m = i := by omega
        subst this
        rw [ite_eq_left le_rfl, sub_self, abs_zero]
        push_cast
        ring
      · rw [ite_eq_right h2, abs_of_nonpos (by omega)]
        push_cast; ring

/-- `σ_{P_n}(i) = i(i+1)/2 + (n-1-i)(n-i)/2`. -/
theorem sigma_path (i : Fin n) :
    2 * sigma (SimpleGraph.pathGraph n) i = (i : ℤ) * (i + 1) + ((n : ℤ) - 1 - i) * (n - i) := by
  unfold sigma
  have h : ∀ x : Fin n, ((SimpleGraph.pathGraph n).dist i x : ℤ) = |((i : ℕ) : ℤ) - ((x : ℕ) : ℤ)| :=
    fun x => pathGraph_dist i x
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun x => |((i : ℕ) : ℤ) - (x : ℤ)|) n, two_sum_abs_range,
    ite_eq_right (by omega)]

/-- `2σ_{P_n}(i)` as a function of the index. -/
def Qp (n m : ℕ) : ℤ := (m : ℤ) * (m + 1) + ((n : ℤ) - 1 - m) * (n - m)

/-- Cubic closed form: `3 ∑_{i<m} Q(i) = R(m)`. -/
def Rp (n : ℕ) (m : ℤ) : ℤ := (m - 1) * m * (2 * m - 1) - 3 * ((n : ℤ) - 1) * m * (m - 1) + 3 * n * (n - 1) * m

lemma three_sum_Qp (n m : ℕ) : 3 * ∑ i ∈ range m, Qp n i = Rp n m := by
  induction m with
  | zero => simp [Rp]
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [Qp, Rp]
    push_cast
    ring

/-- Sums over a filter of `Fin n` become sums over a filter of `range n`. -/
lemma sum_filter_fin (p : ℕ → Prop) [DecidablePred p] (F : ℕ → ℤ) :
    ∑ i ∈ univ.filter (fun i : Fin n => p i.val), F i.val = ∑ m ∈ (range n).filter p, F m := by
  rw [sum_filter, sum_filter]
  exact Fin.sum_univ_eq_sum_range (fun m => if p m then F m else 0) n

lemma sq_le_sq_of_abs_bound (P Q : ℤ) (h1 : Q ≤ P) (h2 : -Q ≤ P) : Q ^ 2 ≤ P ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ P + Q by linarith)]

/-- `D_k(P_n)` through the two extreme blocks and the central window, `6 D_k = …`. -/
lemma Dk_path_six {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) :
    6 * Dk (sigma (SimpleGraph.pathGraph n)) k =
      Rp n ((k + 1) / 2 : ℕ) + Rp n n - Rp n ((n : ℤ) - (k / 2 : ℕ))
        - Rp n (((n - k) / 2 : ℕ) + (k : ℤ)) + Rp n ((n - k) / 2 : ℕ) := by
  obtain ⟨a, ha⟩ : ∃ a, a = (k + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = k / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (n - k) / 2 := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hc]
  set σ := sigma (SimpleGraph.pathGraph n) with hσ
  have hs : ∀ i : Fin n, 2 * σ i = Qp n i.val := fun i => by rw [hσ, sigma_path]; rfl
  -- the two sets
  set X := univ.filter (fun i : Fin n => i.val < a ∨ n - b ≤ i.val) with hX
  set Y := univ.filter (fun i : Fin n => c ≤ i.val ∧ i.val < c + k) with hY
  have hXr : (range n).filter (fun m => m < a ∨ n - b ≤ m) = range a ∪ Ico (n - b) n := by
    ext m; simp only [mem_filter, mem_range, mem_union, mem_Ico]; omega
  have hYr : (range n).filter (fun m => c ≤ m ∧ m < c + k) = Ico c (c + k) := by
    ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
  have hdisj : Disjoint (range a) (Ico (n - b) n) := by
    rw [disjoint_left]; intro m h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
  have hXc : X.card = k := by
    rw [hX, card_filter_fin (fun m => m < a ∨ n - b ≤ m), hXr, card_union_of_disjoint hdisj,
      card_range, Nat.card_Ico]
    omega
  have hYc : Y.card = k := by
    rw [hY, card_filter_fin (fun m => c ≤ m ∧ m < c + k), hYr, Nat.card_Ico]
    omega
  -- `σ` is ordered by `|2i - n + 1|`
  have hcmp : ∀ x y : Fin n, ((2 : ℤ) * y.val - n + 1) ^ 2 ≤ (2 * x.val - n + 1) ^ 2 → σ y ≤ σ x := by
    intro x y hxy
    have h1 := hs x
    have h2 := hs y
    simp only [Qp] at h1 h2
    nlinarith
  have hXd : ∀ x ∈ X, ∀ y ∉ X, σ y ≤ σ x := by
    intro x hx y hy
    rw [hX, mem_filter] at hx
    rw [hX, mem_filter, not_and_or] at hy
    simp only [mem_univ, true_and, not_true_eq_false, false_or, not_or, not_lt, not_le] at hx hy
    apply hcmp
    rcases hx with hx | hx
    · rw [show ((2 : ℤ) * x.val - n + 1) ^ 2 = ((n : ℤ) - 1 - 2 * x.val) ^ 2 by ring]
      apply sq_le_sq_of_abs_bound <;> omega
    · apply sq_le_sq_of_abs_bound <;> omega
  have hYd : ∀ y ∈ Y, ∀ z ∉ Y, σ y ≤ σ z := by
    intro y hy z hz
    rw [hY, mem_filter] at hy
    rw [hY, mem_filter, not_and_or] at hz
    simp only [mem_univ, true_and, not_true_eq_false, false_or, not_and_or, not_lt, not_le] at hy hz
    apply hcmp
    rcases hz with hz | hz
    · rw [show ((2 : ℤ) * z.val - n + 1) ^ 2 = ((n : ℤ) - 1 - 2 * z.val) ^ 2 by ring]
      apply sq_le_sq_of_abs_bound <;> omega
    · apply sq_le_sq_of_abs_bound <;> omega
  rw [Dk_eq_of_dominates σ hXc hYc hXd hYd]
  -- the sums
  have hXs : 2 * ∑ x ∈ X, σ x = ∑ m ∈ range a, Qp n m + ∑ m ∈ Ico (n - b) n, Qp n m := by
    rw [mul_sum, sum_congr rfl (fun i _ => hs i), hX,
      sum_filter_fin (fun m => m < a ∨ n - b ≤ m) (Qp n), hXr, sum_union hdisj]
  have hYs : 2 * ∑ y ∈ Y, σ y = ∑ m ∈ Ico c (c + k), Qp n m := by
    rw [mul_sum, sum_congr rfl (fun i _ => hs i), hY,
      sum_filter_fin (fun m => c ≤ m ∧ m < c + k) (Qp n), hYr]
  rw [sum_Ico_eq_sub _ (by omega)] at hXs
  rw [sum_Ico_eq_sub _ (by omega)] at hYs
  have r1 := three_sum_Qp n a
  have r2 := three_sum_Qp n n
  have r3 := three_sum_Qp n (n - b)
  have r4 := three_sum_Qp n (c + k)
  have r5 := three_sum_Qp n c
  have e3 : (((n - b : ℕ) : ℤ)) = (n : ℤ) - (b : ℕ) := by omega
  have e4 : (((c + k : ℕ) : ℤ)) = (c : ℤ) + k := by push_cast; ring
  rw [e3] at r3
  rw [e4] at r4
  linarith

lemma multAB_even_odd (h j : ℕ) :
    multA (2 * h) (2 * j + 1) = (j : ℤ) * (j + 1) ∧
      multB (2 * h) (2 * j + 1) = ((h : ℤ) - j) * (h - j - 1) := by
  have e1 : 2 * h % 2 = 0 := by omega
  have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  have e3 : 2 * h / 2 = h := by omega
  simp only [multA, multB, e1, e2, e3, ite_true]
  push_cast
  constructor <;> ring

lemma multAB_even_even (h j : ℕ) (hj : 1 ≤ j) :
    multA (2 * h) (2 * j) = ((j : ℤ) - 1) * j ∧
      multB (2 * h) (2 * j) = ((h : ℤ) - j + 1) * (h - j) := by
  have e1 : 2 * h % 2 = 0 := by omega
  have e2 : (2 * j + 1) / 2 = (j - 1) + 1 := by omega
  have e3 : 2 * h / 2 = h := by omega
  simp only [multA, multB, e1, e2, e3, ite_true]
  push_cast [Nat.cast_sub hj]
  constructor <;> ring

lemma multAB_odd_odd (h j : ℕ) :
    multA (2 * h + 1) (2 * j + 1) = (j : ℤ) * (j + 1) ∧
      multB (2 * h + 1) (2 * j + 1) = ((h : ℤ) - j) ^ 2 := by
  have e1 : (2 * h + 1) % 2 = 1 := by omega
  have e2 : (2 * j + 1) % 2 = 1 := by omega
  have e3 : (2 * j + 1 - 1) / 2 = j := by omega
  have e4 : (2 * h + 1) / 2 = h := by omega
  simp only [multA, multB, e1, e2, e3, e4]
  norm_num

lemma multAB_odd_even (h j : ℕ) :
    multA (2 * h + 1) (2 * j) = (j : ℤ) * j ∧
      multB (2 * h + 1) (2 * j) = ((h : ℤ) + 1 - j) * (h - j) := by
  have e1 : (2 * h + 1) % 2 = 1 := by omega
  have e2 : (2 * j) % 2 = 0 := by omega
  have e3 : 2 * j / 2 = j := by omega
  have e4 : (2 * h + 1) / 2 = h := by omega
  simp only [multA, multB, e1, e2, e3, e4]
  norm_num

/-- (E): `D_k(P_n) = a (n - k) + b k` for `1 ≤ k ≤ n/2`, with `(a, b) = mult(n, k)`.
On paper: `σ - σ(centre)` on the path is `{0, d², d² : 1 ≤ d ≤ h}` (n odd) or
`{m(m+1), m(m+1) : 0 ≤ m ≤ h-1}` (n even); the top `k` and bottom `k` sums are explicit, and
the four parity cases are polynomial identities in `h, j` (`E_sym.py`). Here: the closed form
`Dk_path_six` for `6 D_k`, then `linarith` in each parity case. -/
theorem Dk_path {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) :
    Dk (sigma (SimpleGraph.pathGraph n)) k = multB n k * k + multA n k * ((n : ℤ) - k) := by
  have H := Dk_path_six hk1 hk
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' n <;> obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · -- n = 2h, k = 2j
    obtain ⟨hA, hB⟩ := multAB_even_even h j (by omega)
    rw [hA, hB]
    have e1 : (2 * j + 1) / 2 = j := by omega
    have e2 : 2 * j / 2 = j := by omega
    have e3 : (2 * h - 2 * j) / 2 = h - j := by omega
    rw [e1, e2, e3] at H
    have e4 : (((h - j : ℕ) : ℤ)) = (h : ℤ) - j := by omega
    rw [e4] at H
    simp only [Rp] at H
    push_cast at H ⊢
    linarith
  · -- n = 2h, k = 2j+1
    obtain ⟨hA, hB⟩ := multAB_even_odd h j
    rw [hA, hB]
    have e1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have e2 : (2 * j + 1) / 2 = j := by omega
    have e3 : (2 * h - (2 * j + 1)) / 2 = h - j - 1 := by omega
    rw [e1, e2, e3] at H
    have e4 : (((h - j - 1 : ℕ) : ℤ)) = (h : ℤ) - j - 1 := by omega
    rw [e4] at H
    simp only [Rp] at H
    push_cast at H ⊢
    linarith
  · -- n = 2h+1, k = 2j
    obtain ⟨hA, hB⟩ := multAB_odd_even h j
    rw [hA, hB]
    have e1 : (2 * j + 1) / 2 = j := by omega
    have e2 : 2 * j / 2 = j := by omega
    have e3 : (2 * h + 1 - 2 * j) / 2 = h - j := by omega
    rw [e1, e2, e3] at H
    have e4 : (((h - j : ℕ) : ℤ)) = (h : ℤ) - j := by omega
    rw [e4] at H
    simp only [Rp] at H
    push_cast at H ⊢
    linarith
  · -- n = 2h+1, k = 2j+1
    obtain ⟨hA, hB⟩ := multAB_odd_odd h j
    rw [hA, hB]
    have e1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have e2 : (2 * j + 1) / 2 = j := by omega
    have e3 : (2 * h + 1 - (2 * j + 1)) / 2 = h - j := by omega
    rw [e1, e2, e3] at H
    have e4 : (((h - j : ℕ) : ℤ)) = (h : ℤ) - j := by omega
    rw [e4] at H
    simp only [Rp] at H
    push_cast at H ⊢
    linarith

theorem pathGraph_isTree (hn : 1 ≤ n) : (SimpleGraph.pathGraph n).IsTree :=
  SimpleGraph.isTree_pathGraph.mpr (by omega)

end TTI
