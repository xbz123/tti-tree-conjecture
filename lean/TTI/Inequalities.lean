/-
  The three numerical inequalities (T), (F), (Z) (PROOF.md §3–§6), the heart of the proof.
  (T) and the star part of (Z) are proved here; (F) is `F_merge` in `TTI/FMerge.lean`, and the
  chain part of (Z) is `Z_chain` in `TTI/ZChain.lean`. See `../COMPILE_STATUS.md` for the
  proof outlines.
-/
import TTI.Defs
import TTI.FMerge
import TTI.ZChain

open Finset BigOperators

namespace TTI

/-! ### (T): star ≤ FM

Write `c = m + 1`. The chain values are `s + m₀` (shared with the star, `m₀ = n - 2c`) and
`y_i = s + (i+2)(n - 2c + i + 1)` for `i < m`; the star has `m` copies of `s + M`, `M = 2n - 2c - 2`.
* If `a ≤ s + M`: the positive parts satisfy `∑ (y_i - b)^+ ≥ (∑ (y_i - b))^+ ≥ m (s + M - b)^+`
  because `∑ y_i ≥ m (s + M)`, and `∑ min(y_i, a) ≤ m a = m min(s + M, a)`. So star ≤ chain.
* If `a > s + M`: every star argument is below `a ≤ b`, so the star equals minus the sum of its
  arguments, while `c g(s + n - 2) ≥ -c (s + n - 2)`; the difference is `m (n - 2c - 2) ≥ 0`. -/

/-- `6 ∑_{i<m} (i+2)(K+i)` in closed form. -/
lemma six_sum_quad (m : ℕ) (K : ℤ) :
    6 * ∑ i ∈ range m, ((i : ℤ) + 2) * (K + i) =
      ((m : ℤ) - 1) * m * (2 * m - 1) + 3 * (K + 2) * m * (m - 1) + 12 * K * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The non-shared chain values dominate the big star value on average. -/
lemma chain_tail_ge (n : ℤ) (m : ℕ) (hn : 2 * (m : ℤ) + 4 ≤ n) :
    (m : ℤ) * (2 * n - 2 * ((m : ℤ) + 1) - 2) ≤
      ∑ i ∈ range m, ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1) := by
  have h6 := six_sum_quad m (n - 2 * ((m : ℤ) + 1) + 1)
  have hcongr : ∑ i ∈ range m, ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1) =
      ∑ i ∈ range m, ((i : ℤ) + 2) * ((n - 2 * ((m : ℤ) + 1) + 1) + i) := by
    apply sum_congr rfl; intro i _; ring
  rw [hcongr]
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hmm : (0 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℤ) ≤ m := by exact_mod_cast h
      nlinarith
  have h1 : (0 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) + 1) :=
    mul_nonneg hmm (by linarith)
  have h2 : (0 : ℤ) ≤ (n - 2 * m - 4) * ((m : ℤ) * ((m : ℤ) - 1)) :=
    mul_nonneg (by linarith) hmm
  nlinarith

set_option linter.unusedVariables false in
/-- (T): star ≤ FM, for all thresholds `0 ≤ a ≤ b`, offsets `s ≥ 0`, and `1 ≤ c ≤ h - 1`.
Proof: compare the chain with the star, whose large value is `M = 2n - 2c - 2`. If `a ≤ s + M`,
the chain sum `∑ y_i ≥ m M` (`chain_tail_ge`) beats the star; if `a > s + M`, every star value is
`< a ≤ b` and the leaf bound `c · g(s + n - 2)` beats it. Paper version: README Round 5b.
The hypotheses `0 ≤ a` and `0 ≤ s` are not needed. -/
theorem ineq_T (a b n : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) (c : ℕ) (s : ℤ)
    (hc : 1 ≤ c) (hcn : 2 * (c : ℤ) + 2 ≤ n) (hs : 0 ≤ s) :
    S a b n c s ≤ FM a b n c s := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  have hn : 2 * (m : ℤ) + 4 ≤ n := by push_cast at hcn; linarith
  have hC : C a b n (m + 1) s = g a b (s + (n - 2 * ((m : ℤ) + 1))) +
      ∑ i ∈ range m, g a b (s + ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1)) := by
    unfold C
    rw [sum_range_succ', add_comm]
    congr 1
    · congr 1; push_cast; ring
    · apply sum_congr rfl
      intro i _
      congr 1
      push_cast
      ring
  have hS : S a b n (m + 1) s = g a b (s + (n - 2 * ((m : ℤ) + 1))) +
      (m : ℤ) * g a b (s + (2 * n - 2 * ((m : ℤ) + 1) - 2)) := by
    unfold S
    push_cast
    congr 1
    · congr 1; ring
    · congr 1
      · ring
      · congr 1; ring
  have hFM : FM a b n (m + 1) s =
      max (C a b n (m + 1) s) (((m : ℤ) + 1) * g a b (s + n - 2)) := by
    unfold FM; push_cast; rfl
  rw [hFM]
  set M : ℤ := 2 * n - 2 * ((m : ℤ) + 1) - 2 with hM
  have hm0 : (0 : ℤ) ≤ m := by positivity
  by_cases hA : a ≤ s + M
  · -- star ≤ chain
    apply le_trans _ (le_max_left _ _)
    rw [hC, hS]
    have hsum := chain_tail_ge n m hn
    rw [← hM] at hsum
    have hsplit : ∑ i ∈ range m, g a b (s + ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1)) =
        ∑ i ∈ range m, max (s + ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1) - b) 0 -
          ∑ i ∈ range m, min (s + ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1)) a := by
      simp only [g, sum_sub_distrib]
    have hmin : ∑ i ∈ range m, min (s + ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1)) a ≤
        (m : ℤ) * a := by
      calc _ ≤ ∑ _i ∈ range m, a := sum_le_sum fun i _ => min_le_right _ _
        _ = (m : ℤ) * a := by rw [sum_const, card_range, nsmul_eq_mul]
    have hmax : (m : ℤ) * max (s + M - b) 0 ≤
        ∑ i ∈ range m, max (s + ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1) - b) 0 := by
      by_cases hpos : s + M - b ≤ 0
      · rw [max_eq_right hpos, mul_zero]
        exact sum_nonneg fun i _ => le_max_right _ _
      · push Not at hpos
        rw [max_eq_left hpos.le]
        have hlin : ∑ i ∈ range m, (s + ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1) - b) =
            (m : ℤ) * (s - b) +
              ∑ i ∈ range m, ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1) := by
          simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
          ring
        have hle : ∑ i ∈ range m, (s + ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1) - b) ≤
            ∑ i ∈ range m, max (s + ((i : ℤ) + 2) * (n - 2 * ((m : ℤ) + 1) + i + 1) - b) 0 :=
          sum_le_sum fun i _ => le_max_left _ _
        nlinarith
    have hgM : g a b (s + M) = max (s + M - b) 0 - a := by
      unfold g; rw [min_eq_right hA]
    rw [hsplit, hgM]
    nlinarith
  · -- star ≤ leaves
    push Not at hA
    apply le_trans _ (le_max_right _ _)
    rw [hS]
    have hle1 : s + (n - 2 * ((m : ℤ) + 1)) ≤ s + M := by rw [hM]; linarith
    have hg1 : g a b (s + (n - 2 * ((m : ℤ) + 1))) = -(s + (n - 2 * ((m : ℤ) + 1))) := by
      unfold g
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    have hg2 : g a b (s + M) = -(s + M) := by
      unfold g
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    have hg3 : -(s + n - 2) ≤ g a b (s + n - 2) := by
      unfold g
      have := le_max_right (s + n - 2 - b) 0
      have := min_le_left (s + n - 2) a
      linarith
    have hprod : ((m : ℤ) + 1) * (-(s + n - 2)) ≤ ((m : ℤ) + 1) * g a b (s + n - 2) :=
      mul_le_mul_of_nonneg_left hg3 (by linarith)
    rw [hg1, hg2]
    nlinarith [mul_nonneg hm0 (show (0 : ℤ) ≤ n - 2 * m - 4 by linarith)]

set_option linter.unusedVariables false in
/-- (F): `FM` is superadditive in the size, for forests of total size `≤ h - 1`.
Proved as `F_merge` in `TTI/FMerge.lean` (README Rounds 6–8: Lemmas R and L when `a - s ≤ n`;
the CL step and Theorem (W) when `a - s > n`). The hypotheses `0 ≤ a` and `0 ≤ s` are not needed. -/
theorem ineq_F (a b n : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) (t₁ t₂ : ℕ) (s : ℤ)
    (hn : 2 * ((t₁ + t₂ : ℕ) : ℤ) + 2 ≤ n) (hs : 0 ≤ s) :
    FM a b n t₁ s + FM a b n t₂ s ≤ FM a b n (t₁ + t₂) s :=
  F_merge a b n hab t₁ t₂ s (by push_cast at hn; linarith)

/-- The multipliers are ordered: `0 ≤ a ≤ b` for `1 ≤ k ≤ n/2`.
Case analysis on the parities of `n` and `k`, then `nlinarith`. -/
theorem mult_nonneg_le (n k : ℕ) (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) :
    0 ≤ multA n k ∧ multA n k ≤ multB n k := by
  unfold multA multB
  obtain ⟨h, hh⟩ : ∃ h : ℕ, n / 2 = h := ⟨_, rfl⟩
  have hkh : k ≤ h := by omega
  split_ifs with h1 h2
  · -- n even: j = ⌈k/2⌉ - 1, need 2j + 1 ≤ h
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (k + 1) / 2 = j + 1 := ⟨(k + 1) / 2 - 1, by omega⟩
    have hjh : 2 * j + 1 ≤ h := by omega
    simp only [hj, hh]
    push_cast
    have hjh' : (2 * j + 1 : ℤ) ≤ h := by exact_mod_cast hjh
    constructor <;> nlinarith
  · -- n odd, k odd: k = 2j + 1 ≤ h
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (k - 1) / 2 = j := ⟨_, rfl⟩
    have hjh : 2 * j + 1 ≤ h := by omega
    simp only [hj, hh]
    have hjh' : (2 * j + 1 : ℤ) ≤ h := by exact_mod_cast hjh
    constructor <;> nlinarith
  · -- n odd, k even: k = 2j ≤ h
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k / 2 = j := ⟨_, rfl⟩
    have hjh : 2 * j ≤ h := by omega
    simp only [hj, hh]
    have hjh' : (2 * j : ℤ) ≤ h := by exact_mod_cast hjh
    constructor <;> nlinarith

/-! ### (Z), star part

For `n ≥ 28` the second multiplier is at least `2n - 4`, so both values of the star lie in
`[0, b]` where `g ≤ 0`. For `n < 28` the statement is a finite check (`decide`, kernel only). -/

lemma g_nonpos_of_le (a b x : ℤ) (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hxb : x ≤ b) : g a b x ≤ 0 := by
  unfold g
  rw [max_eq_right (by linarith)]
  have := le_min hx0 ha
  linarith

lemma multB_large (n k : ℕ) (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) (hn : 28 ≤ n) :
    2 * (n : ℤ) - 4 ≤ multB n k := by
  unfold multB
  obtain ⟨h, hh⟩ : ∃ h : ℕ, n / 2 = h := ⟨_, rfl⟩
  have hkh : k ≤ h := by omega
  split_ifs with h1 h2
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (k + 1) / 2 = j + 1 := ⟨(k + 1) / 2 - 1, by omega⟩
    have hu : 8 ≤ h - j := by omega
    have hjh : j ≤ h := by omega
    simp only [hj, hh]
    push_cast
    have hn2 : (n : ℤ) = 2 * h := by omega
    have hu' : (8 : ℤ) ≤ (h : ℤ) - j := by omega
    have hh2 : (h : ℤ) + 1 ≤ 2 * ((h : ℤ) - j) := by omega
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (h : ℤ) - j - 1 by omega)
      (show (0 : ℤ) ≤ (h : ℤ) - j - 8 by omega)]
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (k - 1) / 2 = j := ⟨_, rfl⟩
    simp only [hj, hh]
    have hn2 : (n : ℤ) = 2 * h + 1 := by omega
    have hu' : (8 : ℤ) ≤ (h : ℤ) - j := by omega
    have hh2 : (h : ℤ) + 1 ≤ 2 * ((h : ℤ) - j) := by omega
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (h : ℤ) - j - 1 by omega)
      (show (0 : ℤ) ≤ (h : ℤ) - j - 8 by omega)]
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, k / 2 = j := ⟨_, rfl⟩
    simp only [hj, hh]
    have hn2 : (n : ℤ) = 2 * h + 1 := by omega
    have hu' : (7 : ℤ) ≤ (h : ℤ) - j := by omega
    have hh2 : (h : ℤ) ≤ 2 * ((h : ℤ) - j) := by omega
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (h : ℤ) - j - 1 by omega)
      (show (0 : ℤ) ≤ (h : ℤ) - j - 7 by omega)]

/-- Boolean check of the star part of (Z) for all `n < N`. -/
def starCheck (N : ℕ) : Bool :=
  (List.range N).all fun n => (List.range n).all fun k => (List.range n).all fun z =>
    !(1 ≤ k && 2 * k ≤ n && 1 ≤ z && 2 * z ≤ n) || decide (S (multA n k) (multB n k) n z 0 ≤ 0)

set_option maxRecDepth 100000 in
theorem starCheck_28 : starCheck 28 = true := by decide

/-- (Z), star part. -/
theorem ineq_Z_star (n k : ℕ) (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) (z : ℕ) (hz1 : 1 ≤ z)
    (hz : 2 * z ≤ n) : S (multA n k) (multB n k) n z 0 ≤ 0 := by
  by_cases hn : n < 28
  · have h := starCheck_28
    simp only [starCheck, List.all_eq_true, List.mem_range] at h
    have := h n hn k (by omega) z (by omega)
    simpa [hk1, hk, hz1, hz] using this
  · push Not at hn
    obtain ⟨ha, -⟩ := mult_nonneg_le n k hk1 hk
    have hb := multB_large n k hk1 hk hn
    unfold S
    have h1 : g (multA n k) (multB n k) (0 + (n : ℤ) - 2 * (z : ℤ)) ≤ 0 :=
      g_nonpos_of_le _ _ _ ha (by omega) (by omega)
    have h2 : g (multA n k) (multB n k) (0 + 2 * (n : ℤ) - 2 * (z : ℤ) - 2) ≤ 0 :=
      g_nonpos_of_le _ _ _ ha (by omega) (by omega)
    have hz' : (0 : ℤ) ≤ (z : ℤ) - 1 := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hz' h2]

/-- (Z), chain part: `C(z, 0) ≤ 0` for the actual multipliers.
Proved as `Z_chain` in `TTI/ZChain.lean`, by an induction on `j` that is simpler than
README Round 9. -/
theorem ineq_Z_chain (n k : ℕ) (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) (z : ℕ) (hz1 : 1 ≤ z)
    (hz : 2 * z ≤ n) : C (multA n k) (multB n k) n z 0 ≤ 0 :=
  Z_chain n k hk1 hk z hz1 hz

/-- (Z): at the centroid (offset 0) chains and stars of size `z ≤ h` are nonpositive,
for the actual multipliers `(a, b) = mult(n, k)`, `1 ≤ k ≤ n/2`.
Star part: `ineq_Z_star` (direct for `n ≥ 28`, `decide` for `n < 28`).
Chain part: `ineq_Z_chain`. -/
theorem ineq_Z (n k : ℕ) (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) (z : ℕ) (hz1 : 1 ≤ z) (hz : 2 * z ≤ n) :
    C (multA n k) (multB n k) n z 0 ≤ 0 ∧ S (multA n k) (multB n k) n z 0 ≤ 0 :=
  ⟨ineq_Z_chain n k hk1 hk z hz1 hz, ineq_Z_star n k hk1 hk z hz1 hz⟩

end TTI
