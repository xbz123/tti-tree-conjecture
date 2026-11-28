/-
  Helper lemmas for the forest merge (F) (PROOF.md §5; cloud README Rounds 6–8).

  Notation. `ch n t i = (i+1)(n-2t+i)` (`i < t`) are the chain values, so
  `C a b n t s = ∑_{i<t} g(s + ch n t i)`. For a family `w` of `m` values,
  `U w m x = ∑ (w_i - x)^+` and `L w m x = ∑ (x - w_i)^+`.
  Since `g(s+y) = (y-b')^+ + (a'-y)^+ - a` with `a' = a-s`, `b' = b-s`,
  `C = U(b') + L(a') - t a` (`C_eq`).

  * Case `a' ≤ n`: `C` is superadditive (`C_super`), by
    - Lemma R (`tops_le`): `U_{t1} + U_{t2} ≤ U_{t1+t2}` everywhere; the top-sum difference is
      `M1 p2² + M2 p1² + (K-1) M1 M2 + K (p2 M1 + p1 M2)`, `K = n-1-2t` (notes/F_partial_proof.md §2);
    - Lemma L (`lows_le`): `L_{t1} + L_{t2} ≤ L_{t1+t2}` on `x ≤ n`.
  * Case `a' > n`: with `E(t) = U_t(a') + U_t(b') - S_t`, `FM(t) = t g(s+n-2) + E(t)^+`;
    the CL step (Round 7) and Theorem (W) (Round 8) give `E^+` superadditive.
-/
import TTI.Defs

open Finset BigOperators

namespace TTI

/-- Chain values, 0-indexed. -/
def ch (n : ℤ) (t : ℕ) (i : ℕ) : ℤ := ((i : ℤ) + 1) * (n - 2 * t + i)

/-- Upper tail `∑_{i<m} (w_i - x)^+`. -/
def U (w : ℕ → ℤ) (m : ℕ) (x : ℤ) : ℤ := ∑ i ∈ range m, max (w i - x) 0

/-- Lower tail `∑_{i<m} (x - w_i)^+`. -/
def L (w : ℕ → ℤ) (m : ℕ) (x : ℤ) : ℤ := ∑ i ∈ range m, max (x - w i) 0

/-- Six times the sum of the first `q` values of chain `t`. -/
def cs (n : ℤ) (t q : ℕ) : ℤ :=
  3 * (n - 2 * t) * q * (q + 1) + 2 * ((q : ℤ) - 1) * q * (q + 1)

/-! ### Generic facts about `U`, `L` -/

lemma g_eq (a b x : ℤ) : g a b x = max (x - b) 0 + max (a - x) 0 - a := by
  unfold g
  rcases le_total x a with h | h
  · rw [min_eq_left h, max_eq_left (by linarith : (0 : ℤ) ≤ a - x)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith : a - x ≤ 0)]; ring

lemma U_nonneg (w : ℕ → ℤ) (m : ℕ) (x : ℤ) : 0 ≤ U w m x :=
  sum_nonneg fun _ _ => le_max_right _ _

lemma U_sub_L (w : ℕ → ℤ) (m : ℕ) (x : ℤ) :
    U w m x - L w m x = ∑ i ∈ range m, w i - m * x := by
  unfold U L
  rw [← sum_sub_distrib]
  have : (m : ℤ) * x = ∑ _i ∈ range m, x := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [this, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total (w i) x with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma sum_Ico_sub (w : ℕ → ℤ) (p m : ℕ) (h : p ≤ m) (x : ℤ) :
    ∑ i ∈ Ico p m, (w i - x) = ∑ i ∈ Ico p m, w i - ((m : ℤ) - p) * x := by
  rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h]

lemma U_ge_Ico (w : ℕ → ℤ) (m q : ℕ) (x : ℤ) : ∑ i ∈ Ico q m, (w i - x) ≤ U w m x := by
  unfold U
  calc ∑ i ∈ Ico q m, (w i - x) ≤ ∑ i ∈ Ico q m, max (w i - x) 0 :=
        sum_le_sum fun i _ => le_max_left _ _
    _ ≤ ∑ i ∈ range m, max (w i - x) 0 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [mem_Ico, mem_range] at hi ⊢
        omega
      · intro i _ _; exact le_max_right _ _

/-- A monotone family splits at some `p`: values `≤ x` below `p`, `> x` from `p` on. -/
lemma exists_split (w : ℕ → ℤ) (hw : Monotone w) (m : ℕ) (x : ℤ) :
    ∃ p ≤ m, (∀ i < p, w i ≤ x) ∧ (∀ i, p ≤ i → i < m → x < w i) := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨p, hpm, h1, h2⟩ := ih
    by_cases hpm' : p = m
    · subst hpm'
      by_cases hw' : w p ≤ x
      · refine ⟨p + 1, le_rfl, fun i hi => ?_, fun i hi hi' => by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h1 i h
        · rw [h]; exact hw'
      · push Not at hw'
        refine ⟨p, by omega, h1, fun i hi hi' => ?_⟩
        have : i = p := by omega
        rw [this]; exact hw'
    · refine ⟨p, by omega, h1, fun i hi hi' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
      · exact h2 i hi h
      · have hp : p < m := by omega
        rw [h]
        exact lt_of_lt_of_le (h2 p le_rfl hp) (hw (by omega))

lemma U_eq_of_split (w : ℕ → ℤ) (m p : ℕ) (x : ℤ) (hpm : p ≤ m) (h1 : ∀ i < p, w i ≤ x)
    (h2 : ∀ i, p ≤ i → i < m → x < w i) : U w m x = ∑ i ∈ Ico p m, (w i - x) := by
  unfold U
  rw [← sum_range_add_sum_Ico _ hpm]
  rw [sum_eq_zero (fun i hi => max_eq_right (by have := h1 i (mem_range.mp hi); linarith)),
    zero_add]
  apply sum_congr rfl
  intro i hi
  rw [mem_Ico] at hi
  exact max_eq_left (by have := h2 i hi.1 hi.2; linarith)

/-! ### Chains -/

lemma six_sum_ch (n : ℤ) (t q : ℕ) : 6 * ∑ i ∈ range q, ch n t i = cs n t q := by
  induction q with
  | zero => simp [cs]
  | succ q ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold cs ch
    push_cast
    ring

lemma six_sum_Ico_ch (n : ℤ) (t p q : ℕ) (h : p ≤ q) :
    6 * ∑ i ∈ Ico p q, ch n t i = cs n t q - cs n t p := by
  rw [sum_Ico_eq_sub _ h, mul_sub, six_sum_ch, six_sum_ch]

lemma ch_mono (n : ℤ) (t : ℕ) (h : 2 * (t : ℤ) ≤ n) : Monotone (ch n t) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold ch
  push_cast
  nlinarith

lemma ch_zero (n : ℤ) (t : ℕ) : ch n t 0 = n - 2 * t := by unfold ch; simp

lemma ch_one (n : ℤ) (t : ℕ) : ch n t 1 = 2 * (n - 2 * t + 1) := by unfold ch; norm_num

/-! ### Lemma R: the long chain dominates the two short ones in every upper tail -/

lemma tops_le (n : ℤ) (t1 t2 : ℕ) (hn : 2 * (t1 : ℤ) + 2 * t2 + 2 ≤ n) (x : ℤ) :
    U (ch n t1) t1 x + U (ch n t2) t2 x ≤ U (ch n (t1 + t2)) (t1 + t2) x := by
  obtain ⟨p1, hp1, h11, h12⟩ := exists_split _ (ch_mono n t1 (by linarith)) t1 x
  obtain ⟨p2, hp2, h21, h22⟩ := exists_split _ (ch_mono n t2 (by linarith)) t2 x
  rw [U_eq_of_split _ _ _ _ hp1 h11 h12, U_eq_of_split _ _ _ _ hp2 h21 h22]
  refine le_trans ?_ (U_ge_Ico _ _ (p1 + p2) x)
  rw [sum_Ico_sub _ _ _ hp1, sum_Ico_sub _ _ _ hp2, sum_Ico_sub _ _ _ (by omega)]
  have e1 := six_sum_Ico_ch n t1 p1 t1 hp1
  have e2 := six_sum_Ico_ch n t2 p2 t2 hp2
  have e3 := six_sum_Ico_ch n (t1 + t2) (p1 + p2) (t1 + t2) (by omega)
  obtain ⟨M1, rfl⟩ := Nat.exists_eq_add_of_le hp1
  obtain ⟨M2, rfl⟩ := Nat.exists_eq_add_of_le hp2
  obtain ⟨K, hK⟩ : ∃ K : ℕ, n = 2 * ((p1 : ℤ) + M1 + p2 + M2) + 2 + K :=
    ⟨(n - 2 * ((p1 : ℤ) + M1 + p2 + M2) - 2).toNat, by push_cast at hn; omega⟩
  subst hK
  unfold cs at e1 e2 e3
  push_cast at e1 e2 e3 ⊢
  have hpos : (0 : ℤ) ≤ M1 * p2 ^ 2 + M2 * p1 ^ 2 + K * M1 * M2 +
      (1 + K) * (p2 * M1 + p1 * M2) := by positivity
  nlinarith

/-! ### Lemma L: lower tails on `x ≤ n` -/

lemma first_terms (c n A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : c ≤ n) :
    max (c - (n - 2 * A)) 0 + max (c - (n - 2 * B)) 0 ≤ max (c - (n - 2 * (A + B))) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

lemma lows_le_aux (n : ℤ) (t1 t2 : ℕ) (h1 : 1 ≤ t1) (h2 : 1 ≤ t2)
    (hn : 2 * (t1 : ℤ) + 2 * t2 + 2 ≤ n) (c : ℤ) (hc : c ≤ n) (hc2 : c ≤ ch n t2 1) :
    L (ch n t1) t1 c + L (ch n t2) t2 c ≤ L (ch n (t1 + t2)) (t1 + t2) c := by
  have hmono := ch_mono n t2 (by linarith)
  obtain ⟨u1, rfl⟩ : ∃ u, t1 = u + 1 := ⟨t1 - 1, by omega⟩
  obtain ⟨u2, rfl⟩ : ∃ u, t2 = u + 1 := ⟨t2 - 1, by omega⟩
  have hX2 : L (ch n (u2 + 1)) (u2 + 1) c = max (c - ch n (u2 + 1) 0) 0 := by
    unfold L
    rw [sum_range_succ', sum_eq_zero, zero_add]
    intro i _
    apply max_eq_right
    have := hmono (show 1 ≤ i + 1 by omega)
    linarith
  have hY : ∑ i ∈ range (u1 + 1), max (c - ch n (u1 + 1 + (u2 + 1)) i) 0 ≤
      L (ch n (u1 + 1 + (u2 + 1))) (u1 + 1 + (u2 + 1)) c := by
    unfold L
    apply sum_le_sum_of_subset_of_nonneg (range_mono (show u1 + 1 ≤ u1 + 1 + (u2 + 1) by omega))
    intro i _ _; exact le_max_right _ _
  refine le_trans ?_ hY
  rw [hX2]
  unfold L
  rw [sum_range_succ', sum_range_succ']
  have hterm : ∀ i ∈ range u1, max (c - ch n (u1 + 1) (i + 1)) 0 ≤
      max (c - ch n (u1 + 1 + (u2 + 1)) (i + 1)) 0 := by
    intro i _
    apply max_le_max _ le_rfl
    unfold ch
    push_cast
    nlinarith
  have hsum := sum_le_sum hterm
  have h0 := first_terms c n ((u1 : ℤ) + 1) ((u2 : ℤ) + 1) (by positivity) (by positivity) hc
  rw [ch_zero, ch_zero, ch_zero]
  push_cast
  have e : (2 : ℤ) * ((u1 : ℤ) + 1 + ((u2 : ℤ) + 1)) = 2 * (((u1 : ℤ) + 1) + ((u2 : ℤ) + 1)) := rfl
  linarith

lemma lows_le (n : ℤ) (t1 t2 : ℕ) (h1 : 1 ≤ t1) (h2 : 1 ≤ t2)
    (hn : 2 * (t1 : ℤ) + 2 * t2 + 2 ≤ n) (c : ℤ) (hc : c ≤ n) :
    L (ch n t1) t1 c + L (ch n t2) t2 c ≤ L (ch n (t1 + t2)) (t1 + t2) c := by
  by_cases hc2 : c ≤ ch n t2 1
  · exact lows_le_aux n t1 t2 h1 h2 hn c hc hc2
  · have hc1 : c ≤ ch n t1 1 := by
      by_contra hc1
      push Not at hc1 hc2
      rw [ch_one] at hc1 hc2
      linarith
    have := lows_le_aux n t2 t1 h2 h1 (by linarith) c hc hc1
    rw [add_comm t2 t1] at this
    linarith

/-! ### Case `a - s ≤ n`: `C` is superadditive and dominates the leaves -/

lemma C_eq (a b n : ℤ) (t : ℕ) (s : ℤ) :
    C a b n t s = U (ch n t) t (b - s) + L (ch n t) t (a - s) - t * a := by
  unfold C U L
  rw [← sum_add_distrib]
  have : (t : ℤ) * a = ∑ _i ∈ range t, a := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [this, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [g_eq]
  unfold ch
  have e1 : s + ((i : ℤ) + 1) * (n - 2 * t + i) - b = ((i : ℤ) + 1) * (n - 2 * t + i) - (b - s) := by
    ring
  have e2 : a - (s + ((i : ℤ) + 1) * (n - 2 * t + i)) = a - s - ((i : ℤ) + 1) * (n - 2 * t + i) := by
    ring
  rw [e1, e2]

lemma C_super (a b n : ℤ) (t1 t2 : ℕ) (s : ℤ) (hn : 2 * (t1 : ℤ) + 2 * t2 + 2 ≤ n)
    (ha : a - s ≤ n) : C a b n t1 s + C a b n t2 s ≤ C a b n (t1 + t2) s := by
  rcases Nat.eq_zero_or_pos t1 with rfl | h1
  · simp [C]
  rcases Nat.eq_zero_or_pos t2 with rfl | h2
  · simp [C]
  rw [C_eq, C_eq, C_eq]
  have hR := tops_le n t1 t2 hn (b - s)
  have hL := lows_le n t1 t2 h1 h2 hn (a - s) ha
  push_cast
  linarith

lemma C_one (a b n s : ℤ) : C a b n 1 s = g a b (s + n - 2) := by
  unfold C
  rw [sum_range_one]
  congr 1
  push_cast
  ring

lemma C_ge_leaves (a b n s : ℤ) (ha : a - s ≤ n) (T : ℕ) (hT : 2 * (T : ℤ) + 2 ≤ n) :
    (T : ℤ) * g a b (s + n - 2) ≤ C a b n T s := by
  induction T with
  | zero => simp [C]
  | succ T ih =>
    have h1 := ih (by push_cast at hT; linarith)
    have h2 := C_super a b n T 1 s (by push_cast at hT ⊢; linarith) ha
    rw [C_one] at h2
    push_cast
    linarith

lemma F_low (a b n : ℤ) (t1 t2 : ℕ) (s : ℤ) (hn : 2 * (t1 : ℤ) + 2 * t2 + 2 ≤ n)
    (ha : a - s ≤ n) : FM a b n t1 s + FM a b n t2 s ≤ FM a b n (t1 + t2) s := by
  have hC1 := C_ge_leaves a b n s ha t1 (by linarith)
  have hC2 := C_ge_leaves a b n s ha t2 (by linarith)
  unfold FM
  rw [max_eq_left hC1, max_eq_left hC2]
  exact le_trans (C_super a b n t1 t2 s hn ha) (le_max_left _ _)

/-! ### Case `a - s > n`: the excess `E(t) = U_t(x) + U_t(y) - S_t` -/

/-- `S_T = ∑ chain - T (n-2)`. -/
def SS (n : ℤ) (T : ℕ) : ℤ := ∑ i ∈ range T, ch n T i - T * (n - 2)

/-- `E(T) = U_T(x) + U_T(y) - S_T`. -/
def EE (n x y : ℤ) (T : ℕ) : ℤ := U (ch n T) T x + U (ch n T) T y - SS n T

lemma six_SS (n : ℤ) (T : ℕ) : 6 * SS n T = cs n T T - 6 * T * (n - 2) := by
  unfold SS; rw [mul_sub, six_sum_ch]; ring

lemma six_SS' (n : ℤ) (T : ℕ) : 6 * SS n T = T * ((T : ℤ) - 1) * (3 * n - 4 * T - 10) := by
  rw [six_SS]; unfold cs; ring

lemma SS_nonneg (n : ℤ) (T : ℕ) (h : 2 * (T : ℤ) + 2 ≤ n) : 0 ≤ SS n T := by
  have e := six_SS' n T
  rcases Nat.lt_or_ge T 2 with hT | hT
  · interval_cases T <;> simp at e <;> linarith
  · have h1 : (0 : ℤ) ≤ (T : ℤ) * ((T : ℤ) - 1) := by
      have : (2 : ℤ) ≤ T := by exact_mod_cast hT
      nlinarith
    have h2 : (0 : ℤ) ≤ 3 * n - 4 * T - 10 := by
      have : (2 : ℤ) ≤ T := by exact_mod_cast hT
      linarith
    nlinarith [mul_nonneg h1 h2]

lemma SS_pos (n : ℤ) (T : ℕ) (hT : 2 ≤ T) (h : 4 * (T : ℤ) + 2 ≤ n) : 0 < SS n T := by
  have e := six_SS' n T
  have : (2 : ℤ) ≤ T := by exact_mod_cast hT
  have h1 : (0 : ℤ) < (T : ℤ) * ((T : ℤ) - 1) := by nlinarith
  have h2 : (0 : ℤ) < 3 * n - 4 * T - 10 := by linarith
  nlinarith [mul_pos h1 h2]

lemma C_eq_E (a b n s : ℤ) (T : ℕ) (ha : n < a - s) (hab : a ≤ b) :
    C a b n T s = T * g a b (s + n - 2) + EE n (a - s) (b - s) T := by
  rw [C_eq]
  have hL := U_sub_L (ch n T) T (a - s)
  have hg : g a b (s + n - 2) = -(s + n - 2) := by
    rw [g_eq, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [hg]
  unfold EE SS
  linarith

lemma FM_eq_E (a b n s : ℤ) (T : ℕ) (ha : n < a - s) (hab : a ≤ b) :
    FM a b n T s = T * g a b (s + n - 2) + max (EE n (a - s) (b - s) T) 0 := by
  unfold FM
  rw [C_eq_E a b n s T ha hab]
  rcases le_total (EE n (a - s) (b - s) T) 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith), add_zero]
  · rw [max_eq_left h, max_eq_left (by linarith)]

lemma EE_zero (n x y : ℤ) : EE n x y 0 = 0 := by simp [EE, SS, U]

lemma EE_one (n x y : ℤ) (hx : n < x) (hy : n < y) : EE n x y 1 = 0 := by
  unfold EE SS U
  simp only [sum_range_one, ch_zero]
  rw [max_eq_right (by push_cast; linarith), max_eq_right (by push_cast; linarith)]
  push_cast; ring

/-! #### CL step (Round 7): `E(T) > 0 ⇒ E(T+1) ≥ E(T)` -/

/-- Positivity certificate of the CL step (`clstep_proof.py`), written as `6Q ≥ 0`. -/
lemma cl_cert (n : ℤ) (T p q : ℕ) (k μ R E : ℕ) (hT : T = 2 * k + μ + R + 1) (hp : p = k + R)
    (hq : q = k + μ + R) (hm : 1 ≤ k + μ)
    (hE : ((R : ℤ) + 1) * (n - 2 * T - 2) = 2 * T + 1 + E) :
    0 ≤ (cs n T T - 6 * T * (n - 2)) - ((cs n T T - cs n T (p + 1)) - 6 * ((T : ℤ) - p - 1) * ch n T p)
      - ((cs n T T - cs n T (q + 1)) - 6 * ((T : ℤ) - q - 1) * ch n T q)
      + 6 * ((T : ℤ) - p - 1) * (2 * T - ((p : ℤ) + q + 2 - T - 1) * (n - 2 * T - 2)) := by
  subst hT hp hq
  unfold cs ch at *
  push_cast at *
  set A1 : ℤ := 3 * (2 * (k : ℤ) ^ 2 + 2 * k * μ + 2 * k * (R + 1) - 2 * k + (R + 1) ^ 2 - (R + 1))
    with hA1
  -- `6Q = A0 + n A1`; multiply by `r = R+1` and use `r n = r(2T+2) + 2T + 1 + E`.
  have key : ∀ Q : ℤ, ((R : ℤ) + 1) * Q = ((R : ℤ) + 1) * (Q - n * A1) +
      (((R : ℤ) + 1) * (2 * (2 * (k : ℤ) + μ + R + 1) + 2) + 2 * (2 * (k : ℤ) + μ + R + 1) + 1 + E) * A1 := by
    intro Q
    linear_combination A1 * hE
  have hR : (0 : ℤ) < (R : ℤ) + 1 := by positivity
  refine (mul_nonneg_iff_of_pos_left hR).mp ?_
  rw [key, hA1]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨M, rfl⟩ : ∃ M, μ = M + 1 := ⟨μ - 1, by omega⟩
    push_cast
    ring_nf
    positivity
  · obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    push_cast
    ring_nf
    positivity

lemma EE_step (n x y : ℤ) (T : ℕ) (hT : 2 * (T : ℤ) + 4 ≤ n) (hx : n < x) (hxy : x ≤ y)
    (hE : 0 < EE n x y T) : EE n x y T ≤ EE n x y (T + 1) := by
  have hshift : ∀ z, n ≤ z →
      U (ch n (T + 1)) (T + 1) z = U (ch n T) T (z - (n - 2 * T - 2)) := by
    intro z hz
    unfold U
    rw [sum_range_succ', ch_zero, max_eq_right (by push_cast; linarith), add_zero]
    apply sum_congr rfl
    intro i _
    congr 1
    unfold ch; push_cast; ring
  have hS : SS n (T + 1) = SS n T + T * (n - 2 * T - 2) - 2 * T := by
    unfold SS
    rw [sum_range_succ', ch_zero]
    have : ∑ i ∈ range T, ch n (T + 1) (i + 1) = ∑ i ∈ range T, ch n T i + T * (n - 2 * T - 2) := by
      rw [show (T : ℤ) * (n - 2 * T - 2) = ∑ _i ∈ range T, (n - 2 * (T : ℤ) - 2) by
        rw [sum_const, card_range, nsmul_eq_mul], ← sum_add_distrib]
      apply sum_congr rfl; intro i _; unfold ch; push_cast; ring
    rw [this]; push_cast; ring
  have hSn := SS_nonneg n T (by linarith)
  unfold EE at hE ⊢
  rw [hshift x hx.le, hshift y (by linarith), hS]
  have hmono := ch_mono n T (by linarith)
  obtain ⟨p, hpT, hp1, hp2⟩ := exists_split _ hmono T x
  obtain ⟨q, hqT, hq1, hq2⟩ := exists_split _ hmono T y
  have hpq : p ≤ q := by
    by_contra h
    push Not at h
    have := hq2 q le_rfl (by omega)
    have := hp1 q h
    linarith
  have hUx := U_eq_of_split _ _ _ _ hpT hp1 hp2
  have hUy := U_eq_of_split _ _ _ _ hqT hq1 hq2
  have hbx := U_ge_Ico (ch n T) T p (x - (n - 2 * T - 2))
  have hby := U_ge_Ico (ch n T) T q (y - (n - 2 * T - 2))
  rw [sum_Ico_sub _ _ _ hpT] at hUx hbx
  rw [sum_Ico_sub _ _ _ hqT] at hUy hby
  by_cases hr : ((p : ℤ) + q - T) * (n - 2 * T - 2) ≤ 2 * T
  · linarith
  push Not at hr
  -- now `p ≥ 1`, `p < T`
  have hp0 : 1 ≤ p := by
    by_contra h
    have : p = 0 := by omega
    subst this
    have hq' : (q : ℤ) ≤ T := by exact_mod_cast hqT
    have : ((q : ℤ) - T) * (n - 2 * T - 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    push_cast at hr
    linarith
  have hpT' : p < T := by
    by_contra h
    have hpe : p = T := by omega
    have hqe : q = T := by omega
    subst hpe
    rw [hqe] at hUy
    simp at hUx hUy
    linarith
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hbx' := U_ge_Ico (ch n T) T p' (x - (n - 2 * T - 2))
  rw [sum_eq_sum_Ico_succ_bot (by omega : p' < T), sum_Ico_sub _ _ _ (by omega)] at hbx'
  have hXp := hp1 p' (by omega)
  have hXq := hq1 q' (by omega)
  -- the certificate
  obtain ⟨k, hk⟩ : ∃ k, T = q' + 1 + k := ⟨T - q' - 1, by omega⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, q' = p' + μ := ⟨q' - p', by omega⟩
  have hr1 : T ≤ p' + q' + 1 := by
    by_contra h
    push Not at h
    have : ((p' + 1 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - T ≤ 0 := by push_cast; omega
    have := mul_nonpos_of_nonpos_of_nonneg this (by linarith : (0 : ℤ) ≤ n - 2 * T - 2)
    linarith
  obtain ⟨R, hR⟩ : ∃ R, p' + q' + 1 = T + R := ⟨p' + q' + 1 - T, by omega⟩
  have hrr : ((p' + 1 : ℕ) : ℤ) + ((q' + 1 : ℕ) : ℤ) - T = (R : ℤ) + 1 := by push_cast; omega
  obtain ⟨E, hE'⟩ : ∃ E : ℕ, ((R : ℤ) + 1) * (n - 2 * T - 2) = 2 * T + 1 + E := by
    refine ⟨(((R : ℤ) + 1) * (n - 2 * T - 2) - 2 * T - 1).toNat, ?_⟩
    rw [hrr] at hr
    omega
  have hcert := cl_cert n T p' q' k μ R E (by omega) (by omega) (by omega) (by omega) hE'
  have e6 := six_SS n T
  have eA := six_sum_Ico_ch n T (p' + 1) T (by omega)
  have eB := six_sum_Ico_ch n T (q' + 1) T (by omega)
  have hm1 : (1 : ℤ) ≤ (T : ℤ) - p' - 1 := by
    have : p' + 2 ≤ T := by omega
    have : ((p' + 2 : ℕ) : ℤ) ≤ T := by exact_mod_cast this
    push_cast at this; linarith
  have hqT1 : (0 : ℤ) ≤ (T : ℤ) - (q' + 1) := by
    have : q' + 1 ≤ T := by omega
    have : ((q' + 1 : ℕ) : ℤ) ≤ T := by exact_mod_cast this
    push_cast at this; linarith
  push_cast at hUx hUy hbx hby hbx' hr eA eB ⊢
  have hUy' : U (ch n T) T y ≤
      ∑ i ∈ Ico (q' + 1) T, ch n T i - ((T : ℤ) - (q' + 1)) * ch n T q' := by
    rw [hUy]
    have := mul_le_mul_of_nonneg_left hXq hqT1
    linarith
  -- `α = x - X_{p'}` is small: `m α < m (2T - (r-1) Φ)`
  have hmα : ((T : ℤ) - p' - 1) * ((x - ch n T p') -
      (2 * T - ((p' : ℤ) + q' + 2 - T - 1) * (n - 2 * T - 2))) < 0 := by
    linarith
  have hα : (x - ch n T p') < 2 * T - ((p' : ℤ) + q' + 2 - T - 1) * (n - 2 * T - 2) := by
    by_contra h
    push Not at h
    have := mul_nonneg (by linarith : (0 : ℤ) ≤ (T : ℤ) - p' - 1) (sub_nonneg.mpr h)
    linarith
  have hrr' : ((p' : ℤ) + 1) + ((q' : ℤ) + 1) - T = (R : ℤ) + 1 := by push_cast at hrr; linarith
  linarith

lemma EE_mono (n x y : ℤ) (hx : n < x) (hxy : x ≤ y) (t1 : ℕ) (hE : 0 < EE n x y t1) :
    ∀ d : ℕ, 2 * ((t1 : ℤ) + d) + 2 ≤ n → EE n x y t1 ≤ EE n x y (t1 + d) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    push_cast at h
    have h1 := ih (by linarith)
    have h2 := EE_step n x y (t1 + d) (by push_cast; linarith) hx hxy (by linarith)
    rw [← add_assoc]
    linarith

/-! #### Theorem (W) (Round 8) and the CC case -/

set_option maxRecDepth 8000 in
/-- Cell certificate (`Pproof.py`, part 1), times 36: `S2 (β0 - K) ≥ β0 W2(s)`. -/
lemma cell_cert (n : ℤ) (t1 t2 p1 q : ℕ) (σ a j δ e : ℕ)
    (hq : q = σ + 1) (ht2 : t2 = q + 2 + a) (hp1 : p1 = q + 1 + j) (ht1 : t1 = t2 + j + δ)
    (hn : n = 2 * ((t1 : ℤ) + t2) + 2 + e) :
    0 ≤ (cs n t2 t2 - 6 * t2 * (n - 2)) *
          ((cs n (t1 + t2) (t1 + t2) - cs n (t1 + t2) (p1 + (q + 1))) - (cs n t1 t1 - cs n t1 p1) -
            (cs n t2 t2 - cs n t2 (q + 1)))
        - 6 * ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) *
          ((cs n t2 t2 - cs n t2 (q + 1)) - 6 * ((t2 : ℤ) - (q + 1)) * ch n t2 q) := by
  have hq' : (q : ℤ) = σ + 1 := by rw [hq]; push_cast; ring
  have ht2' : (t2 : ℤ) = q + 2 + a := by rw [ht2]; push_cast; ring
  have hp1' : (p1 : ℤ) = q + 1 + j := by rw [hp1]; push_cast; ring
  have ht1' : (t1 : ℤ) = t2 + j + δ := by rw [ht1]; push_cast; ring
  unfold cs ch
  push_cast
  rw [hn, ht1', hp1', ht2', hq']
  ring_nf
  positivity

/-- First cell, `e = n - 2t - 2 ≥ 2`: `β0 (t2 - 1) ≥ S2` (`Pproof.py`, part 2). -/
lemma sig_cert (n : ℤ) (t1 t2 : ℕ) (a δ E : ℕ) (ht2 : t2 = a + 2) (ht1 : t1 = t2 + δ)
    (hn : n = 2 * ((t1 : ℤ) + t2) + 4 + E) :
    0 ≤ 6 * ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * ((t2 : ℤ) - 1) -
      (cs n t2 t2 - 6 * t2 * (n - 2)) := by
  have ht2' : (t2 : ℤ) = a + 2 := by rw [ht2]; push_cast; ring
  have ht1' : (t1 : ℤ) = t2 + δ := by rw [ht1]; push_cast; ring
  unfold cs
  rw [hn, ht1', ht2']
  ring_nf
  positivity

/-- First cell, `e = 1`: `β0 (t2 - 1)(Y_p - n) ≥ S2 K(p,1)`, times 36 (`Pproof.py`, part 2). -/
lemma first_cert (n : ℤ) (t1 t2 p1 : ℕ) (π a δ : ℕ) (hp : p1 = π + 1) (ht2 : t2 = a + 2)
    (ht1 : t1 = t2 + π + δ) (hn : n = 2 * ((t1 : ℤ) + t2) + 3) :
    0 ≤ 36 * ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * ((t2 : ℤ) - 1) * (ch n (t1 + t2) p1 - n)
      - (cs n t2 t2 - 6 * t2 * (n - 2)) *
        (6 * (ch n (t1 + t2) p1 - n - t2 * ((p1 : ℤ) - 1) * (p1 + 2))) := by
  have hp' : (p1 : ℤ) = π + 1 := by rw [hp]; push_cast; ring
  have ht2' : (t2 : ℤ) = a + 2 := by rw [ht2]; push_cast; ring
  have ht1' : (t1 : ℤ) = t2 + π + δ := by rw [ht1]; push_cast; ring
  unfold cs ch
  push_cast
  rw [hn, ht1', hp', ht2']
  ring_nf
  positivity

/-- The piecewise-linear step in the first cell. -/
lemma piece (S c Δ ζ K : ℤ) (hS : 0 ≤ S) (hc : 0 ≤ c) (hζ : 0 ≤ ζ) (hKΔ : K ≤ Δ)
    (hcert : S * K ≤ c * Δ) : S * K ≤ S * max (Δ - ζ) 0 + c * ζ := by
  have hSK : S * K ≤ S * Δ := mul_le_mul_of_nonneg_left hKΔ hS
  rcases le_or_gt ζ Δ with hz | hz
  · rw [max_eq_left (by linarith)]
    rcases le_or_gt Δ 0 with hΔ | hΔ
    · have e1 : S * (Δ - ζ) = 0 := by rw [show Δ - ζ = 0 by linarith, mul_zero]
      have e2 : c * ζ = 0 := by rw [show ζ = 0 by linarith, mul_zero]
      have := mul_nonpos_of_nonneg_of_nonpos hS (show K ≤ 0 by linarith)
      linarith
    · have h1 := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hSK)
      have h2 := mul_nonneg hζ (sub_nonneg.mpr hcert)
      by_contra hneg
      push Not at hneg
      have h3 := mul_lt_mul_of_pos_left hneg hΔ
      linarith
  · rw [max_eq_right (by linarith)]
    rcases le_or_gt 0 Δ with hΔ | hΔ
    · have : c * Δ ≤ c * ζ := mul_le_mul_of_nonneg_left hz.le hc
      linarith
    · have : S * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS (by linarith)
      have : 0 ≤ c * ζ := mul_nonneg hc hζ
      linarith

/-- Theorem (W): `S2 β(x) ≥ β0 U_{X2}(x)` for `x ≥ n`, `2 ≤ t2 ≤ t1`. -/
lemma thmW (n : ℤ) (t1 t2 : ℕ) (h2 : 2 ≤ t2) (h21 : t2 ≤ t1)
    (hn : 2 * (t1 : ℤ) + 2 * t2 + 2 ≤ n) (x : ℤ) (hx : n ≤ x) :
    ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * U (ch n t2) t2 x ≤
      SS n t2 * (U (ch n (t1 + t2)) (t1 + t2) x - U (ch n t1) t1 x - U (ch n t2) t2 x) := by
  have hβ0 : (0 : ℤ) ≤ (t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2) :=
    mul_nonneg (by positivity) (by linarith)
  have hS := SS_nonneg n t2 (by linarith)
  have hR := tops_le n t1 t2 hn x
  have hm1 := ch_mono n t1 (by linarith)
  have hm2 := ch_mono n t2 (by linarith)
  have ht21 : (t2 : ℤ) ≤ t1 := by exact_mod_cast h21
  obtain ⟨p1, hp1, h11, h12⟩ := exists_split _ hm1 t1 x
  obtain ⟨p2, hp2, h21', h22⟩ := exists_split _ hm2 t2 x
  have hp2pos : 1 ≤ p2 := by
    by_contra h
    have := h22 0 (by omega) (by omega)
    rw [ch_zero] at this
    linarith
  have hp21 : p2 ≤ p1 := by
    by_contra h
    push Not at h
    have a1 := h12 p1 le_rfl (by omega)
    have a2 := h21' p1 h
    have : ch n t1 p1 ≤ ch n t2 p1 := by
      unfold ch
      have := mul_nonneg (by positivity : (0 : ℤ) ≤ (p1 : ℤ) + 1) (sub_nonneg.mpr ht21)
      linarith
    linarith
  rcases eq_or_lt_of_le hp2 with hp2e | hp2lt
  · have h0 : U (ch n t2) t2 x = 0 := by
      rw [U_eq_of_split _ _ _ _ hp2 h21' h22, hp2e]; simp
    rw [h0, mul_zero]
    exact mul_nonneg hS (by linarith)
  have hp1d : p1 ≤ p2 + (t1 - t2) := by
    by_contra h
    push Not at h
    have a1 := h11 (p2 + (t1 - t2)) h
    have a2 := h22 p2 le_rfl hp2lt
    have : ch n t2 p2 ≤ ch n t1 (p2 + (t1 - t2)) := by
      unfold ch
      push_cast [Nat.cast_sub h21]
      have := mul_nonneg (sub_nonneg.mpr ht21) (by linarith : (0 : ℤ) ≤ n - t1 - t2 - 1)
      linarith
    linarith
  have hU1 := U_eq_of_split _ _ _ _ hp1 h11 h12
  have hU2 := U_eq_of_split _ _ _ _ hp2 h21' h22
  rw [sum_Ico_sub _ _ _ hp1] at hU1
  rw [sum_Ico_sub _ _ _ hp2] at hU2
  have hY := U_ge_Ico (ch n (t1 + t2)) (t1 + t2) (p1 + p2) x
  rw [sum_Ico_sub _ _ _ (by omega)] at hY
  have e1 := six_sum_Ico_ch n t1 p1 t1 hp1
  have e2 := six_sum_Ico_ch n t2 p2 t2 hp2
  have e3 := six_sum_Ico_ch n (t1 + t2) (p1 + p2) (t1 + t2) (by omega)
  have eS := six_SS n t2
  have hβB : (∑ i ∈ Ico (p1 + p2) (t1 + t2), ch n (t1 + t2) i) - (∑ i ∈ Ico p1 t1, ch n t1 i) -
      (∑ i ∈ Ico p2 t2, ch n t2 i) ≤
      U (ch n (t1 + t2)) (t1 + t2) x - U (ch n t1) t1 x - U (ch n t2) t2 x := by
    rw [hU1, hU2]
    push_cast at hY ⊢
    linarith
  rcases eq_or_lt_of_le hp2pos with hp2one | hp2two
  · -- first cell `p2 = 1`, `x ∈ [n, X2_1)`
    subst hp2one
    have hp1pos : 1 ≤ p1 := hp21
    have hY0 := U_ge_Ico (ch n (t1 + t2)) (t1 + t2) p1 x
    rw [sum_eq_sum_Ico_succ_bot (by omega : p1 < t1 + t2), sum_Ico_sub _ _ _ (by omega)] at hY0
    have hβB' : (∑ i ∈ Ico (p1 + 1) (t1 + t2), ch n (t1 + t2) i) - (∑ i ∈ Ico p1 t1, ch n t1 i) -
        (∑ i ∈ Ico 1 t2, ch n t2 i) + (ch n (t1 + t2) p1 - x) ≤
        U (ch n (t1 + t2)) (t1 + t2) x - U (ch n t1) t1 x - U (ch n t2) t2 x := by
      rw [hU1, hU2]
      push_cast at hY0 ⊢
      linarith
    have hK : (cs n (t1 + t2) (t1 + t2) - cs n (t1 + t2) (p1 + 1)) - (cs n t1 t1 - cs n t1 p1) -
        (cs n t2 t2 - cs n t2 1) = 6 * ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) -
          6 * (ch n (t1 + t2) p1 - n - t2 * ((p1 : ℤ) - 1) * (p1 + 2)) := by
      unfold cs ch; push_cast; ring
    have hcs1 : cs n t2 1 = 6 * (n - 2 * t2) := by unfold cs; push_cast; ring
    have hU2' : U (ch n t2) t2 x = SS n t2 - ((t2 : ℤ) - 1) * (x - n) := by
      rw [hU2]; push_cast; linarith
    have hB : (∑ i ∈ Ico (p1 + 1) (t1 + t2), ch n (t1 + t2) i) - (∑ i ∈ Ico p1 t1, ch n t1 i) -
        (∑ i ∈ Ico 1 t2, ch n t2 i) = (t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2) -
          (ch n (t1 + t2) p1 - n - t2 * ((p1 : ℤ) - 1) * (p1 + 2)) := by
      linarith
    have hKΔ : 0 ≤ (t2 : ℤ) * ((p1 : ℤ) - 1) * (p1 + 2) := by
      have : (1 : ℤ) ≤ p1 := by exact_mod_cast hp1pos
      have : (0 : ℤ) ≤ (p1 : ℤ) - 1 := by linarith
      positivity
    obtain ⟨e, he⟩ : ∃ e : ℕ, n = 2 * ((t1 : ℤ) + t2) + 2 + e :=
      ⟨(n - 2 * ((t1 : ℤ) + t2) - 2).toNat, by omega⟩
    rcases Nat.lt_or_ge e 2 with he2 | he2
    · interval_cases e
      · -- `e = 0`: `β0 = 0`
        have : n - 2 * ((t1 : ℤ) + t2) - 2 = 0 := by push_cast at he; linarith
        rw [this, mul_zero, zero_mul]
        exact mul_nonneg hS (by linarith)
      · -- `e = 1`
        have hc := first_cert n t1 t2 p1 (p1 - 1) (t2 - 2) (t1 - t2 - (p1 - 1)) (by omega)
          (by omega) (by omega) (by push_cast at he; linarith)
        have hcert : SS n t2 * (ch n (t1 + t2) p1 - n - t2 * ((p1 : ℤ) - 1) * (p1 + 2)) ≤
            ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * ((t2 : ℤ) - 1) * (ch n (t1 + t2) p1 - n) := by
          have key : 36 * (((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * ((t2 : ℤ) - 1) *
              (ch n (t1 + t2) p1 - n) - SS n t2 *
                (ch n (t1 + t2) p1 - n - t2 * ((p1 : ℤ) - 1) * (p1 + 2))) =
              36 * ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * ((t2 : ℤ) - 1) *
                (ch n (t1 + t2) p1 - n) - (6 * SS n t2) *
                (6 * (ch n (t1 + t2) p1 - n - t2 * ((p1 : ℤ) - 1) * (p1 + 2))) := by ring
          rw [eS] at key
          linarith
        have ht2two : (2 : ℤ) ≤ t2 := by exact_mod_cast h2
        have hc' : (0 : ℤ) ≤ ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * ((t2 : ℤ) - 1) :=
          mul_nonneg hβ0 (by linarith)
        have hpc := piece (SS n t2) (((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * ((t2 : ℤ) - 1))
          (ch n (t1 + t2) p1 - n) (x - n)
          (ch n (t1 + t2) p1 - n - t2 * ((p1 : ℤ) - 1) * (p1 + 2)) hS hc' (by linarith)
          (by linarith) hcert
        have hβm : (∑ i ∈ Ico (p1 + 1) (t1 + t2), ch n (t1 + t2) i) - (∑ i ∈ Ico p1 t1, ch n t1 i) -
            (∑ i ∈ Ico 1 t2, ch n t2 i) + max (ch n (t1 + t2) p1 - n - (x - n)) 0 ≤
            U (ch n (t1 + t2)) (t1 + t2) x - U (ch n t1) t1 x - U (ch n t2) t2 x := by
          rcases le_total (ch n (t1 + t2) p1 - n - (x - n)) 0 with hm | hm
          · rw [max_eq_right hm]; linarith
          · rw [max_eq_left hm]; linarith
        have h5 := mul_le_mul_of_nonneg_left hβm hS
        rw [hB] at h5
        have h6 := congrArg (fun z => ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * z) hU2'
        linarith
    · -- `e ≥ 2`: `β0 (t2 - 1) ≥ S2`
      have hσ := sig_cert n t1 t2 (t2 - 2) (t1 - t2) (e - 2) (by omega) (by omega)
        (by push_cast [Nat.cast_sub he2] at he ⊢; linarith)
      have hb1 : (t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2) - (x - n) ≤
          U (ch n (t1 + t2)) (t1 + t2) x - U (ch n t1) t1 x - U (ch n t2) t2 x := by
        linarith
      have h3 := mul_le_mul_of_nonneg_left hb1 hS
      have h4 : 0 ≤ (((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * ((t2 : ℤ) - 1) - SS n t2) *
          (x - n) := mul_nonneg (by linarith) (by linarith)
      have h6 := congrArg (fun z => ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * z) hU2'
      linarith
  · -- cells `2 ≤ p2 < t2`
    obtain ⟨q, rfl⟩ : ∃ q, p2 = q + 1 := ⟨p2 - 1, by omega⟩
    have hXq := h21' q (by omega)
    have hW : U (ch n t2) t2 x ≤
        ∑ i ∈ Ico (q + 1) t2, ch n t2 i - ((t2 : ℤ) - (q + 1)) * ch n t2 q := by
      rw [hU2]
      have h0 : (0 : ℤ) ≤ (t2 : ℤ) - (q + 1) := by
        have : ((q + 1 : ℕ) : ℤ) ≤ t2 := by exact_mod_cast hp2
        push_cast at this; linarith
      have := mul_le_mul_of_nonneg_left hXq h0
      push_cast
      linarith
    obtain ⟨j, hj⟩ : ∃ j, p1 = q + 1 + j := ⟨p1 - (q + 1), by omega⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, t1 = t2 + j + δ := ⟨t1 - t2 - j, by omega⟩
    obtain ⟨σ, hσ⟩ : ∃ σ, q = σ + 1 := ⟨q - 1, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a, t2 = q + 2 + a := ⟨t2 - q - 2, by omega⟩
    obtain ⟨e, he⟩ : ∃ e : ℕ, n = 2 * ((t1 : ℤ) + t2) + 2 + e :=
      ⟨(n - 2 * ((t1 : ℤ) + t2) - 2).toNat, by omega⟩
    have hc := cell_cert n t1 t2 p1 q σ a j δ e hσ ha hj hδ he
    have eB : 6 * ((∑ i ∈ Ico (p1 + (q + 1)) (t1 + t2), ch n (t1 + t2) i) -
        (∑ i ∈ Ico p1 t1, ch n t1 i) - (∑ i ∈ Ico (q + 1) t2, ch n t2 i)) =
        (cs n (t1 + t2) (t1 + t2) - cs n (t1 + t2) (p1 + (q + 1))) - (cs n t1 t1 - cs n t1 p1) -
          (cs n t2 t2 - cs n t2 (q + 1)) := by
      rw [mul_sub, mul_sub, e3, e1, e2]
    have eW : 6 * (∑ i ∈ Ico (q + 1) t2, ch n t2 i - ((t2 : ℤ) - (q + 1)) * ch n t2 q) =
        (cs n t2 t2 - cs n t2 (q + 1)) - 6 * ((t2 : ℤ) - (q + 1)) * ch n t2 q := by
      rw [mul_sub, e2]; ring
    have hmain : ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) *
        (∑ i ∈ Ico (q + 1) t2, ch n t2 i - ((t2 : ℤ) - (q + 1)) * ch n t2 q) ≤
        SS n t2 * ((∑ i ∈ Ico (p1 + (q + 1)) (t1 + t2), ch n (t1 + t2) i) -
          (∑ i ∈ Ico p1 t1, ch n t1 i) - (∑ i ∈ Ico (q + 1) t2, ch n t2 i)) := by
      have key : 36 * (SS n t2 * ((∑ i ∈ Ico (p1 + (q + 1)) (t1 + t2), ch n (t1 + t2) i) -
          (∑ i ∈ Ico p1 t1, ch n t1 i) - (∑ i ∈ Ico (q + 1) t2, ch n t2 i)) -
          ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) *
            (∑ i ∈ Ico (q + 1) t2, ch n t2 i - ((t2 : ℤ) - (q + 1)) * ch n t2 q)) =
          (6 * SS n t2) * (6 * ((∑ i ∈ Ico (p1 + (q + 1)) (t1 + t2), ch n (t1 + t2) i) -
            (∑ i ∈ Ico p1 t1, ch n t1 i) - (∑ i ∈ Ico (q + 1) t2, ch n t2 i))) -
          6 * ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) *
            (6 * (∑ i ∈ Ico (q + 1) t2, ch n t2 i - ((t2 : ℤ) - (q + 1)) * ch n t2 q)) := by ring
      rw [eS, eB, eW] at key
      linarith
    calc ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * U (ch n t2) t2 x
        ≤ ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) *
          (∑ i ∈ Ico (q + 1) t2, ch n t2 i - ((t2 : ℤ) - (q + 1)) * ch n t2 q) :=
          mul_le_mul_of_nonneg_left hW hβ0
      _ ≤ _ := hmain
      _ ≤ _ := mul_le_mul_of_nonneg_left hβB hS

lemma beta0_SS (n : ℤ) (t1 t2 : ℕ) :
    SS n (t1 + t2) - SS n t1 - SS n t2 = (t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2) := by
  have h1 := six_SS' n (t1 + t2)
  have h2 := six_SS' n t1
  have h3 := six_SS' n t2
  have : 6 * (SS n (t1 + t2) - SS n t1 - SS n t2) = 6 * ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) := by
    rw [mul_sub, mul_sub, h1, h2, h3]; push_cast; ring
  linarith

/-- The CC case (P): `E(t1), E(t2) > 0`, `2 ≤ t2 ≤ t1` ⇒ `E(t1) + E(t2) ≤ E(t1+t2)`
(only `E(t2) > 0` is used). -/
lemma EE_super (n x y : ℤ) (t1 t2 : ℕ) (h2 : 2 ≤ t2) (h21 : t2 ≤ t1)
    (hn : 2 * (t1 : ℤ) + 2 * t2 + 2 ≤ n) (hx : n ≤ x) (hxy : x ≤ y) (hE2 : 0 < EE n x y t2) :
    EE n x y t1 + EE n x y t2 ≤ EE n x y (t1 + t2) := by
  have hWx := thmW n t1 t2 h2 h21 hn x hx
  have hWy := thmW n t1 t2 h2 h21 hn y (by linarith)
  have ht21 : (t2 : ℤ) ≤ t1 := by exact_mod_cast h21
  have hSp : 0 < SS n t2 := SS_pos n t2 h2 (by linarith)
  have hb := beta0_SS n t1 t2
  have hβ0 : (0 : ℤ) ≤ (t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2) :=
    mul_nonneg (by positivity) (by linarith)
  unfold EE at hE2 ⊢
  have h1 : ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * (U (ch n t2) t2 x + U (ch n t2) t2 y) ≤
      SS n t2 * ((U (ch n (t1 + t2)) (t1 + t2) x - U (ch n t1) t1 x - U (ch n t2) t2 x) +
        (U (ch n (t1 + t2)) (t1 + t2) y - U (ch n t1) t1 y - U (ch n t2) t2 y)) := by
    rw [mul_add, mul_add]; linarith
  have h2 : ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * SS n t2 ≤
      ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) * (U (ch n t2) t2 x + U (ch n t2) t2 y) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ0
  have h3 : SS n t2 * ((t1 : ℤ) * t2 * (n - 2 * (t1 + t2) - 2)) ≤
      SS n t2 * ((U (ch n (t1 + t2)) (t1 + t2) x - U (ch n t1) t1 x - U (ch n t2) t2 x) +
        (U (ch n (t1 + t2)) (t1 + t2) y - U (ch n t1) t1 y - U (ch n t2) t2 y)) := by
    rw [mul_comm (SS n t2)]; linarith
  have h4 := le_of_mul_le_mul_left h3 hSp
  linarith

/-- (F) in the excess form: `E^+` is superadditive (case `a - s > n`). -/
lemma EE_pos_super (n x y : ℤ) (t1 t2 : ℕ) (hn : 2 * (t1 : ℤ) + 2 * t2 + 2 ≤ n) (hx : n < x)
    (hxy : x ≤ y) :
    max (EE n x y t1) 0 + max (EE n x y t2) 0 ≤ max (EE n x y (t1 + t2)) 0 := by
  have hge : ∀ t : ℕ, 0 < EE n x y t → 2 ≤ t := by
    intro t ht
    by_contra h
    push Not at h
    interval_cases t
    · rw [EE_zero] at ht; exact lt_irrefl _ ht
    · rw [EE_one n x y hx (by linarith)] at ht; exact lt_irrefl _ ht
  rcases le_or_gt (EE n x y t1) 0 with h1 | h1 <;> rcases le_or_gt (EE n x y t2) 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2, zero_add]; exact le_max_right _ _
  · rw [max_eq_right h1, max_eq_left h2.le, zero_add]
    have := EE_mono n x y hx hxy t2 h2 t1 (by linarith)
    rw [add_comm t2 t1] at this
    exact le_trans this (le_max_left _ _)
  · rw [max_eq_left h1.le, max_eq_right h2, add_zero]
    exact le_trans (EE_mono n x y hx hxy t1 h1 t2 (by linarith)) (le_max_left _ _)
  · rw [max_eq_left h1.le, max_eq_left h2.le]
    refine le_trans ?_ (le_max_left _ _)
    rcases le_total t2 t1 with h21 | h12
    · exact EE_super n x y t1 t2 (hge t2 h2) h21 hn hx.le hxy h2
    · have := EE_super n x y t2 t1 (hge t1 h1) h12 (by linarith) hx.le hxy h1
      rw [add_comm t2 t1] at this
      linarith

/-- The forest merge (F) for all thresholds `a ≤ b` and offsets `s`. -/
theorem F_merge (a b n : ℤ) (hab : a ≤ b) (t1 t2 : ℕ) (s : ℤ)
    (hn : 2 * (t1 : ℤ) + 2 * t2 + 2 ≤ n) :
    FM a b n t1 s + FM a b n t2 s ≤ FM a b n (t1 + t2) s := by
  by_cases hlow : a - s ≤ n
  · exact F_low a b n t1 t2 s hn hlow
  push Not at hlow
  rw [FM_eq_E a b n s t1 hlow hab, FM_eq_E a b n s t2 hlow hab, FM_eq_E a b n s (t1 + t2) hlow hab]
  have := EE_pos_super n (a - s) (b - s) t1 t2 hn hlow (by linarith)
  push_cast
  linarith

end TTI
