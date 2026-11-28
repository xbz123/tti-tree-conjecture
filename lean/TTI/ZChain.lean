/-
  (Z), chain part: `C(z, 0) ≤ 0` for the actual multipliers.

  Proof (local, simpler than README Round 9).  Write `z = h - δ` and `f(u) = u²` (odd `n`)
  or `u(u-1)` (even `n`).  The chain values are `f(m) - f(δ)` for `δ < m ≤ h`, so
  `-C(z,0) = ZP f h a b (f δ)` with
    `ZP f h a b w = ∑_{m ≤ h} (min(a, (f m - w)⁺) - (f m - w - b)⁺)`.
  We show `ZP ≥ 0` for every integer `w ≥ 0`, by induction on `j` with `H = h - j` fixed
  (`a = A j` depends on `j`, `b` only on `H`):
  * `j = 0`: `a = 0` and `f m ≤ b` for `m ≤ H`, so every term is `0`.
  * step (`ZP_step`): the new minus the old slack is
      `∑_{m ≤ h} clamp(f m - w - a', 0, d) + min(a, (f(h+1) - w)⁺) - (f(h+1) - w - b)⁺`
    (`d = a - a'`).  Because the values `f m > a'` are at least `d` apart, the clamps lose at
    most `w` in total when the threshold moves from `0` to `w` (a telescoping sum,
    `clamp_tele`), and at `w = 0` they sum to at least `f(h+1) - b - a` (`sum_clamp_ge`).
-/
import TTI.Defs

open Finset BigOperators

namespace TTI

/-- Slack of the chain inequality at threshold `w`. -/
def ZP (f : ℕ → ℤ) (h : ℕ) (a b w : ℤ) : ℤ :=
  ∑ m ∈ range (h + 1), (min a (max (f m - w) 0) - max (f m - w - b) 0)

lemma min_sub_min (F w a' a : ℤ) (ha' : 0 ≤ a') (haa : a' ≤ a) :
    min a (max (F - w) 0) - min a' (max (F - w) 0) = min (max (F - w - a') 0) (a - a') := by
  simp only [min_def, max_def]
  split_ifs <;> omega

lemma clamp_tele (F0 F1 a' d w : ℤ) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hgap : a' < F0 → F0 + d ≤ F1) (hF : F0 ≤ F1) :
    min (max (F0 - a') 0) d - min (max (F0 - w - a') 0) d ≤
      min w (max (F1 - a' - d) 0) - min w (max (F0 - a' - d) 0) := by
  by_cases h0 : a' < F0
  · have := hgap h0
    simp only [min_def, max_def]
    split_ifs <;> omega
  · simp only [min_def, max_def]
    split_ifs <;> omega

lemma ZP_step (f : ℕ → ℤ) (h : ℕ) (a' a b w : ℤ) (hw : 0 ≤ w) (ha' : 0 ≤ a') (haa : a' ≤ a)
    (hab : a ≤ b) (hmono : ∀ m, f m ≤ f (m + 1))
    (hgap : ∀ m, a' < f m → f m + (a - a') ≤ f (m + 1))
    (hbase : f (h + 1) - b - a ≤ ∑ m ∈ range (h + 1), min (max (f m - a') 0) (a - a')) :
    ZP f h a' b w ≤ ZP f (h + 1) a b w := by
  unfold ZP
  rw [sum_range_succ _ (h + 1)]
  have hdiff : ∑ m ∈ range (h + 1), (min a (max (f m - w) 0) - max (f m - w - b) 0) -
      ∑ m ∈ range (h + 1), (min a' (max (f m - w) 0) - max (f m - w - b) 0) =
      ∑ m ∈ range (h + 1), min (max (f m - w - a') 0) (a - a') := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    have := min_sub_min (f m) w a' a ha' haa
    linarith
  have htel : ∑ m ∈ range (h + 1),
      (min (max (f m - a') 0) (a - a') - min (max (f m - w - a') 0) (a - a')) ≤ w := by
    calc _ ≤ ∑ m ∈ range (h + 1), (min w (max (f (m + 1) - a' - (a - a')) 0) -
            min w (max (f m - a' - (a - a')) 0)) :=
          sum_le_sum fun m _ => clamp_tele _ _ _ _ _ (by linarith) hw (hgap m) (hmono m)
      _ = min w (max (f (h + 1) - a' - (a - a')) 0) - min w (max (f 0 - a' - (a - a')) 0) :=
          sum_range_sub (fun m => min w (max (f m - a' - (a - a')) 0)) (h + 1)
      _ ≤ w := by
          have h1 := min_le_left w (max (f (h + 1) - a' - (a - a')) 0)
          have h2 : 0 ≤ min w (max (f 0 - a' - (a - a')) 0) := le_min hw (le_max_right _ _)
          linarith
  rw [sum_sub_distrib] at htel
  by_cases hc : 0 ≤ f (h + 1) - w - b
  · rw [max_eq_left hc, max_eq_left (by linarith : (0 : ℤ) ≤ f (h + 1) - w),
      min_eq_left (by linarith : a ≤ f (h + 1) - w)]
    linarith
  · push Not at hc
    rw [max_eq_right hc.le]
    have hnn : 0 ≤ ∑ m ∈ range (h + 1), min (max (f m - w - a') 0) (a - a') :=
      sum_nonneg fun m _ => le_min (le_max_right _ _) (by linarith)
    have : 0 ≤ min a (max (f (h + 1) - w) 0) := le_min (by linarith) (le_max_right _ _)
    linarith

lemma ZP_base (f : ℕ → ℤ) (H : ℕ) (b w : ℤ) (hw : 0 ≤ w) (hf : ∀ m ≤ H, f m ≤ b) :
    0 ≤ ZP f H 0 b w := by
  unfold ZP
  apply sum_nonneg
  intro m hm
  have := hf m (by have := mem_range.mp hm; omega)
  rw [max_eq_right (by linarith : f m - w - b ≤ 0), min_eq_left (le_max_right _ _)]
  simp

lemma ZP_nonneg (f A : ℕ → ℤ) (H J : ℕ) (b w : ℤ) (hw : 0 ≤ w)
    (hA0 : A 0 = 0) (hfb : ∀ m ≤ H, f m ≤ b) (hmono : ∀ m, f m ≤ f (m + 1))
    (hstep : ∀ j < J, 0 ≤ A j ∧ A j ≤ A (j + 1) ∧ A (j + 1) ≤ b ∧
      (∀ m, A j < f m → f m + (A (j + 1) - A j) ≤ f (m + 1)) ∧
      f (H + j + 1) - b - A (j + 1) ≤
        ∑ m ∈ range (H + j + 1), min (max (f m - A j) 0) (A (j + 1) - A j)) :
    0 ≤ ZP f (H + J) (A J) b w := by
  induction J with
  | zero => simpa [hA0] using ZP_base f H b w hw hfb
  | succ J ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hstep J (Nat.lt_succ_self J)
    have := ZP_step f (H + J) (A J) (A (J + 1)) b w hw h1 h2 h3 hmono h4 h5
    have := ih (fun j hj => hstep j (by omega))
    rw [show H + (J + 1) = H + J + 1 by ring]
    linarith

/-- Lower bound for a sum of clamps that saturate after `m0`. -/
lemma sum_clamp_ge (g : ℕ → ℤ) (d : ℤ) (hd : 0 ≤ d) (m0 r : ℕ)
    (hg : ∀ m, m0 < m → d ≤ g m) :
    min (max (g m0) 0) d + (r : ℤ) * d ≤ ∑ m ∈ range (m0 + 1 + r), min (max (g m) 0) d := by
  rw [sum_range_add, sum_range_succ]
  have h1 : 0 ≤ ∑ m ∈ range m0, min (max (g m) 0) d :=
    sum_nonneg fun m _ => le_min (le_max_right _ _) hd
  have h2 : ∑ x ∈ range r, min (max (g (m0 + 1 + x)) 0) d = ∑ x ∈ range r, d := by
    refine sum_congr rfl fun x _ => ?_
    have := hg (m0 + 1 + x) (by omega)
    rw [max_eq_left (by linarith), min_eq_right this]
  rw [h2, sum_const, card_range, nsmul_eq_mul]
  linarith

/-! ### The three multiplier cases -/

/-- odd `n`, odd `k`: `f = u²`, `a = j(j+1)`, `b = H²`, `j + 1 ≤ H`. -/
lemma ZP_oo (H J : ℕ) (hJ : J + 1 ≤ H) (w : ℤ) (hw : 0 ≤ w) :
    0 ≤ ZP (fun m => (m : ℤ) ^ 2) (H + J) ((J : ℤ) * (J + 1)) ((H : ℤ) ^ 2) w := by
  refine ZP_nonneg (fun m => (m : ℤ) ^ 2) (fun j => (j : ℤ) * (j + 1)) H J _ w hw
    (by simp) (fun m hm => ?_) (fun m => ?_) (fun j hj => ?_)
  · have : (m : ℤ) ≤ H := by exact_mod_cast hm
    have : (0 : ℤ) ≤ m := by positivity
    nlinarith
  · push_cast; nlinarith [(by positivity : (0 : ℤ) ≤ m)]
  · have hjH : (j : ℤ) + 2 ≤ H := by exact_mod_cast (by omega : j + 2 ≤ H)
    have hj0 : (0 : ℤ) ≤ j := by positivity
    refine ⟨by positivity, by push_cast; nlinarith, by push_cast; nlinarith, ?_, ?_⟩
    · intro m hm
      push_cast at hm ⊢
      have h0 : (0 : ℤ) ≤ m := by positivity
      have : (j : ℤ) + 1 ≤ m := by
        by_contra hc
        push Not at hc
        have h1 : (m : ℤ) ≤ j := by omega
        nlinarith
      nlinarith
    · have key := sum_clamp_ge (fun m => (m : ℤ) ^ 2 - (j : ℤ) * (j + 1))
        (((j + 1 : ℕ) : ℤ) * (((j + 1 : ℕ) : ℤ) + 1) - (j : ℤ) * (j + 1))
        (by push_cast; nlinarith) (j + 1) (H - 1) (fun m hm => by
          have : (j : ℤ) + 2 ≤ m := by exact_mod_cast (by omega : j + 2 ≤ m)
          push_cast; nlinarith)
      have hr : range (H + j + 1) = range (j + 1 + 1 + (H - 1)) := by congr 1; omega
      rw [hr]
      refine le_trans ?_ key
      have hH1 : ((H - 1 : ℕ) : ℤ) = H - 1 := by omega
      push_cast
      rw [hH1, show ((j : ℤ) + 1) ^ 2 - j * (j + 1) = j + 1 by ring,
        max_eq_left (by linarith), min_eq_left (by linarith)]
      nlinarith

/-- odd `n`, even `k`: `f = u²`, `a = j²`, `b = (H+1)H`, `j ≤ H`. -/
lemma ZP_oe (H J : ℕ) (hJ : J ≤ H) (w : ℤ) (hw : 0 ≤ w) :
    0 ≤ ZP (fun m => (m : ℤ) ^ 2) (H + J) ((J : ℤ) * J) (((H : ℤ) + 1) * H) w := by
  refine ZP_nonneg (fun m => (m : ℤ) ^ 2) (fun j => (j : ℤ) * j) H J _ w hw
    (by simp) (fun m hm => ?_) (fun m => ?_) (fun j hj => ?_)
  · have : (m : ℤ) ≤ H := by exact_mod_cast hm
    have : (0 : ℤ) ≤ m := by positivity
    nlinarith
  · push_cast; nlinarith [(by positivity : (0 : ℤ) ≤ m)]
  · have hjH : (j : ℤ) + 1 ≤ H := by exact_mod_cast (by omega : j + 1 ≤ H)
    have hj0 : (0 : ℤ) ≤ j := by positivity
    refine ⟨by positivity, by push_cast; nlinarith, by push_cast; nlinarith, ?_, ?_⟩
    · intro m hm
      push_cast at hm ⊢
      have h0 : (0 : ℤ) ≤ m := by positivity
      have : (j : ℤ) + 1 ≤ m := by
        by_contra hc
        push Not at hc
        have h1 : (m : ℤ) ≤ j := by omega
        nlinarith
      nlinarith
    · have key := sum_clamp_ge (fun m => (m : ℤ) ^ 2 - (j : ℤ) * j)
        (((j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ) - (j : ℤ) * j)
        (by push_cast; nlinarith) (j + 1) (H - 1) (fun m hm => by
          have : (j : ℤ) + 2 ≤ m := by exact_mod_cast (by omega : j + 2 ≤ m)
          push_cast; nlinarith)
      have hr : range (H + j + 1) = range (j + 1 + 1 + (H - 1)) := by congr 1; omega
      rw [hr]
      refine le_trans ?_ key
      have hH1 : ((H - 1 : ℕ) : ℤ) = H - 1 := by omega
      push_cast
      rw [hH1, show ((j : ℤ) + 1) ^ 2 - j * j = 2 * j + 1 by ring,
        max_eq_left (by linarith), min_eq_left (by linarith)]
      nlinarith

/-- even `n`: `f = u(u-1)`, `a = j(j+1)`, `b = H(H-1)`, `j + 1 ≤ H`. -/
lemma ZP_ev (H J : ℕ) (hJ : J + 1 ≤ H) (w : ℤ) (hw : 0 ≤ w) :
    0 ≤ ZP (fun m => (m : ℤ) * (m - 1)) (H + J) ((J : ℤ) * (J + 1)) ((H : ℤ) * (H - 1)) w := by
  refine ZP_nonneg (fun m => (m : ℤ) * (m - 1)) (fun j => (j : ℤ) * (j + 1)) H J _ w hw
    (by simp) (fun m hm => ?_) (fun m => ?_) (fun j hj => ?_)
  · have : (m : ℤ) ≤ H := by exact_mod_cast hm
    have : (0 : ℤ) ≤ m := by positivity
    nlinarith
  · push_cast; nlinarith [(by positivity : (0 : ℤ) ≤ m)]
  · have hjH : (j : ℤ) + 2 ≤ H := by exact_mod_cast (by omega : j + 2 ≤ H)
    have hj0 : (0 : ℤ) ≤ j := by positivity
    refine ⟨by positivity, by push_cast; nlinarith, by push_cast; nlinarith, ?_, ?_⟩
    · intro m hm
      push_cast at hm ⊢
      have h0 : (0 : ℤ) ≤ m := by positivity
      have : (j : ℤ) + 2 ≤ m := by
        by_contra hc
        push Not at hc
        have h1 : (m : ℤ) ≤ j + 1 := by omega
        nlinarith
      nlinarith
    · have key := sum_clamp_ge (fun m => (m : ℤ) * (m - 1) - (j : ℤ) * (j + 1))
        (((j + 1 : ℕ) : ℤ) * (((j + 1 : ℕ) : ℤ) + 1) - (j : ℤ) * (j + 1))
        (by push_cast; nlinarith) (j + 2) (H - 2) (fun m hm => by
          have : (j : ℤ) + 3 ≤ m := by exact_mod_cast (by omega : j + 3 ≤ m)
          push_cast; nlinarith)
      have hr : range (H + j + 1) = range (j + 2 + 1 + (H - 2)) := by congr 1; omega
      rw [hr]
      refine le_trans ?_ key
      have hH2 : ((H - 2 : ℕ) : ℤ) = H - 2 := by omega
      push_cast
      rw [hH2, show ((j : ℤ) + 2) * (j + 2 - 1) - j * (j + 1) = 2 * j + 2 by ring,
        max_eq_left (by linarith), min_eq_left (by linarith)]
      nlinarith

/-! ### From the chain to `ZP` -/

lemma C_eq_ZP (a b n : ℤ) (f : ℕ → ℤ) (δ z : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmono : ∀ m, f m ≤ f (m + 1))
    (hval : ∀ i : ℕ, ((i : ℤ) + 1) * (n - 2 * z + i) = f (δ + 1 + i) - f δ)
    (hpos : ∀ i : ℕ, 0 ≤ ((i : ℤ) + 1) * (n - 2 * z + i)) :
    C a b n z 0 = - ZP f (δ + z) a b (f δ) := by
  have hM : Monotone f := monotone_nat_of_le_succ hmono
  unfold C ZP
  rw [show δ + z + 1 = (δ + 1) + z by ring, sum_range_add]
  have h0 : ∑ m ∈ range (δ + 1), (min a (max (f m - f δ) 0) - max (f m - f δ - b) 0) = 0 := by
    apply sum_eq_zero
    intro m hm
    have := hM (show m ≤ δ by have := mem_range.mp hm; omega)
    rw [max_eq_right (by linarith : f m - f δ ≤ 0), max_eq_right (by linarith : f m - f δ - b ≤ 0),
      min_eq_right ha]
    simp
  rw [h0, zero_add, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hv := hval i
  have hx : 0 ≤ f (δ + 1 + i) - f δ := hv ▸ hpos i
  unfold g
  rw [zero_add, hv, max_eq_left hx, min_comm]
  ring

/-- (Z), chain part. -/
theorem Z_chain (n k : ℕ) (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) (z : ℕ) (_hz1 : 1 ≤ z)
    (hz : 2 * z ≤ n) : C (multA n k) (multB n k) n z 0 ≤ 0 := by
  unfold multA multB
  obtain ⟨h, hh⟩ : ∃ h : ℕ, n / 2 = h := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, h = δ + z := ⟨h - z, by omega⟩
  split_ifs with h1 h2
  · -- n even
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (k + 1) / 2 = j + 1 := ⟨(k + 1) / 2 - 1, by omega⟩
    obtain ⟨H, hH⟩ : ∃ H : ℕ, h = H + j := ⟨h - j, by omega⟩
    have hjH : j + 1 ≤ H := by omega
    simp only [hj, hh, hH]
    have hn : (n : ℤ) - 2 * z = 2 * δ := by omega
    rw [C_eq_ZP _ _ _ (fun m => (m : ℤ) * (m - 1)) δ z (by push_cast; nlinarith [(by positivity : (0 : ℤ) ≤ j)])
      (by push_cast; nlinarith) (fun m => by push_cast; nlinarith [(by positivity : (0 : ℤ) ≤ m)])
      (fun i => by
        rw [show (n : ℤ) - 2 * z + i = 2 * δ + i by linarith]
        push_cast; ring)
      (fun i => by
        rw [show (n : ℤ) - 2 * z + i = 2 * δ + i by linarith]
        positivity)]
    rw [show δ + z = H + j by omega]
    have := ZP_ev H j hjH ((δ : ℤ) * (δ - 1)) (by
      show (0 : ℤ) ≤ (δ : ℤ) * (δ - 1)
      rcases Nat.eq_zero_or_pos δ with h0 | h0
      · simp [h0]
      · have : (1 : ℤ) ≤ δ := by exact_mod_cast h0
        nlinarith)
    have e1 : ((j + 1 : ℕ) : ℤ) - 1 = j := by push_cast; ring
    rw [e1]
    push_cast at this ⊢
    rw [show ((H : ℤ) + j - j) * ((H : ℤ) + j - j - 1) = (H : ℤ) * (H - 1) by ring]
    linarith
  · -- n odd, k odd
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (k - 1) / 2 = j := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H : ℕ, h = H + j := ⟨h - j, by omega⟩
    have hjH : j + 1 ≤ H := by omega
    simp only [hj, hh, hH]
    have hn : (n : ℤ) - 2 * z = 2 * δ + 1 := by omega
    rw [C_eq_ZP _ _ _ (fun m => (m : ℤ) ^ 2) δ z (by positivity) (by positivity)
      (fun m => by push_cast; nlinarith [(by positivity : (0 : ℤ) ≤ m)])
      (fun i => by
        rw [show (n : ℤ) - 2 * z + i = 2 * δ + 1 + i by linarith]
        push_cast; ring)
      (fun i => by
        rw [show (n : ℤ) - 2 * z + i = 2 * δ + 1 + i by linarith]
        positivity)]
    rw [show δ + z = H + j by omega]
    have := ZP_oo H j hjH ((δ : ℤ) ^ 2) (by positivity)
    push_cast at this ⊢
    rw [show ((H : ℤ) + j - j) ^ 2 = (H : ℤ) ^ 2 by ring]
    linarith
  · -- n odd, k even
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k / 2 = j := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H : ℕ, h = H + j := ⟨h - j, by omega⟩
    have hjH : j ≤ H := by omega
    simp only [hj, hh, hH]
    have hn : (n : ℤ) - 2 * z = 2 * δ + 1 := by omega
    rw [C_eq_ZP _ _ _ (fun m => (m : ℤ) ^ 2) δ z (by positivity)
      (by push_cast; nlinarith) (fun m => by push_cast; nlinarith [(by positivity : (0 : ℤ) ≤ m)])
      (fun i => by
        rw [show (n : ℤ) - 2 * z + i = 2 * δ + 1 + i by linarith]
        push_cast; ring)
      (fun i => by
        rw [show (n : ℤ) - 2 * z + i = 2 * δ + 1 + i by linarith]
        positivity)]
    rw [show δ + z = H + j by omega]
    have := ZP_oe H j hjH ((δ : ℤ) ^ 2) (by positivity)
    push_cast at this ⊢
    rw [show ((H : ℤ) + j + 1 - j) * ((H : ℤ) + j - j) = ((H : ℤ) + 1) * H by ring]
    linarith

end TTI
