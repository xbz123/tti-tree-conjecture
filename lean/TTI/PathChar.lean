/-
  Graph facts for the uniqueness step (PROOF.md §7).

  * `iso_path_of_dist`: a connected graph on `Fin n` with two vertices at distance `n - 1`
    is isomorphic to the path graph (a shortest walk between them visits every vertex once).
  * Geodesics from a σ-minimiser `r`: along a shortest walk `r = g₀, g₁, …, g_L = u` the
    side sizes `s_i = |side(g_i, g_{i+1})|` strictly decrease, `2 s₀ ≤ n`, and
    `σ(u) - σ(r) = ∑ (n - 2 s_i)` (`geo_sigma`, `geo_bounds`).
  * If `s₀ = L`, the side of `g₁` is exactly `{g₁, …, g_L}` (`geo_side_eq`), and every vertex
    outside it is at distance `d(r, y) + L` from `u` (`geo_far`).
-/
import TTI.Bridge

open Finset BigOperators SimpleGraph

namespace TTI

variable {n : ℕ} {T : SimpleGraph (Fin n)}

lemma getVert_dist_le (hc : T.Connected) {u v : Fin n} (p : T.Walk u v) {i : ℕ} :
    ∀ j, i ≤ j → j ≤ p.length → T.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  intro j hij hj
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega)
    have hadj := p.adj_getVert_succ (show j < p.length by omega)
    have h2 := hc.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := p.getVert (j + 1))
    rw [dist_eq_one_iff_adj.mpr hadj] at h2
    omega

/-- Along a shortest walk, the distance between two of its vertices is the index difference. -/
lemma geo_dist (hc : T.Connected) {u v : Fin n} (p : T.Walk u v) (hp : p.length = T.dist u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    T.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 := getVert_dist_le hc p (i := 0) i (Nat.zero_le i) (by omega)
  have h2 := getVert_dist_le hc p (i := j) p.length hj le_rfl
  rw [p.getVert_zero] at h1
  rw [p.getVert_length] at h2
  have t1 := hc.dist_triangle (u := u) (v := p.getVert i) (w := v)
  have t2 := hc.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := v)
  have := getVert_dist_le hc p (i := i) j hij hj
  omega

/-- A connected graph on `Fin n` with two vertices at distance `n - 1` is the path. -/
theorem iso_path_of_dist (hc : T.Connected) {u v : Fin n} (hd : T.dist u v + 1 = n) :
    Nonempty (T ≃g pathGraph n) := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  have hL : p.length + 1 = n := by omega
  let e : Fin n → Fin n := fun i => p.getVert i.val
  have hdist : ∀ i j : Fin n, i.val ≤ j.val → T.dist (e i) (e j) = j.val - i.val := by
    intro i j hij
    exact geo_dist hc p hp hij (by omega)
  have hinj : Function.Injective e := by
    intro i j hij
    rcases le_total i.val j.val with h | h
    · have := hdist i j h
      rw [hij, SimpleGraph.dist_self] at this
      ext; omega
    · have := hdist j i h
      rw [hij, SimpleGraph.dist_self] at this
      ext; omega
  have hbij : Function.Bijective e := Finite.injective_iff_bijective.mp hinj
  refine ⟨(⟨Equiv.ofBijective e hbij, ?_⟩ : pathGraph n ≃g T).symm⟩
  intro a b
  simp only [Equiv.ofBijective_apply, pathGraph_adj]
  rw [← dist_eq_one_iff_adj]
  rcases le_total a.val b.val with h | h
  · rw [hdist a b h]; omega
  · rw [dist_comm, hdist b a h]; omega

/-! ### Geodesics from a root -/

lemma geo_child (hT : T.IsTree) {r u : Fin n} (q : T.Walk r u) (hq : q.length = T.dist r u)
    {i : ℕ} (hi : i < q.length) : IsChild T r (q.getVert i) (q.getVert (i + 1)) := by
  refine ⟨q.adj_getVert_succ hi, ?_⟩
  have h1 := geo_dist hT.connected q hq (Nat.zero_le i) hi.le
  have h2 := geo_dist hT.connected q hq (Nat.zero_le (i + 1)) hi
  rw [q.getVert_zero] at h1 h2
  omega

lemma geo_sigma (hT : T.IsTree) {r u : Fin n} (q : T.Walk r u) :
    sigma T u - sigma T r = ∑ i ∈ range q.length,
      ((n : ℤ) - 2 * ((side T (q.getVert i) (q.getVert (i + 1))).card : ℤ)) := by
  have := Finset.sum_range_sub (fun i => sigma T (q.getVert i)) q.length
  simp only [q.getVert_length, q.getVert_zero] at this
  rw [← this]
  refine sum_congr rfl fun i hi => ?_
  have hadj := q.adj_getVert_succ (mem_range.mp hi)
  rw [sigma_edge T hT hadj]
  simp [side]

lemma geo_side_mono (hT : T.IsTree) {r u : Fin n} (q : T.Walk r u) (hq : q.length = T.dist r u)
    {i : ℕ} : ∀ j, i ≤ j → j < q.length →
      (side T (q.getVert j) (q.getVert (j + 1))).card + (j - i) ≤
        (side T (q.getVert i) (q.getVert (i + 1))).card := by
  intro j hij hj
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have := ih (by omega)
    have := side_card_lt hT (geo_child hT q hq (show j < q.length by omega))
      (geo_child hT q hq (show j + 1 < q.length by omega))
    omega

lemma sum_lin (m : ℕ) (A : ℤ) : ∑ i ∈ range m, (A + 2 * (i : ℤ)) = m * A + m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Bounds along a geodesic from a σ-minimiser. -/
lemma geo_bounds (hT : T.IsTree) {r u : Fin n} (hmin : ∀ v, sigma T r ≤ sigma T v)
    (q : T.Walk r u) (hq : q.length = T.dist r u) (hL : 1 ≤ q.length) :
    q.length ≤ (side T r (q.getVert 1)).card ∧ 2 * (side T r (q.getVert 1)).card ≤ n ∧
    sigma T u - sigma T r ≤ ((n : ℤ) - 2 * (side T r (q.getVert 1)).card) +
      ((q.length : ℤ) - 1) * (n - q.length) ∧
    ((n : ℤ) - 2 * (side T r (q.getVert 1)).card) + 2 * ((q.length : ℤ) - 1) ≤
      sigma T u - sigma T r := by
  let s : ℕ → ℕ := fun i => (side T (q.getVert i) (q.getVert (i + 1))).card
  have hs0 : (side T r (q.getVert 1)).card = s 0 := by simp [s, q.getVert_zero]
  rw [hs0]
  obtain ⟨m, hm⟩ : ∃ m, q.length = m + 1 := ⟨q.length - 1, by omega⟩
  have hsum : sigma T u - sigma T r =
      ∑ i ∈ range m, ((n : ℤ) - 2 * (s (i + 1) : ℤ)) + ((n : ℤ) - 2 * (s 0 : ℤ)) := by
    rw [geo_sigma hT q, hm, sum_range_succ']
  have hdec : ∀ i j, i ≤ j → j < q.length → s j + (j - i) ≤ s i :=
    fun i j hij hj => geo_side_mono hT q hq (i := i) j hij hj
  have hlast : 1 ≤ s m := by
    have : q.getVert (m + 1) ∈ side T (q.getVert m) (q.getVert (m + 1)) :=
      self_mem_side (q.adj_getVert_succ (by omega))
    exact card_pos.mpr ⟨_, this⟩
  have hsi : ∀ i, i ≤ m → m + 1 - i ≤ s i := fun i hi => by
    have := hdec i m hi (by omega); omega
  have h2s0 : 2 * s 0 ≤ n := by
    have he := sigma_edge T hT (q.adj_getVert_succ (show 0 < q.length by omega))
    have hm' := hmin (q.getVert (0 + 1))
    have : (univ.filter fun x => T.dist (q.getVert (0 + 1)) x < T.dist (q.getVert 0) x).card =
        s 0 := by simp [s, side]
    rw [this, q.getVert_zero] at he
    have : (2 * s 0 : ℤ) ≤ n := by linarith
    exact_mod_cast this
  refine ⟨by have := hsi 0 (by omega); omega, h2s0, ?_, ?_⟩
  · rw [hsum]
    have hb : ∀ i ∈ range m, (n : ℤ) - 2 * (s (i + 1) : ℤ) ≤ ((n : ℤ) - 2 * m) + 2 * (i : ℤ) := by
      intro i hi
      have hi' := mem_range.mp hi
      have := hsi (i + 1) (by omega)
      have h' : (m : ℤ) - i ≤ (s (i + 1) : ℤ) := by omega
      linarith
    have := sum_le_sum hb
    rw [sum_lin] at this
    have := hsi 0 (by omega)
    have h0 : (m : ℤ) + 1 ≤ s 0 := by omega
    push_cast [hm]
    nlinarith
  · rw [hsum]
    have hb : ∀ i ∈ range m, (2 : ℤ) ≤ (n : ℤ) - 2 * (s (i + 1) : ℤ) := by
      intro i hi
      have hi' := mem_range.mp hi
      have := hdec 0 (i + 1) (by omega) (by omega)
      have : (s (i + 1) : ℤ) + 1 ≤ s 0 := by exact_mod_cast (by omega : s (i + 1) + 1 ≤ s 0)
      have : (2 * s 0 : ℤ) ≤ n := by exact_mod_cast h2s0
      linarith
    have := sum_le_sum hb
    rw [sum_const, card_range, nsmul_eq_mul] at this
    push_cast [hm]
    linarith

/-- If `s₀ = L`, the side of `g₁` is the rest of the geodesic; its only vertex at distance `L`
from the root is `u`. -/
lemma geo_side_eq (hT : T.IsTree) {r u : Fin n} (q : T.Walk r u) (hq : q.length = T.dist r u)
    (hs : (side T r (q.getVert 1)).card = q.length) :
    ∀ y ∈ side T r (q.getVert 1), T.dist r y = q.length → y = u := by
  classical
  have hc := hT.connected
  have hdr : ∀ j, j ≤ q.length → T.dist r (q.getVert j) = j := by
    intro j hj
    have := geo_dist hc q hq (Nat.zero_le j) hj
    rwa [q.getVert_zero] at this
  set S := (Icc 1 q.length).image q.getVert with hS
  have hsub : S ⊆ side T r (q.getVert 1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    rw [mem_Icc] at hj
    rw [mem_side, hdr j hj.2, geo_dist hc q hq hj.1 hj.2]
    omega
  have hcard : S.card = q.length := by
    rw [hS, card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj hij
      rw [coe_Icc, Set.mem_Icc] at hi hj
      have := hdr i hi.2
      rw [hij, hdr j hj.2] at this
      exact this.symm
  have heq : S = side T r (q.getVert 1) :=
    eq_of_subset_of_card_le hsub (by rw [hcard, hs])
  intro y hy hdy
  rw [← heq] at hy
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  rw [mem_Icc] at hj
  rw [hdr j hj.2] at hdy
  rw [hdy, q.getVert_length]

/-- Every vertex outside the side of `g₁` is reached from `u` through the root. -/
lemma geo_far (hT : T.IsTree) {r u : Fin n} (q : T.Walk r u) (hq : q.length = T.dist r u)
    (hL : 1 ≤ q.length) {y : Fin n} (hy : y ∉ side T r (q.getVert 1)) :
    T.dist u y = T.dist r y + q.length := by
  have key : ∀ k, k < q.length →
      side T (q.getVert k) (q.getVert (k + 1)) ⊆ side T r (q.getVert 1) ∧
      T.dist (q.getVert (k + 1)) y = T.dist r y + (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by rw [q.getVert_zero], ?_⟩
      have hadj := q.adj_getVert_succ (show 0 < q.length by omega)
      rw [q.getVert_zero] at hadj
      rcases adj_dist hT hadj y with h | h
      · simpa using h
      · exact absurd (mem_side.mpr (by simp at h ⊢; omega)) hy
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hsub := side_subset hT (geo_child hT q hq (show k < q.length by omega))
        (geo_child hT q hq (show k + 1 < q.length by omega))
      refine ⟨hsub.trans h1, ?_⟩
      have hadj := q.adj_getVert_succ hk
      rcases adj_dist hT hadj y with h | h
      · omega
      · exact absurd (h1 (hsub (mem_side.mpr (by omega)))) hy
  have := (key (q.length - 1) (by omega)).2
  rw [show q.length - 1 + 1 = q.length by omega, q.getVert_length] at this
  rw [this]

end TTI
