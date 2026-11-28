/-
  From a tree on `Fin n` to rooted branches at a centroid (PROOF.md §2–§3).
  Graph-theoretic bookkeeping:
  1. the centroid `c` is a minimiser of `σ`, so every component of `T - c` has `≤ n/2` vertices;
  2. for an edge `uv`, `σ(v) - σ(u) = n - 2 |side of v|` (`sigma_edge`);
  3. hence along the path `c = v₀, v₁, …, v_r = v`, `σ(v) - σ(c) = ∑ (n - 2 |subtree(v_i)|)`;
  4. each component of `T - c`, rooted at the neighbour of `c`, is read as an `RTree`
     (`build`, `centroid_branches`).
-/
import TTI.RTree

open Finset BigOperators

namespace TTI

variable {n : ℕ}

/-- Edge formula: for adjacent `u v`, `σ(v) - σ(u) = n - 2 · #{x : x closer to v than to u}`. -/
theorem sigma_edge (T : SimpleGraph (Fin n)) (hT : T.IsTree) {u v : Fin n} (huv : T.Adj u v) :
    sigma T v - sigma T u =
      (n : ℤ) - 2 * ((univ.filter fun x => T.dist v x < T.dist u x).card : ℤ) := by
  classical
  unfold sigma
  rw [← sum_sub_distrib]
  have key : ∀ x, (T.dist v x : ℤ) - T.dist u x =
      1 - 2 * (if T.dist v x < T.dist u x then (1 : ℤ) else 0) := by
    intro x
    have h1 : T.dist v x = T.dist x v := SimpleGraph.dist_comm
    have h2 : T.dist u x = T.dist x u := SimpleGraph.dist_comm
    rcases hT.dist_eq_dist_add_one_of_adj x huv with h | h <;> split_ifs <;> omega
  rw [sum_congr rfl (fun x _ => key x), sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-! ## Rooting a tree at a vertex `c`

`w` is a child of `p` when `pw` is an edge and `w` is one step farther from `c`.
The side of `w` across the edge `pw` is `{x : d(w,x) < d(p,x)}`; by `sigma_edge` it controls
`σ(w) - σ(p)`. Everything rests on one fact about trees: for `x ≠ w` exactly one neighbour of `w`
is closer to `x`. -/

section Rooted

variable {T : SimpleGraph (Fin n)}

/-- Some neighbour of `w` is closer to `x`. -/
lemma closer_exists (hT : T.IsTree) {w x : Fin n} (hwx : w ≠ x) :
    ∃ y, T.Adj w y ∧ T.dist y x < T.dist w x := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist w x
  cases p with
  | nil => exact absurd rfl hwx
  | cons h q =>
    refine ⟨_, h, ?_⟩
    have := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

/-- At most one neighbour of `w` is closer to `x` (paths in a tree are unique). -/
lemma closer_unique (hT : T.IsTree) {w x y₁ y₂ : Fin n} (h₁ : T.Adj w y₁) (h₂ : T.Adj w y₂)
    (hd₁ : T.dist y₁ x < T.dist w x) (hd₂ : T.dist y₂ x < T.dist w x) : y₁ = y₂ := by
  have hpath : ∀ y, T.Adj w y → T.dist y x < T.dist w x →
      ∃ q : T.Walk w x, q.IsPath ∧ q.snd = y := by
    intro y hy hd
    obtain ⟨q, hq, hql⟩ := hT.connected.exists_path_of_dist y x
    have hw : w ∉ q.support := by
      intro hw
      have h1 := SimpleGraph.dist_le (q.dropUntil w hw)
      have h2 := q.length_dropUntil_le_length hw
      omega
    exact ⟨SimpleGraph.Walk.cons hy q, hq.cons hw, by simp⟩
  obtain ⟨q₁, hq₁, hs₁⟩ := hpath y₁ h₁ hd₁
  obtain ⟨q₂, hq₂, hs₂⟩ := hpath y₂ h₂ hd₂
  have hq : q₁ = q₂ :=
    Subtype.mk.inj ((hT.isAcyclic.subsingleton_path w x).elim ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩)
  rw [← hs₁, ← hs₂, hq]

/-- Neighbours are at distance `±1` from every vertex. -/
lemma adj_dist (hT : T.IsTree) {a b : Fin n} (h : T.Adj a b) (x : Fin n) :
    T.dist b x = T.dist a x + 1 ∨ T.dist a x = T.dist b x + 1 := by
  have h1 : T.dist a x = T.dist x a := SimpleGraph.dist_comm
  have h2 : T.dist b x = T.dist x b := SimpleGraph.dist_comm
  rcases hT.dist_eq_dist_add_one_of_adj x h with hh | hh <;> omega

variable (T) (c : Fin n)

/-- `w` is a child of `p` in the tree rooted at `c`. -/
def IsChild (p w : Fin n) : Prop := T.Adj p w ∧ T.dist c w = T.dist c p + 1

open Classical in
/-- The side of `w` across the edge `pw`. -/
noncomputable def side (p w : Fin n) : Finset (Fin n) := univ.filter fun x => T.dist w x < T.dist p x

open Classical in
/-- The children of `w`. -/
noncomputable def children (w : Fin n) : Finset (Fin n) := univ.filter fun w' => IsChild T c w w'

variable {T c}

lemma mem_side {p w x : Fin n} : x ∈ side T p w ↔ T.dist w x < T.dist p x := by
  simp [side]

lemma mem_children {w w' : Fin n} : w' ∈ children T c w ↔ IsChild T c w w' := by
  simp [children]

lemma self_mem_side {p w : Fin n} (h : T.Adj p w) : w ∈ side T p w := by
  rw [mem_side, SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr h]
  exact Nat.zero_lt_one

lemma self_not_mem_side {w w' : Fin n} (_h : T.Adj w w') : w ∉ side T w w' := by
  rw [mem_side, SimpleGraph.dist_self]
  exact Nat.not_lt_zero _

/-- The sides of different children of `w` are disjoint. -/
lemma side_disjoint (hT : T.IsTree) {w : Fin n} :
    (↑(children T c w) : Set (Fin n)).PairwiseDisjoint (side T w) := by
  intro w₁ h₁ w₂ h₂ hne
  rw [Function.onFun, disjoint_left]
  intro x hx₁ hx₂
  rw [mem_side] at hx₁ hx₂
  rw [mem_coe, mem_children] at h₁ h₂
  exact hne (closer_unique hT h₁.1 h₂.1 hx₁ hx₂)

/-- The side of a grandchild lies inside the side of the child. -/
lemma side_subset (hT : T.IsTree) {p w w' : Fin n} (hpw : IsChild T c p w)
    (hww' : IsChild T c w w') : side T w w' ⊆ side T p w := by
  intro x hx
  rw [mem_side] at hx ⊢
  rcases adj_dist hT hpw.1 x with h | h
  · -- `p` and `w'` would both be neighbours of `w` closer to `x`
    have := closer_unique hT hpw.1.symm hww'.1 (by omega) hx
    subst this
    have := hww'.2
    have := hpw.2
    omega
  · omega

/-- Every vertex of the side of `w` other than `w` lies in the side of a child of `w`. -/
lemma side_cover (hT : T.IsTree) {p w x : Fin n} (hpw : IsChild T c p w)
    (hx : x ∈ side T p w) (hxw : x ≠ w) : ∃ w' ∈ children T c w, x ∈ side T w w' := by
  obtain ⟨y, hy, hyx⟩ := closer_exists hT (Ne.symm hxw)
  refine ⟨y, ?_, mem_side.mpr hyx⟩
  rw [mem_children]
  refine ⟨hy, ?_⟩
  have hc1 : T.dist c p = T.dist p c := SimpleGraph.dist_comm
  have hc2 : T.dist c w = T.dist w c := SimpleGraph.dist_comm
  have hc3 : T.dist c y = T.dist y c := SimpleGraph.dist_comm
  rcases adj_dist hT hy c with h | h
  · omega
  · -- `y` and `p` would both be neighbours of `w` closer to `c`
    have := closer_unique (x := c) hT hy hpw.1.symm (by omega) (by have := hpw.2; omega)
    subst this
    rw [mem_side] at hx
    omega

/-- The root case: every vertex other than `c` lies in the side of a neighbour of `c`. -/
lemma side_cover_root (hT : T.IsTree) {x : Fin n} (hxc : x ≠ c) :
    ∃ w' ∈ children T c c, x ∈ side T c w' := by
  obtain ⟨y, hy, hyx⟩ := closer_exists hT (Ne.symm hxc)
  refine ⟨y, ?_, mem_side.mpr hyx⟩
  rw [mem_children]
  exact ⟨hy, by rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hy]⟩

/-- Splitting a sum over `S ∋ w` into `w` and the sides of the children of `w`. -/
lemma sum_split (hT : T.IsTree) (S : Finset (Fin n)) {w : Fin n} (hwS : w ∈ S)
    (hsub : ∀ w' ∈ children T c w, side T w w' ⊆ S)
    (hcov : ∀ x ∈ S, x ≠ w → ∃ w' ∈ children T c w, x ∈ side T w w') (G : Fin n → ℤ) :
    ∑ x ∈ S, G x = G w + ∑ w' ∈ children T c w, ∑ x ∈ side T w w', G x := by
  classical
  have hS : S = insert w ((children T c w).biUnion (side T w)) := by
    ext x
    rw [mem_insert, mem_biUnion]
    constructor
    · intro hx
      by_cases hxw : x = w
      · exact Or.inl hxw
      · exact Or.inr (hcov x hx hxw)
    · rintro (rfl | ⟨w', hw', hx⟩)
      · exact hwS
      · exact hsub w' hw' hx
  have hnot : w ∉ (children T c w).biUnion (side T w) := by
    rw [mem_biUnion]
    rintro ⟨w', hw', hx⟩
    exact self_not_mem_side (mem_children.mp hw').1 hx
  rw [hS, sum_insert hnot, sum_biUnion (side_disjoint hT)]

/-- Sides of children are strictly smaller: the measure for the recursion. -/
lemma side_card_lt (hT : T.IsTree) {p w w' : Fin n} (hpw : IsChild T c p w)
    (hww' : IsChild T c w w') : (side T w w').card < (side T p w).card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset (side_subset hT hpw hww')]
  exact ⟨w, self_mem_side hpw.1, self_not_mem_side hww'.1⟩

variable (T c)

open Classical in
/-- The rooted subtree hanging below the edge `pw`, read as an `RTree`. -/
noncomputable def build (hT : T.IsTree) (p w : Fin n) : RTree :=
  if _h : IsChild T c p w then
    RTree.node ((children T c w).toList.attach.map fun w' => build hT w w'.1)
  else RTree.node []
termination_by (side T p w).card
decreasing_by
  exact side_card_lt hT _h (mem_children.mp (Finset.mem_toList.mp w'.2))

variable {T c}

lemma build_of_child (hT : T.IsTree) {p w : Fin n} (h : IsChild T c p w) :
    build T c hT p w = RTree.node ((children T c w).toList.map fun w' => build T c hT w w') := by
  rw [build, dite_eq_left h, List.attach_map_val]

lemma sizeL_map {α : Type*} (g : α → RTree) :
    ∀ l : List α, RTree.sizeL (l.map g) = (l.map fun a => (g a).size).sum
  | [] => by simp
  | a :: l => by simp [sizeL_map g l]

lemma valsL_map_sum {α : Type*} (n' : ℤ) (g : α → RTree) (F : ℤ → ℤ) :
    ∀ l : List α, ((RTree.valsL n' (l.map g)).map F).sum =
      (l.map fun a => ((RTree.vals n' (g a)).map F).sum).sum
  | [] => by simp [RTree.valsL]
  | a :: l => by simp [RTree.valsL, valsL_map_sum n' g F l]

/-- The size of the built tree is the size of the side. -/
lemma build_size (hT : T.IsTree) :
    ∀ m, ∀ p w : Fin n, (side T p w).card = m → IsChild T c p w →
      (build T c hT p w).size = (side T p w).card := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih
  · intro p w hm h
    rw [build_of_child hT h, RTree.size_node, sizeL_map, sum_map_toList]
    have hsum := sum_split (c := c) hT (side T p w) (self_mem_side h.1)
      (fun w' hw' => side_subset hT h (mem_children.mp hw'))
      (fun x hx hxw => side_cover hT h hx hxw) (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
    have hrec : ∀ w' ∈ children T c w, (build T c hT w w').size = (side T w w').card :=
      fun w' hw' => ih _ (hm ▸ side_card_lt hT h (mem_children.mp hw')) w w' rfl
        (mem_children.mp hw')
    rw [sum_congr rfl hrec]
    exact_mod_cast hsum.symm

/-- The values of the built tree are `σ(x) - σ(p)` for `x` in the side of `w`. -/
lemma build_vals (hT : T.IsTree) :
    ∀ m, ∀ p w : Fin n, (side T p w).card = m → IsChild T c p w → ∀ F : ℤ → ℤ,
      (((build T c hT p w).vals n).map F).sum = ∑ x ∈ side T p w, F (sigma T x - sigma T p) := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih
  · intro p w hm h F
    have hsz := build_size hT _ p w rfl h
    rw [build_of_child hT h] at hsz ⊢
    rw [RTree.size_node] at hsz
    -- the increment along the edge `pw`
    have hr : (n : ℤ) - 2 * ((1 + RTree.sizeL ((children T c w).toList.map
        fun w' => build T c hT w w') : ℕ) : ℤ) = sigma T w - sigma T p := by
      rw [hsz, sigma_edge T hT h.1]
      simp [side]
    simp only [RTree.vals, List.map_cons, List.sum_cons, List.map_map]
    rw [hr]
    have hcomp : (F ∘ fun x => x + (sigma T w - sigma T p)) =
        fun x => F (x + (sigma T w - sigma T p)) := rfl
    rw [hcomp, valsL_map_sum, sum_map_toList]
    have hrec : ∀ w' ∈ children T c w,
        ((RTree.vals (n : ℤ) (build T c hT w w')).map
          fun x => F (x + (sigma T w - sigma T p))).sum =
        ∑ x ∈ side T w w', F (sigma T x - sigma T p) := by
      intro w' hw'
      rw [ih _ (hm ▸ side_card_lt hT h (mem_children.mp hw')) w w' rfl (mem_children.mp hw')]
      apply sum_congr rfl
      intro x _
      congr 1
      ring
    rw [sum_congr rfl hrec]
    rw [sum_split (c := c) hT (side T p w) (self_mem_side h.1)
      (fun w' hw' => side_subset hT h (mem_children.mp hw'))
      (fun x hx hxw => side_cover hT h hx hxw) (fun x => F (sigma T x - sigma T p))]

end Rooted

/-- Centroid decomposition: there is a vertex `c` and rooted trees (the components of `T - c`,
rooted at the neighbours of `c`), each of size at most `n/2`, such that the multiset
`{σ(v) - σ(c) : v}` is `{0} ∪ ⋃_D vals_n(D)`. Stated through an arbitrary test function `F`. -/
theorem centroid_branches (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    ∃ c : Fin n, ∃ bs : List RTree,
      (∀ D ∈ bs, 2 * (D.size : ℤ) ≤ n) ∧
      ∀ F : ℤ → ℤ, ∑ v, F (sigma T v - sigma T c) =
        F 0 + (bs.map fun D => ((D.vals n).map F).sum).sum := by
  classical
  obtain ⟨x0⟩ := hT.connected.nonempty
  obtain ⟨c, -, hc⟩ := exists_min_image univ (sigma T) ⟨x0, mem_univ _⟩
  refine ⟨c, (children T c c).toList.map (build T c hT c), ?_, ?_⟩
  · intro D hD
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hD
    have hw' := mem_children.mp (Finset.mem_toList.mp hw)
    rw [build_size hT _ c w rfl hw']
    have he := sigma_edge T hT hw'.1
    have hmin := hc w (mem_univ _)
    have hside : (univ.filter fun x => T.dist w x < T.dist c x).card = (side T c w).card := by
      simp [side]
    rw [hside] at he
    linarith
  · intro F
    rw [sum_split (c := c) hT univ (mem_univ c) (fun _ _ => subset_univ _)
      (fun x _ hxc => side_cover_root hT hxc) (fun x => F (sigma T x - sigma T c))]
    rw [sub_self, List.map_map, sum_map_toList]
    congr 1
    apply sum_congr rfl
    intro w hw
    simp only [Function.comp]
    exact (build_vals hT _ c w rfl (mem_children.mp hw) F).symm

end TTI
