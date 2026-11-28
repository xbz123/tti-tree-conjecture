/-
  The induction over subtrees (PROOF.md §3): (T) + (F) give the bound for every subtree,
  (Z) then gives the Key Lemma branch by branch.
-/
import TTI.RTree
import TTI.Inequalities

open Finset BigOperators

namespace TTI
open RTree

variable (a b n : ℤ)

@[simp] lemma C_zero (s : ℤ) : C a b n 0 s = 0 := by simp [C]

@[simp] lemma FM_zero (s : ℤ) : FM a b n 0 s = 0 := by simp [FM, C]

/-- Chain recursion: `C(m+1, s) = g(s + n - 2(m+1)) + C(m, s + n - 2(m+1))`. -/
lemma C_succ (m : ℕ) (s : ℤ) :
    C a b n (m + 1) s = g a b (s + (n - 2 * ((m + 1 : ℕ) : ℤ))) +
      C a b n m (s + (n - 2 * ((m + 1 : ℕ) : ℤ))) := by
  unfold C
  rw [sum_range_succ', add_comm]
  congr 1
  · congr 1; push_cast; ring
  · apply sum_congr rfl
    intro i _
    congr 1
    push_cast
    ring

/-- Star recursion: `S(m+1, s) = g(s + n - 2(m+1)) + m · g((s + n - 2(m+1)) + n - 2)`. -/
lemma S_succ (m : ℕ) (s : ℤ) :
    S a b n (m + 1) s = g a b (s + (n - 2 * ((m + 1 : ℕ) : ℤ))) +
      (m : ℤ) * g a b ((s + (n - 2 * ((m + 1 : ℕ) : ℤ))) + n - 2) := by
  unfold S
  push_cast
  congr 1
  · congr 1; ring
  · congr 1
    · ring
    · congr 1; ring

/-- Both inputs of the induction for fixed thresholds. -/
structure TF : Prop where
  T : ∀ (c : ℕ) (s : ℤ), 1 ≤ c → 2 * (c : ℤ) + 2 ≤ n → 0 ≤ s → S a b n c s ≤ FM a b n c s
  F : ∀ (t₁ t₂ : ℕ) (s : ℤ), 2 * ((t₁ + t₂ : ℕ) : ℤ) + 2 ≤ n → 0 ≤ s →
        FM a b n t₁ s + FM a b n t₂ s ≤ FM a b n (t₁ + t₂) s

theorem TF_of (ha : 0 ≤ a) (hab : a ≤ b) : TF a b n :=
  ⟨fun c s hc hcn hs => ineq_T a b n ha hab c s hc hcn hs,
   fun t₁ t₂ s hn hs => ineq_F a b n ha hab t₁ t₂ s hn hs⟩

variable {a b n}

/-- Forest merging: if each tree is bounded by `FM`, so is the forest. -/
lemma forest_bound (h : TF a b n) (s : ℤ) (hs : 0 ≤ s) :
    ∀ ds : List RTree, (∀ d ∈ ds, Gt a b n d s ≤ FM a b n d.size s) →
      2 * (sizeL ds : ℤ) + 2 ≤ n → Gf a b n ds s ≤ FM a b n (sizeL ds) s
  | [], _, _ => by simp
  | d :: ds, hd, hn => by
      rw [Gf_cons, sizeL_cons]
      rw [sizeL_cons] at hn
      push_cast at hn
      have ih := forest_bound h s hs ds (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (by have := size_pos d; omega)
      calc Gt a b n d s + Gf a b n ds s
          ≤ FM a b n d.size s + FM a b n (sizeL ds) s :=
            add_le_add (hd d (List.mem_cons_self ..)) ih
        _ ≤ FM a b n (d.size + sizeL ds) s := h.F _ _ s (by push_cast; omega) hs

/-- Tree bound: a rooted tree of size `c` with `2c ≤ n` at offset `s ≥ 0` has
`G ≤ max(C(c,s), S(c,s))`. -/
theorem tree_bound (h : TF a b n) : ∀ m : ℕ, ∀ D : RTree, D.size ≤ m → ∀ s : ℤ, 0 ≤ s →
    2 * (D.size : ℤ) ≤ n → Gt a b n D s ≤ max (C a b n D.size s) (S a b n D.size s) := by
  intro m
  induction m with
  | zero =>
      intro D hD
      have := size_pos D
      omega
  | succ m ih =>
      intro D hD s hs hn
      cases D with
      | node cs =>
        simp only [size_node] at hD hn ⊢
        -- the children are trees of size ≤ m, each bounded by FM
        have hchild : ∀ d ∈ cs, ∀ s' : ℤ, 0 ≤ s' → Gt a b n d s' ≤ FM a b n d.size s' := by
          intro d hd s' hs'
          have hle := size_le_sizeL hd
          have hpos := size_pos d
          calc Gt a b n d s' ≤ max (C a b n d.size s') (S a b n d.size s') :=
                ih d (by omega) s' hs' (by push_cast at hn ⊢; omega)
            _ ≤ FM a b n d.size s' := by
                apply max_le (le_max_left _ _)
                exact h.T _ _ hpos (by push_cast at hn ⊢; omega) hs'
        set r : ℤ := n - 2 * ((1 + sizeL cs : ℕ) : ℤ) with hr
        have hr0 : 0 ≤ r := by rw [hr]; omega
        have hfor := forest_bound h (s + r) (by omega) cs (fun d hd => hchild d hd _ (by omega))
          (by push_cast at hn ⊢; omega)
        rw [Gt_node, ← hr]
        have hsz : 1 + sizeL cs = sizeL cs + 1 := by omega
        rw [hsz, C_succ, S_succ, ← hsz, ← hr]
        rw [max_add_add_left]
        have hFM : FM a b n (sizeL cs) (s + r) =
            max (C a b n (sizeL cs) (s + r)) ((sizeL cs : ℤ) * g a b (s + r + n - 2)) := rfl
        rw [← hFM]
        linarith

/-- Key Lemma in rooted-tree form: if every centroid branch has size `≤ n/2` and (Z) holds,
then `g(0) + ∑_branches G(D, 0) ≤ 0`. -/
theorem key_branches (h : TF a b n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hZ : ∀ z : ℕ, 1 ≤ z → 2 * (z : ℤ) ≤ n → C a b n z 0 ≤ 0 ∧ S a b n z 0 ≤ 0)
    (bs : List RTree) (hbs : ∀ D ∈ bs, 2 * (D.size : ℤ) ≤ n) :
    g a b 0 + (bs.map fun D => ((D.vals n).map (g a b)).sum).sum ≤ 0 := by
  have hg0 : g a b 0 = 0 := by
    simp only [g]; rw [max_eq_right (by linarith), min_eq_left ha]; ring
  rw [hg0, zero_add]
  refine le_trans (List.sum_le_length_nsmul _ 0 ?_) (by simp)
  intro x hx
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
  have h1 := tree_bound h D.size D le_rfl 0 le_rfl (hbs D hD)
  have h2 := hZ D.size (size_pos D) (hbs D hD)
  have : ((D.vals n).map (g a b)).sum = Gt a b n D 0 := by simp [Gt]
  rw [this]
  exact le_trans h1 (max_le h2.1 h2.2)

end TTI
