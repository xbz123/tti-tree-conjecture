/-
  Rooted trees as rose trees, the values φ_D and the sums G(D, s) (PROOF.md §3).
  Mutual structural recursion over the nested inductive.
-/
import TTI.Defs

namespace TTI

/-- A rooted tree: a root with a list of child subtrees. -/
inductive RTree where
  | node : List RTree → RTree

namespace RTree

mutual
/-- Number of vertices. -/
def size : RTree → ℕ
  | node cs => 1 + sizeL cs
/-- Total number of vertices of a forest. -/
def sizeL : List RTree → ℕ
  | [] => 0
  | d :: ds => size d + sizeL ds
end

mutual
/-- `φ_D(v) = ∑_{u on root..v} (n - 2|subtree(u)|)` for every vertex `v` of `D`. -/
def vals (n : ℤ) : RTree → List ℤ
  | node cs =>
      (n - 2 * ((1 + sizeL cs : ℕ) : ℤ)) ::
        (valsL n cs).map (· + (n - 2 * ((1 + sizeL cs : ℕ) : ℤ)))
/-- Values of a forest, each tree measured from its own root. -/
def valsL (n : ℤ) : List RTree → List ℤ
  | [] => []
  | d :: ds => vals n d ++ valsL n ds
end

@[simp] lemma size_node (cs : List RTree) : (node cs).size = 1 + sizeL cs := by
  simp [size]

@[simp] lemma sizeL_nil : sizeL [] = 0 := by simp [sizeL]

@[simp] lemma sizeL_cons (d : RTree) (ds : List RTree) : sizeL (d :: ds) = d.size + sizeL ds := by
  simp [sizeL]

lemma size_pos (D : RTree) : 1 ≤ D.size := by
  cases D with
  | node cs => simp

lemma size_le_sizeL {d : RTree} : ∀ {cs : List RTree}, d ∈ cs → d.size ≤ sizeL cs
  | [], h => by simp at h
  | e :: es, h => by
      rw [sizeL_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := size_le_sizeL h'; omega

/-- `G(D, s) = ∑_{v ∈ D} g(s + φ_D(v))`. -/
def Gt (a b n : ℤ) (D : RTree) (s : ℤ) : ℤ :=
  ((D.vals n).map (fun x => g a b (s + x))).sum

/-- Forest version. -/
def Gf (a b n : ℤ) (ds : List RTree) (s : ℤ) : ℤ :=
  ((valsL n ds).map (fun x => g a b (s + x))).sum

@[simp] lemma Gf_nil (a b n s : ℤ) : Gf a b n [] s = 0 := by simp [Gf, valsL]

lemma Gf_cons (a b n s : ℤ) (d : RTree) (ds : List RTree) :
    Gf a b n (d :: ds) s = Gt a b n d s + Gf a b n ds s := by
  simp [Gf, Gt, valsL, List.map_append, List.sum_append]

/-- The recursion `G(node cs, s) = g(s + r) + G(cs, s + r)` with `r = n - 2 · size`. -/
lemma Gt_node (a b n s : ℤ) (cs : List RTree) :
    Gt a b n (node cs) s =
      g a b (s + (n - 2 * ((1 + sizeL cs : ℕ) : ℤ))) +
        Gf a b n cs (s + (n - 2 * ((1 + sizeL cs : ℕ) : ℤ))) := by
  simp only [Gt, Gf, vals, List.map_cons, List.sum_cons, List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  ring_nf

end RTree
end TTI
