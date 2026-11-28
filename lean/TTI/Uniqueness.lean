/-
  Uniqueness of the maximiser (PROOF.md §7).
-/
import TTI.Bridge
import TTI.Path
import TTI.PathChar

open Finset BigOperators

namespace TTI

variable {n : ℕ}

/-- The largest possible value of `φ = σ - σ(centroid)`: `h²` (n odd) or `h(h-1)` (n even). -/
def phiMax (n : ℕ) : ℤ :=
  let h : ℤ := (n / 2 : ℕ)
  if n % 2 = 1 then h ^ 2 else h * (h - 1)

/-- A rooted path whose root is one of its ends. -/
def RTree.IsChain : RTree → Prop
  | .node [] => True
  | .node [d] => d.IsChain
  | .node _ => False

/-! ### Values of a branch (RTree form)

A branch of size `s` has all values `≤ B(s) = s(n - s - 1) = ∑_{t ≤ s} (n - 2t)`, and a value
equal to `B(s)` only occurs in a rooted chain (`vals_le_B`, `tight_chain`). -/

namespace RTree

lemma mem_valsL (m x : ℤ) : ∀ cs : List RTree, x ∈ valsL m cs ↔ ∃ d ∈ cs, x ∈ d.vals m
  | [] => by simp [valsL]
  | d :: ds => by simp [valsL, mem_valsL m x ds]

lemma sizeL_eq_zero : ∀ cs : List RTree, sizeL cs = 0 → cs = []
  | [], _ => rfl
  | d :: ds, h => by
      rw [sizeL_cons] at h
      have := size_pos d
      omega

lemma eq_single {d : RTree} : ∀ {cs : List RTree}, d ∈ cs → sizeL cs ≤ d.size → cs = [d]
  | [], h, _ => by simp at h
  | e :: es, h, hs => by
      rw [sizeL_cons] at hs
      rcases List.mem_cons.mp h with rfl | h'
      · rw [sizeL_eq_zero es (by omega)]
      · have := size_le_sizeL h'
        have := size_pos e
        omega

lemma vals_le_B (n : ℤ) (m : ℕ) : ∀ D : RTree, D.size ≤ m → 2 * (D.size : ℤ) ≤ n →
    ∀ x ∈ D.vals n, x ≤ (D.size : ℤ) * (n - D.size - 1) := by
  induction m with
  | zero => intro D h; have := size_pos D; omega
  | succ m ih =>
    rintro ⟨cs⟩ h hn x hx
    simp only [vals, List.mem_cons, List.mem_map] at hx
    rw [size_node] at h hn ⊢
    push_cast at hn ⊢
    have hS : (0 : ℤ) ≤ sizeL cs := by positivity
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · push_cast
      nlinarith [mul_nonneg hS (by linarith : (0 : ℤ) ≤ n - sizeL cs - 1)]
    · obtain ⟨d, hd, hyd⟩ := (mem_valsL n y cs).mp hy
      have hds := size_le_sizeL hd
      have hds' : (d.size : ℤ) ≤ sizeL cs := by exact_mod_cast hds
      have := ih d (by omega) (by linarith) y hyd
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (sizeL cs : ℤ) - d.size)
        (by linarith : (0 : ℤ) ≤ n - 1 - sizeL cs - d.size)]

lemma tight_chain (n : ℤ) (m : ℕ) : ∀ D : RTree, D.size ≤ m → 2 * (D.size : ℤ) ≤ n →
    ∀ x ∈ D.vals n, x = (D.size : ℤ) * (n - D.size - 1) → D.IsChain := by
  induction m with
  | zero => intro D h; have := size_pos D; omega
  | succ m ih =>
    rintro ⟨cs⟩ h hn x hx hxe
    simp only [vals, List.mem_cons, List.mem_map] at hx
    rw [size_node] at h hn hxe
    push_cast at hn hxe
    have hS : (0 : ℤ) ≤ sizeL cs := by positivity
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · push_cast at hxe
      have h0 : (sizeL cs : ℤ) * (n - sizeL cs - 1) = 0 := by linarith
      have hpos : (0 : ℤ) < n - sizeL cs - 1 := by linarith
      have : (sizeL cs : ℤ) = 0 := by
        rcases mul_eq_zero.mp h0 with h' | h'
        · exact h'
        · linarith
      rw [sizeL_eq_zero cs (by exact_mod_cast this)]
      simp [IsChain]
    · obtain ⟨d, hd, hyd⟩ := (mem_valsL n y cs).mp hy
      have hds := size_le_sizeL hd
      have hds' : (d.size : ℤ) ≤ sizeL cs := by exact_mod_cast hds
      have hdn : 2 * (d.size : ℤ) ≤ n := by linarith
      have hyle := vals_le_B n m d (by omega) hdn y hyd
      push_cast at hxe
      have hy' : y = (sizeL cs : ℤ) * (n - sizeL cs - 1) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (sizeL cs : ℤ) - d.size)
          (by linarith : (0 : ℤ) ≤ n - 1 - sizeL cs - d.size)]
      have heq : (d.size : ℤ) = sizeL cs := by
        by_contra hne
        have hlt : (d.size : ℤ) + 1 ≤ sizeL cs := by omega
        nlinarith [mul_le_mul_of_nonneg_right hlt
          (by linarith : (0 : ℤ) ≤ n - 2 - sizeL cs - d.size)]
      have hcs : cs = [d] := eq_single hd (by exact_mod_cast heq.ge)
      subst hcs
      have := ih d (by omega) hdn y hyd (by rw [hy', heq])
      simpa [IsChain] using this

end RTree

lemma phiMax_eq (n : ℕ) : phiMax n = ((n / 2 : ℕ) : ℤ) * ((n : ℤ) - (n / 2 : ℕ) - 1) := by
  unfold phiMax
  split_ifs with h
  · have : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + 1 := by omega
    rw [this]; ring
  · have : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
    rw [this]; ring

/-- Along a centroid-to-`v` path the far-side sizes `t_i` strictly decrease from `t₁ ≤ h`, and
`φ(v) = ∑ (n - 2 t_i)`. Hence every value of a branch is at most `phiMax n`. -/
theorem vals_le_phiMax (D : RTree) (hD : 2 * (D.size : ℤ) ≤ n) :
    ∀ x ∈ D.vals n, x ≤ phiMax n := by
  intro x hx
  have h1 := RTree.vals_le_B n D.size D le_rfl hD x hx
  rw [phiMax_eq]
  have hh : (D.size : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := by omega
  have hh2 : (n : ℤ) ≤ 2 * ((n / 2 : ℕ) : ℤ) + 1 := by omega
  have hh3 : 2 * ((n / 2 : ℕ) : ℤ) ≤ n := by omega
  rcases eq_or_lt_of_le hh with he | hlt
  · rw [← he]; exact h1
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ ((n / 2 : ℕ) : ℤ) - D.size)
      (by linarith : (0 : ℤ) ≤ (n : ℤ) - 1 - (n / 2 : ℕ) - D.size)]

/-- Equality case: `phiMax n` is attained only in a branch that is a rooted chain of size `h`
(n odd), or of size `h` or `h - 1` (n even). -/
theorem phiMax_attained (D : RTree) (hD : 2 * (D.size : ℤ) ≤ n) (hx : phiMax n ∈ D.vals n) :
    D.IsChain ∧ (D.size = n / 2 ∨ (n % 2 = 0 ∧ D.size + 1 = n / 2)) := by
  have h1 := RTree.vals_le_B n D.size D le_rfl hD _ hx
  rw [phiMax_eq] at h1 hx
  set H : ℕ := n / 2 with hH
  have hh : (D.size : ℤ) ≤ H := by omega
  have hh2 : (n : ℤ) ≤ 2 * (H : ℤ) + 1 := by omega
  have hh3 : 2 * (H : ℤ) ≤ n := by omega
  have hs1 : (1 : ℤ) ≤ D.size := by exact_mod_cast RTree.size_pos D
  -- `B(H) - B(s) = (H - s)(n - 1 - H - s)`
  have key : ((H : ℤ) - D.size) * ((n : ℤ) - 1 - H - D.size) ≤ 0 := by nlinarith
  have hcase : (D.size : ℤ) = H ∨ ((n : ℤ) = 2 * H ∧ (D.size : ℤ) + 1 = H) := by
    rcases eq_or_lt_of_le hh with he | hlt
    · exact Or.inl he
    · right
      have hpos : (0 : ℤ) < (H : ℤ) - D.size := by linarith
      have : (n : ℤ) - 1 - H - D.size ≤ 0 := by
        by_contra hc
        push Not at hc
        nlinarith [mul_pos hpos hc]
      constructor <;> omega
  have htight : (H : ℤ) * ((n : ℤ) - H - 1) = (D.size : ℤ) * (n - D.size - 1) := by
    rcases hcase with he | ⟨hn2, he⟩
    · rw [he]
    · rw [hn2, ← he]; ring
  refine ⟨RTree.tight_chain n D.size D le_rfl hD _ hx htight, ?_⟩
  rcases hcase with he | ⟨hn2, he⟩
  · left; exact_mod_cast he
  · right
    constructor
    · omega
    · exact_mod_cast he

/-! ### Equality in `D₂` forces the path

Let `c` minimise `σ` and `φ = σ - σ(c)`. Along a geodesic from `c` the side sizes strictly
decrease from at most `h`, so `φ ≤ h(n - h - 1)` (`phi_le`), and for odd `n` every `φ(v)`,
`v ≠ c`, is at least `1`. Equality in `D₂` then forces two vertices with `φ = h(n-h-1)`
(and, for even `n`, a second vertex `c'` with `φ = 0`, which is a neighbour of `c` splitting
the tree into two halves of size `h`). Each extreme vertex is the end of a geodesic of length
`h` whose first side has size `h`, and the two ends are at distance `n - 1`
(`geo_side_eq`, `geo_far`), so `T` is the path (`iso_path_of_dist`). Only `D₂` is used. -/

section D2

variable {T : SimpleGraph (Fin n)}

lemma phi_le (hT : T.IsTree) {r : Fin n} (hmin : ∀ v, sigma T r ≤ sigma T v) (v : Fin n) :
    sigma T v - sigma T r ≤ ((n / 2 : ℕ) : ℤ) * ((n : ℤ) - (n / 2 : ℕ) - 1) := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r v
  have hh1 : 2 * ((n / 2 : ℕ) : ℤ) ≤ n := by omega
  have hh2 : (n : ℤ) ≤ 2 * ((n / 2 : ℕ) : ℤ) + 1 := by omega
  have hh0 : (0 : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := by positivity
  rcases Nat.eq_zero_or_pos q.length with h0 | hpos
  · have : r = v := SimpleGraph.Walk.eq_of_length_eq_zero h0
    subst this
    rcases Nat.eq_zero_or_pos (n / 2) with hz | hz
    · rw [hz]; simp
    · have : (1 : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := by exact_mod_cast hz
      nlinarith
  · obtain ⟨hL, h2s, hup, -⟩ := geo_bounds hT hmin q hq hpos
    have hL' : (q.length : ℤ) ≤ (side T r (q.getVert 1)).card := by exact_mod_cast hL
    have hs' : 2 * ((side T r (q.getVert 1)).card : ℤ) ≤ n := by exact_mod_cast h2s
    have hLh : (q.length : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := by omega
    have hpos' : (1 : ℤ) ≤ q.length := by exact_mod_cast hpos
    have key : sigma T v - sigma T r ≤ (q.length : ℤ) * (n - q.length - 1) := by nlinarith
    rcases eq_or_lt_of_le hLh with he | hlt
    · rw [he] at key; exact key
    · have : (q.length : ℤ) + 1 ≤ ((n / 2 : ℕ) : ℤ) := by omega
      nlinarith

lemma phi_pos_odd (hT : T.IsTree) {r : Fin n} (hmin : ∀ v, sigma T r ≤ sigma T v)
    (hodd : n % 2 = 1) {v : Fin n} (hv : v ≠ r) : 1 ≤ sigma T v - sigma T r := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r v
  rcases Nat.eq_zero_or_pos q.length with h0 | hpos
  · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm hv
  · obtain ⟨-, h2s, -, hlow⟩ := geo_bounds hT hmin q hq hpos
    have : 2 * ((side T r (q.getVert 1)).card : ℤ) + 1 ≤ n := by
      have : 2 * (side T r (q.getVert 1)).card + 1 ≤ n := by omega
      exact_mod_cast this
    have : (1 : ℤ) ≤ q.length := by exact_mod_cast hpos
    linarith

lemma side_card_add (hT : T.IsTree) {a b : Fin n} (hab : T.Adj a b) :
    (side T a b).card + (side T b a).card = n := by
  classical
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun x => T.dist b x < T.dist a x)
  rw [card_univ, Fintype.card_fin] at h
  have e1 : side T a b = univ.filter (fun x => T.dist b x < T.dist a x) := by
    ext x; simp [side]
  have e2 : side T b a = univ.filter (fun x => ¬ T.dist b x < T.dist a x) := by
    ext x
    simp only [mem_side, mem_filter, mem_univ, true_and]
    rcases adj_dist hT hab x with h | h <;> omega
  rw [e1, e2]
  exact h

lemma mem_side_or (hT : T.IsTree) {a b : Fin n} (hab : T.Adj a b) (x : Fin n) :
    x ∈ side T a b ∨ x ∈ side T b a := by
  simp only [mem_side]
  rcases adj_dist hT hab x with h | h <;> omega

/-- Even `n`: an extreme vertex on the far side of `r'` ends a geodesic of length `h`
through `r'`. -/
lemma even_chain (hT : T.IsTree) {r r' u : Fin n} (hmin : ∀ v, sigma T r ≤ sigma T v)
    (hadj : T.Adj r r') (h : ℕ) (hn : n = 2 * h) (hs : (side T r r').card = h)
    (hu : u ∈ side T r r') (hφ : sigma T u - sigma T r = (h : ℤ) * h - h) :
    ∃ q : T.Walk r u, q.length = T.dist r u ∧ q.length = h ∧ q.getVert 1 = r' := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r u
  have hpos : 1 ≤ q.length := by
    rcases Nat.eq_zero_or_pos q.length with h0 | h0
    · have := SimpleGraph.Walk.eq_of_length_eq_zero h0
      subst this
      exact absurd hu (self_not_mem_side hadj)
    · exact h0
  have hg1 : q.getVert 1 = r' := by
    have hadj1 := q.adj_getVert_succ (show 0 < q.length by omega)
    rw [q.getVert_zero, zero_add] at hadj1
    have h1 := geo_dist hT.connected q hq (show 1 ≤ q.length by omega) le_rfl
    rw [q.getVert_length] at h1
    exact closer_unique hT hadj1 hadj (by omega) (mem_side.mp hu)
  obtain ⟨hL, -, hup, -⟩ := geo_bounds hT hmin q hq hpos
  rw [hg1, hs] at hL hup
  refine ⟨q, hq, ?_, hg1⟩
  have hL' : (q.length : ℤ) ≤ h := by exact_mod_cast hL
  have hpos' : (1 : ℤ) ≤ q.length := by exact_mod_cast hpos
  have hn' : (n : ℤ) = 2 * (h : ℤ) := by rw [hn]; push_cast; ring
  rw [hn'] at hup
  by_contra hne
  have : (q.length : ℤ) + 1 ≤ h := by omega
  nlinarith

/-- Even `n`: two extreme vertices on the same side of the central edge coincide. -/
lemma even_same (hT : T.IsTree) {r r' u₁ u₂ : Fin n} (hmin : ∀ v, sigma T r ≤ sigma T v)
    (hadj : T.Adj r r') (h : ℕ) (hn : n = 2 * h) (hs : (side T r r').card = h)
    (hu₁ : u₁ ∈ side T r r') (hu₂ : u₂ ∈ side T r r')
    (hφ₁ : sigma T u₁ - sigma T r = (h : ℤ) * h - h)
    (hφ₂ : sigma T u₂ - sigma T r = (h : ℤ) * h - h) : u₂ = u₁ := by
  obtain ⟨q₁, hq₁, hL₁, hg₁⟩ := even_chain hT hmin hadj h hn hs hu₁ hφ₁
  obtain ⟨q₂, hq₂, hL₂, -⟩ := even_chain hT hmin hadj h hn hs hu₂ hφ₂
  exact geo_side_eq hT q₁ hq₁ (by rw [hg₁, hs, hL₁]) u₂ (by rwa [hg₁]) (by omega)

/-- Even `n`: extreme vertices on opposite sides of the central edge are at distance `n - 1`. -/
lemma even_mixed (hT : T.IsTree) {r r' u₁ u₂ : Fin n} (hmin : ∀ v, sigma T r ≤ sigma T v)
    (hmin' : ∀ v, sigma T r' ≤ sigma T v) (hadj : T.Adj r r') (h : ℕ) (hn : n = 2 * h)
    (hs : (side T r r').card = h) (hs' : (side T r' r).card = h)
    (hu₁ : u₁ ∈ side T r r') (hu₂ : u₂ ∈ side T r' r)
    (hφ₁ : sigma T u₁ - sigma T r = (h : ℤ) * h - h)
    (hφ₂ : sigma T u₂ - sigma T r' = (h : ℤ) * h - h) : T.dist u₁ u₂ + 1 = n := by
  obtain ⟨q₁, hq₁, hL₁, hg₁⟩ := even_chain hT hmin hadj h hn hs hu₁ hφ₁
  obtain ⟨q₂, hq₂, hL₂, -⟩ := even_chain hT hmin' hadj.symm h hn hs' hu₂ hφ₂
  have hnot : u₂ ∉ side T r (q₁.getVert 1) := by
    rw [hg₁]
    intro hu
    rw [mem_side] at hu hu₂
    omega
  have hfar := geo_far hT q₁ hq₁ (by omega) hnot
  have hd : T.dist r u₂ + 1 = T.dist r' u₂ := by
    rw [mem_side] at hu₂
    rcases adj_dist hT hadj u₂ with h' | h' <;> omega
  omega

end D2

set_option linter.unusedVariables false in
/-- Equality in `D₁` and `D₂` forces the path (n ≥ 4). Paper argument: §7.
(Only `D₂` is needed.) -/
theorem eq_D1_D2_path (hn : 4 ≤ n) (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (h1 : Dk (sigma T) 1 = Dk (sigma (SimpleGraph.pathGraph n)) 1)
    (h2 : Dk (sigma T) 2 = Dk (sigma (SimpleGraph.pathGraph n)) 2) :
    Nonempty (T ≃g SimpleGraph.pathGraph n) := by
  classical
  obtain ⟨x0⟩ := hT.connected.nonempty
  obtain ⟨c, -, hc⟩ := exists_min_image univ (sigma T) ⟨x0, mem_univ _⟩
  have hmin : ∀ v, sigma T c ≤ sigma T v := fun v => hc v (mem_univ _)
  rw [Dk_path (k := 2) (by norm_num) (by omega)] at h2
  obtain ⟨X, Y, hX, hY, hD⟩ := Dk_attained (sigma T) (show 2 ≤ n by omega)
  rw [hD] at h2
  obtain ⟨x1, x2, hx12, rfl⟩ := card_eq_two.mp hX
  obtain ⟨y1, y2, hy12, rfl⟩ := card_eq_two.mp hY
  rw [sum_pair hx12, sum_pair hy12] at h2
  have hP := fun v => phi_le hT hmin v
  have hy1 := hmin y1
  have hy2 := hmin y2
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- n = 2h
    obtain ⟨hA, hB⟩ := multAB_even_even h 1 le_rfl
    rw [hA, hB] at h2
    have e : 2 * h / 2 = h := by omega
    simp only [e] at hP
    have hx1 : sigma T x1 - sigma T c ≤ (h : ℤ) * h - h := by
      have := hP x1; push_cast at this; linarith
    have hx2 : sigma T x2 - sigma T c ≤ (h : ℤ) * h - h := by
      have := hP x2; push_cast at this; linarith
    have h2' : sigma T x1 + sigma T x2 - (sigma T y1 + sigma T y2) = 2 * ((h : ℤ) * h - h) := by
      rw [h2]; push_cast; ring
    have ex1 : sigma T x1 - sigma T c = (h : ℤ) * h - h := by linarith
    have ex2 : sigma T x2 - sigma T c = (h : ℤ) * h - h := by linarith
    obtain ⟨c', hc'c, hσc'⟩ : ∃ c', c' ≠ c ∧ sigma T c' = sigma T c := by
      by_cases hy : y1 = c
      · exact ⟨y2, fun h' => hy12 (hy.trans h'.symm), by linarith⟩
      · exact ⟨y1, hy, by linarith⟩
    -- `c'` is a neighbour of `c` with a side of size `h`
    obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist c c'
    have hpos : 1 ≤ q.length := by
      rcases Nat.eq_zero_or_pos q.length with h0 | h0
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm hc'c
      · exact h0
    obtain ⟨-, h2s, -, hlow⟩ := geo_bounds hT hmin q hq hpos
    have hs2 : (2 * (side T c (q.getVert 1)).card : ℤ) ≤ 2 * h := by exact_mod_cast h2s
    have hpos' : (1 : ℤ) ≤ q.length := by exact_mod_cast hpos
    rw [hσc'] at hlow
    push_cast at hlow
    have hL1 : q.length = 1 := by
      have : (q.length : ℤ) ≤ 1 := by linarith
      omega
    have hsh : (side T c (q.getVert 1)).card = h := by
      have : ((side T c (q.getVert 1)).card : ℤ) = h := by linarith
      exact_mod_cast this
    have hg1 : q.getVert 1 = c' := by rw [← hL1, q.getVert_length]
    rw [hg1] at hsh
    have hadj : T.Adj c c' := by
      have := q.adj_getVert_succ (show 0 < q.length by omega)
      rwa [q.getVert_zero, zero_add, hg1] at this
    have hmin' : ∀ v, sigma T c' ≤ sigma T v := fun v => by rw [hσc']; exact hmin v
    have hsh' : (side T c' c).card = h := by
      have := side_card_add hT hadj
      omega
    have ex1' : sigma T x1 - sigma T c' = (h : ℤ) * h - h := by rw [hσc']; exact ex1
    have ex2' : sigma T x2 - sigma T c' = (h : ℤ) * h - h := by rw [hσc']; exact ex2
    have hn2 : 2 * h = 2 * h := rfl
    apply iso_path_of_dist hT.connected (u := x1) (v := x2)
    rcases mem_side_or hT hadj x1 with hs1 | hs1 <;>
      rcases mem_side_or hT hadj x2 with hs2 | hs2
    · exact absurd (even_same hT hmin hadj h hn2 hsh hs1 hs2 ex1 ex2) (Ne.symm hx12)
    · exact even_mixed hT hmin hmin' hadj h hn2 hsh hsh' hs1 hs2 ex1 ex2'
    · rw [SimpleGraph.dist_comm]
      exact even_mixed hT hmin hmin' hadj h hn2 hsh hsh' hs2 hs1 ex2 ex1'
    · exact absurd (even_same hT hmin' hadj.symm h hn2 hsh' hs1 hs2 ex1' ex2') (Ne.symm hx12)
  · -- n = 2h + 1
    obtain ⟨hA, hB⟩ := multAB_odd_even h 1
    rw [hA, hB] at h2
    have e : (2 * h + 1) / 2 = h := by omega
    simp only [e] at hP
    have hx1 : sigma T x1 - sigma T c ≤ (h : ℤ) * h := by
      have := hP x1; push_cast at this; linarith
    have hx2 : sigma T x2 - sigma T c ≤ (h : ℤ) * h := by
      have := hP x2; push_cast at this; linarith
    have h2' : sigma T x1 + sigma T x2 - (sigma T y1 + sigma T y2) = 2 * ((h : ℤ) * h) - 1 := by
      rw [h2]; push_cast; ring
    have hodd : (2 * h + 1) % 2 = 1 := by omega
    have hy : 1 ≤ sigma T y1 - sigma T c + (sigma T y2 - sigma T c) := by
      by_cases hy : y1 = c
      · have := phi_pos_odd hT hmin hodd (v := y2) (fun h' => hy12 (hy.trans h'.symm))
        linarith
      · have := phi_pos_odd hT hmin hodd hy
        linarith
    have ex1 : sigma T x1 - sigma T c = (h : ℤ) * h := by linarith
    have ex2 : sigma T x2 - sigma T c = (h : ℤ) * h := by linarith
    have hh2 : 2 ≤ h := by omega
    -- each extreme vertex ends a geodesic of length `h` whose first side has size `h`
    have chain : ∀ u, sigma T u - sigma T c = (h : ℤ) * h →
        ∃ q : T.Walk c u, q.length = T.dist c u ∧ q.length = h ∧
          (side T c (q.getVert 1)).card = h := by
      intro u hu
      obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist c u
      have hpos : 1 ≤ q.length := by
        rcases Nat.eq_zero_or_pos q.length with h0 | h0
        · have := SimpleGraph.Walk.eq_of_length_eq_zero h0
          subst this
          have : (4 : ℤ) ≤ (h : ℤ) * h := by
            have : (2 : ℤ) ≤ h := by exact_mod_cast hh2
            nlinarith
          linarith
        · exact h0
      obtain ⟨hL, h2s, hup, -⟩ := geo_bounds hT hmin q hq hpos
      have hL' : (q.length : ℤ) ≤ (side T c (q.getVert 1)).card := by exact_mod_cast hL
      have hs' : 2 * ((side T c (q.getVert 1)).card : ℤ) ≤ 2 * h + 1 := by exact_mod_cast h2s
      push_cast at hup
      have hLh : q.length = h := by
        have h3 : (h : ℤ) * h ≤ (q.length : ℤ) * (2 * h - q.length) := by nlinarith
        have : (h : ℤ) = q.length := by nlinarith [sq_nonneg ((h : ℤ) - q.length)]
        exact_mod_cast this.symm
      refine ⟨q, hq, hLh, ?_⟩
      omega
    obtain ⟨q1, hq1, hL1, hs1⟩ := chain x1 ex1
    obtain ⟨q2, hq2, hL2, -⟩ := chain x2 ex2
    apply iso_path_of_dist hT.connected (u := x1) (v := x2)
    by_cases hin : x2 ∈ side T c (q1.getVert 1)
    · exact absurd (geo_side_eq hT q1 hq1 (by rw [hs1, hL1]) x2 hin (by omega)) (Ne.symm hx12)
    · have := geo_far hT q1 hq1 (by omega) hin
      omega

/-- Trees on at most 3 vertices are paths. -/
theorem small_tree_path (hn : n ≤ 3) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    Nonempty (T ≃g SimpleGraph.pathGraph n) := by
  classical
  interval_cases n
  · -- n = 0: a tree is nonempty
    obtain ⟨x⟩ := hT.connected.nonempty
    exact x.elim0
  · -- n = 1: no edges at all
    refine ⟨⟨Equiv.refl _, ?_⟩⟩
    intro a b
    fin_cases a; fin_cases b
    simp
  · -- n = 2: the unique edge is `01`
    have hcard := hT.card_edgeFinset
    have hE : T.edgeFinset =
        ({s(0, 1)} : Finset (Sym2 (Fin 2))).filter (fun e => e ∈ T.edgeSet) := by
      ext e
      induction e using Sym2.ind with
      | h a b =>
        simp only [SimpleGraph.mem_edgeFinset, mem_filter, mem_singleton, SimpleGraph.mem_edgeSet]
        fin_cases a <;> fin_cases b <;> simp [T.adj_comm 1 0]
    rw [hE] at hcard
    by_cases h01 : T.Adj 0 1
    · refine ⟨⟨Equiv.refl _, ?_⟩⟩
      intro a b
      fin_cases a <;> fin_cases b <;> simp [SimpleGraph.pathGraph_adj, h01, T.adj_comm 1 0]
    · simp [filter_singleton, h01] at hcard
  · -- n = 3: exactly two of the three possible edges
    have hcard := hT.card_edgeFinset
    have hE : T.edgeFinset = ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))).filter
        (fun e => e ∈ T.edgeSet) := by
      ext e
      induction e using Sym2.ind with
      | h a b =>
        simp only [SimpleGraph.mem_edgeFinset, mem_filter, mem_insert, mem_singleton,
          SimpleGraph.mem_edgeSet]
        fin_cases a <;> fin_cases b <;>
          simp [T.adj_comm 1 0, T.adj_comm 2 0, T.adj_comm 2 1]
    rw [hE] at hcard
    have h10 := T.adj_comm 1 0
    have h20 := T.adj_comm 2 0
    have h21 := T.adj_comm 2 1
    by_cases h01 : T.Adj 0 1 <;> by_cases h02 : T.Adj 0 2 <;> by_cases h12 : T.Adj 1 2 <;>
      simp [filter_insert, filter_singleton, h01, h02, h12] at hcard
    · -- edges 01, 02: centre 0 goes to 1
      refine ⟨⟨Equiv.swap 0 1, ?_⟩⟩
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [SimpleGraph.pathGraph_adj, Equiv.swap_apply_def, h01, h02, h12, h10, h20, h21]
    · -- edges 01, 12: already the path
      refine ⟨⟨Equiv.refl _, ?_⟩⟩
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [SimpleGraph.pathGraph_adj, h01, h02, h12, h10, h20, h21]
    · -- edges 02, 12: centre 2 goes to 1
      refine ⟨⟨Equiv.swap 1 2, ?_⟩⟩
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [SimpleGraph.pathGraph_adj, Equiv.swap_apply_def, h01, h02, h12, h10, h20, h21]

/-- `A` is an isomorphism invariant. -/
theorem A_iso {T T' : SimpleGraph (Fin n)} (e : T ≃g T') : A T = A T' := by
  have hsig : ∀ v, sigma T' (e v) = sigma T v := by
    intro v
    unfold sigma
    rw [← Equiv.sum_comp e.toEquiv]
    apply sum_congr rfl
    intro x _
    have := SimpleGraph.Iso.dist_eq e v x
    exact_mod_cast this
  unfold A
  rw [← sumAbs_comp_perm (sigma T') e.toEquiv]
  congr 1
  funext v
  exact (hsig v).symm

end TTI
