# The path uniquely maximises the total transmission irregularity of trees

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24742198.svg)](https://doi.org/10.5281/zenodo.24742198)

For a vertex `v` of a tree `T` let `σ(v) = Σ_x d(v, x)` be its transmission. The total transmission
irregularity (Azari) is

    TTI(T) = Σ_{u<v} |σ(u) − σ(v)|.

**Theorem.** For every tree `T` on `n` vertices, `TTI(T) ≤ TTI(P_n)`, with equality if and only if `T` is the path `P_n`.

This answers the question of Tamura, Palacios and Petojević (arXiv:2610.05663, §7). Since
`HT(T) = (n − 1) W(T) + TTI(T)` for trees, the path is also the unique maximiser of the hitting time index among trees,
confirming a remark of Palacios, Tamura, Wiberg and Petojević (arXiv:2611.34295, §3).
This tree result for `HT`, and the identity above, were obtained independently by Y. Chen
([doi:10.5281/zenodo.24574394](https://doi.org/10.5281/zenodo.24574394), Lean formalisation at
[yingchen066/hitting-time-index-lean](https://github.com/yingchen066/hitting-time-index-lean)), who proves the
extremality directly for `HT`; that argument does not give the `TTI` theorem.

## Contents

| Folder | What it is |
|---|---|
| [`paper/`](paper) | The paper (`main.tex`, [`main.pdf`](paper/main.pdf)) and the ancillary check scripts (`paper/anc/`) |
| [`lean/`](lean) | Complete Lean 4 + Mathlib formalisation of the theorem, including uniqueness |
| [`notes/`](notes) | `PROOF.md`, the proof notes that the section references (§1–§7) in the Lean comments point to |

## Lean formalisation

The two main theorems, in `lean/TTI/Main.lean` (with `variable {n : ℕ}`):

```lean
theorem A_le_path (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    A T ≤ A (SimpleGraph.pathGraph n)

theorem A_eq_path_iff (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    A T = A (SimpleGraph.pathGraph n) ↔ Nonempty (T ≃g SimpleGraph.pathGraph n)
```

where, in `lean/TTI/Defs.lean`,

```lean
noncomputable def sigma (T : SimpleGraph (Fin n)) (v : Fin n) : ℤ := ∑ x, (T.dist v x : ℤ)
def sumAbs (f : Fin n → ℤ) : ℤ := ∑ u, ∑ v ∈ Ioi u, |f u - f v|
noncomputable def A (T : SimpleGraph (Fin n)) : ℤ := sumAbs (sigma T)
```

- Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`.
- No `sorry`, `admit`, `native_decide` or user-declared axioms. `#print axioms` for both theorems
  (see `lean/TTI/Axioms.lean`) reports only `propext`, `Classical.choice`, `Quot.sound`.
- Some comments in the Lean sources also mention "README Round N"; these refer to an internal development log that is
  not part of this repository. The arguments themselves are in the Lean code and in the paper.

To build:

```sh
cd lean
lake exe cache get
lake build
```

## Check scripts

`paper/anc/` contains the exact computer-algebra certificates (Python + sympy) and the numerical checks (C, Python).
Section 10 of the paper says what each one verifies. `treeA.c` and `treeDk.c` read graph6 from stdin, e.g.
`gentreeg 12 | copyg -gq | ./treeA` (nauty's `gentreeg` writes sparse6, hence `copyg -gq`).

## Status

The Lean proof is complete. The paper is a **draft**: all steps of the proof are written out (Sections 7 and 8 follow
the Lean proofs). Comments marked `% [CONFIRM]` in `main.tex` list what the author still has to complete before
journal submission (AI statement for the target journal, acknowledgements).

## Author and AI use

Bingzhou Xie. The proof, the scripts, the Lean formalisation and the text were developed with substantial help from
Claude (Anthropic); see the section "Use of AI tools" in the paper.

## License

Code (Lean sources and scripts): MIT, see [`LICENSE`](LICENSE). The paper (`paper/main.tex`, `paper/main.pdf`) and the notes (`notes/`) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
