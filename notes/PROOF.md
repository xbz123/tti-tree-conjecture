# The path uniquely maximises Azari's TTI among trees — complete proof draft (2026-11-27)

中文概要：本文件按顺序整理了"在 n 个顶点的树中，A(T) = Σ_{u<v} |σ(u) − σ(v)| 由路 P_n 唯一取到最大值"的完整证明稿。
证明分为：化归到 D_k（第 1 节）、关键引理（第 2 节）、按子树大小的归纳（第 3 节，需要 (T)、(F)、(Z) 三个不等式）、
各不等式的证明（第 4–6 节）、唯一性（第 7 节）。其中若干代数步骤由脚本做符号恒等式和正系数校验（第 8 节列出）。
这是 AI（Claude）在一次会话中完成的草稿，尚未经人逐行复核，也没有 Lean 形式化。若用于论文，需要独立复核，
并按期刊要求披露 AI 的参与。

Problem: Tamura–Palacios–Petojević, arXiv 2610.05663, §7 (the quantity is Azari's TTI number). For every tree T on
n vertices, A(T) = Σ_{u<v} |σ(u) − σ(v)| ≤ A(P_n), with equality only for P_n. Here σ(v) = Σ_x d(v,x).

Status: every step below is either proved in the text or reduced to an explicit identity / positivity certificate
that a script checks exactly (sympy, rational arithmetic). Independent review is still needed. Not formalised.

## 1. Reduction to D_k
D_k(T) = (sum of the k largest σ) − (sum of the k smallest σ). Then A(T) = Σ_{k=1}^{n−1} D_k(T) and D_k = D_{n−k},
so it suffices to show D_k(T) ≤ D_k(P_n) for 1 ≤ k ≤ n/2.

## 2. Multipliers and the Key Lemma
h = ⌊n/2⌋. Multipliers (a,b), 0 ≤ a ≤ b:
- n even: j = ⌈k/2⌉ − 1, a = j(j+1), b = (h−j)(h−j−1);
- n odd, k = 2j+1: a = j(j+1), b = (h−j)²;  n odd, k = 2j: a = j², b = (h+1−j)(h−j).
(E) a(n−k) + b·k = D_k(P_n). Polynomial identity in (h, j) per case [E_sym.py].
Let c be a centroid, φ(v) = σ(v) − σ(c) ≥ 0, g(x) = (x−b)^+ − min(x,a).
**Key Lemma.** Σ_v g(φ(v)) ≤ 0.
Key Lemma ⇒ D_k(T) ≤ D_k(P_n): for the top k-set X and bottom k-set Y,
D_k = Σ_X φ − Σ_Y φ ≤ bk + Σ_v (φ−b)^+ − Σ_Y min(φ,a) ≤ bk + Σ_{v∉Y} min(φ,a) ≤ bk + a(n−k) = D_k(P_n).

## 3. Induction over subtrees
For a rooted tree D and offset s ≥ 0: G(D,s) = Σ_{v∈D} g(s + φ_D(v)), φ_D(v) = Σ_{u on root..v} (n − 2|subtree(u)|).
(Then for a centroid branch D, φ = φ_D on D, so the Key Lemma is Σ_branches G(D,0) ≤ 0.)
Chain C(t,s) = Σ_{i=1}^t g(s + i(n−2t+i−1)); star S(c,s) = g(s+n−2c) + (c−1)g(s+2n−2c−2); leaves l = n−2;
FM(t,s) = max(C(t,s), t·g(s+l)).
Claim, by induction on size: a tree of size c ≤ h has G ≤ max(C(c,s), S(c,s)); a forest of total size t ≤ h−1 has
G ≤ FM(t,s). Step: G(D,s) = g(s+n−2c) + G(children, s+n−2c) ≤ g(s+n−2c) + FM(c−1, s+n−2c) = max(C(c,s), S(c,s)),
and a forest is merged tree by tree using (T) and (F):
- (T) S(c,s) ≤ FM(c,s) for 1 ≤ c ≤ h−1;
- (F) FM(t1,s) + FM(t2,s) ≤ FM(t1+t2,s) for t1+t2 ≤ h−1;
- (Z) C(z,0) ≤ 0 and S(z,0) ≤ 0 for 1 ≤ z ≤ h (real multipliers).
(T)+(F) give the forest claim; (Z) gives the Key Lemma at the centroid (g(0) = 0, every branch has size ≤ h).
Offsets reduce to thresholds: for s ≤ a, g(s+x) = g_{a−s,b−s}(x) − s; for s > a, g(s+x) = (x−(b−s))^+ − a; the
constants cancel in (T), (F) (equal vertex counts), so (T), (F) are proved for all thresholds 0 ≤ a ≤ b.
Useful identity: for equal-size multisets X, W, Σg(W) − Σg(X) = β(a) + β(b) − β(0), β = U_W − U_X, U_S(x) = Σ(s−x)^+.

## 4. (T) — README Round 5b
Top-sum dominance of the chain over the star, plus the cases a ≤ M and a > M. Uses Σchain − Σstar =
Σ_{t=1}^{c−1}(t−1)(n−2t−2) ≥ 0 and n ≥ 2c+2.

## 5. (F) — README Rounds 6, 6c, 7, 8
FM(t) = t·C(1) + E(t)^+ with E(t) = C(t) − t·C(1); (F) ⇔ E^+ superadditive.
- (i) chain_t weakly majorises chain_{t1} ∪ chain_{t2} [maj_case1.py, maj_case2.py]; (ii-a) β ≥ β0 on [0,n]; (iii).
- CL case: E(T) > 0 ⇒ E(T+1) ≥ E(T) [Round 7, clstep_proof.py].
- CC case (P): E(t1), E(t2) > 0 ⇒ E(t1)+E(t2) ≤ E(t1+t2): for a' ≤ n from (ii-a) and (i); for a' > n from
  Theorem (W) S2·β(x) ≥ β0·U_X2(x) on x ≥ n [Round 8, Pproof.py].

## 6. (Z) — README Round 9
Star part: for n ≥ 37 every star argument is ≤ 2n−4 ≤ b, so g = −min(x,a) ≤ 0; for n < 37 by computation (zall.c).
Chain part: z = h − δ, chain values y_i = f(i+δ) − f(δ), f(u) = u² (n odd) or u(u−1) (n even). With H = h − j and the
identity C(h,0) = 0, C(z,0) = −Φ(δ) exactly (redcheck.py, n < 260), where
Φ(δ) = Σ_{s=1}^{j} min(w(δ), X_s) + T2(δ) − aδ, w = δ² (n odd) or δ(δ−1) (n even),
T2 = Σ_i min(2δi, a − y_i(0)) over i with y_i(0) < a, capped at i ≤ h−δ (terms beyond the cap count as a − y_i(0)),
X_s = s(2H+s) [odd/odd], s(2H+s) − H [odd/even], s(2H+s−1) [even n].
T2 is a minimum over initial segments m2, so Φ(δ) = ψ_{m2}(δ) = T1(δ) − Bδ + R for the actual m2 ≤ min(j, h−δ).
It suffices that ψ_{m2} ≥ 0 at every integer δ ∈ [0, h − max(m2,1)]. ψ_{m2} is piecewise a convex quadratic with
concave kinks, so its minimum on an interval is at an end or at a piece's own vertex.
- Right end: exact margin M(h−m2) + S(m2) (or a, j², a) against a loss bounded by the same quantity.
- odd/odd: piece-0 vertex by 4jR − B² = r(r−1)E ≥ 0; pieces s ≥ 1 by V1 (s ≤ 1.5u) or V2 with an S-procedure (s ≥ 1.5u).
- odd/even, even n: piece 0 on integers via ψ_0 = j(δ−r)(δ−r−1) + (nonnegative term); the real argument starts at
  δ_L = max(δ_1, r+1); vertices of pieces s ≥ 1 by V2 ≥ λg (λ = s/4 for s ≥ 2, λ = 1 for s = 1), each a Bernstein
  substitution plus AM-GM pairs; j = 2 is a finite check.
Scripts: zoo_proof.py, zrest_proof.py, amgm.py.

## 7. Uniqueness — README Round 10
A(T) = A(P_n) forces D_1(T) = D_1(P_n) and D_2(T) = D_2(P_n). Along a centroid-to-v path the far-side sizes t_i are
strictly decreasing with t_1 = branch size ≤ h, and φ(v) = Σ(n − 2t_i). The maximum φ is h² (n odd) or h(h−1) (n even)
and is attained only at the end of a branch that is a path of size h (n odd), or of size h or h−1 (n even).
Equality in D_2 then forces two such path branches whose sizes add up to n−1 (n even: also a branch of size exactly h,
from the second smallest φ = 0). Hence T = P_n.

## 8. Computer-checked steps (all in this folder; each prints "verified" or asserts)
E_sym.py (E); maj_case1.py, maj_case2.py (i); clstep_proof.py (CL); Pproof.py (W/P); zoo_proof.py, zrest_proof.py,
amgm.py (chain part of Z); zall.c (Z numerically, n ≤ 2000, and the star part for n < 37); redcheck.py (reduction);
treeA.c, treeDk.c, dkdp.c (independent exhaustive / DP checks of the theorem: all trees n ≤ 20, D_k for n ≤ 100).

## 9. What a reviewer should check first
1. The induction in §3 (offsets, forest merging, the claim for trees of size exactly h at the root).
2. Round 8's cell decomposition (index bounds p2 ≤ p1 ≤ p2 + d) and Round 7's exact formula for β.
3. In §6, the claim that the minimum of ψ is at ends or vertices, and the integer handling of piece 0.
4. That every positivity certificate covers the full parameter range it is used for (endpoints of the Bernstein
   substitutions, s = 1 and j = 2 special cases).
