# 编译状态（2026-11-28，本地）

Lean `v4.37.0-rc1`，Mathlib `v4.37.0-rc1`（commit 31ce06e）。命令：`lake build`。

**结果：** 整个库 `TTI` 编译通过，没有错误，也没有警告。**sorry 从 17 个减到 0 个。**

**两条主定理都已完全形式化：**
- `A_le_path`：任意 n 点树 T 都有 A(T) ≤ A(P_n)。
- `A_eq_path_iff`：A(T) = A(P_n) 当且仅当 T ≅ P_n。

两者都只依赖 `propext`、`Classical.choice`、`Quot.sound`（见文末公理检查）。所有 theorem/def 的陈述与云端原稿逐字一致，只有 `GL` 改名为 `Gf`，见下一节。

## 对云端草稿的改动（都不涉及定理陈述）
脚本逐条比较了 47 个 theorem/def 的陈述，除 `GL` → `Gf` 改名外与原稿完全一致。
1. 库名用 `TTI`（Windows 不区分大小写，`lake new` 生成的 `Tti/` 与草稿的 `TTI/` 会撞名）。lakefile 用 `lakefile.toml`，加了 `autoImplicit = false`。
2. `GL` 改名为 `Gf`，因为 `GL` 是 Mathlib 里一般线性群的记号。
3. `key_branches`：没有 `List.sum_nonpos`，改用 `List.sum_le_length_nsmul _ 0`。
4. `Dk_symm` 挪到 `Dk_attained` 之后，`sumAbs_eq_sum_Dk` 挪到 SortedSums 末尾，因为它们的证明要用到后面的引理。
5. 消除弃用警告：`dif_pos` → `dite_eq_left`，`if_pos`/`if_neg`/`if_true` → `ite_eq_left`/`ite_eq_right`/`ite_true`，`push_neg` → `push Not`。

## 已证的 sorry 及证法
### 第二轮（容易的 7 个）
| 定理 | 证法 |
|---|---|
| `mult_nonneg_le` | 按 n、k 的奇偶分三种情形，`omega` 得到 `2j+1 ≤ h` 或 `2j ≤ h`，再用 `nlinarith` |
| `Dk_symm` | 两个方向都取补集，用 `Dk_attained` 和 `diff_le_Dk` |
| `pathGraph_dist` | 下界：对 walk 归纳，每步下标变 1；上界：显式构造单调 walk |
| `sigma_path` | 化成 `range n` 上的和，用闭式 `two_sum_abs_range` |
| `pathGraph_isTree` | Mathlib 的 `isTree_pathGraph` |
| `A_iso` | `two_mul_sumAbs`、`sumAbs_comp_perm`（置换不变）加 `Iso.dist_eq` |
| `small_tree_path` | `interval_cases n`；n=2、3 用"边数 = n−1"枚举可能的边，再显式写同构 |

### 第三轮（中等的 4 个）
| 定理 | 证法 |
|---|---|
| `sumAbs_eq_sum_Dk` | 交换引理 `sum_le_of_dominates`：若 X 内的值都不小于 X 外的值，则 X 的和最大。由此得 `Dk_eq_of_dominates`：D_k = 前 k 大之和 − 前 k 小之和。再证 `Dk_comp_perm`（置换不变），用 `Tuple.sort` 排序，两边都化成 Σ_i (i − (n−1−i)) g_i |
| `Dk_path` | 取两端 ⌈k/2⌉+⌊k/2⌋ 个点为前 k 大、中间连续 k 个点为前 k 小。σ 的大小顺序由 4σ(i) = (2i−n+1)² + n² − 1 给出。区间和用三次闭式 `three_sum_Qp`，得到 `Dk_path_six`（6·D_k 的公式），再按 n、k 的奇偶分四种情形 `linarith` |
| `sigma_edge` | Mathlib 的 `IsTree.dist_eq_dist_add_one_of_adj`：相邻两点到任一点的距离恰差 1，再计数 |
| `centroid_branches` | 重心取 σ 的最小点，由 `sigma_edge`，每个分支自动 ≤ n/2。以 c 为根，w 的孩子是离 c 远一步的邻点，w 跨边 pw 的一侧为 `side p w = {x : d(w,x) < d(p,x)}`。核心是 `closer_exists`/`closer_unique`：对 x ≠ w，恰有一个邻点比 w 更靠近 x，唯一性来自 Mathlib 的 `subsingleton_path`。由此得子树分划 `sum_split`：side = {w} ⊔ 各孩子的 side。`build` 以 `#side` 为度量做良基递归，把子树读成 `RTree`。最后由 `build_size`、`build_vals` 两条强归纳，得到值的多重集 = {σ(x) − σ(p)} |

### 第四轮：(Z) 的星部分
| 定理 | 证法 |
|---|---|
| `ineq_Z_star` | n ≥ 28 时 `multB_large` 给出 b ≥ 2n − 4（三种奇偶情形各一次 `nlinarith`），星的两个点值都在 [0, b] 内，那里 g ≤ 0（`g_nonpos_of_le`）。n < 28 用布尔检验 `starCheck 28 = true`，靠 `decide` 由 kernel 计算，约 7 秒，不用 `native_decide`，不引入额外公理 |

### 第五轮：(T)
| 定理 | 证法 |
|---|---|
| `ineq_T` | 记 c = m+1，链的第一个值与星的小值相同，其余 m 个链值 y_i 对比星的 m 个大值 M = 2n−2c−2。**a ≤ s+M：** Σ(y_i−b)⁺ ≥ (Σ(y_i−b))⁺ ≥ m(s+M−b)⁺，因为 Σy_i ≥ mM（`chain_tail_ge`：6(Σ − mM) = 2m(m−1)(m+1) + 3(n−2c−2)m(m−1)）；且 Σmin(y_i,a) ≤ ma。所以星 ≤ 链。**a > s+M：** 星的参数都 < a ≤ b，星 = −Σ参数；c·g(s+n−2) ≥ −c(s+n−2)，差为 m(n−2c−2) ≥ 0。这比 README Round 5b 的"前 p 项和凹性"更短。证明没用到 `0 ≤ a` 和 `0 ≤ s`，为保持陈述不变，只关掉了这个定理的未使用变量提示 |

### 第六轮：(F)
新文件 `TTI/FMerge.lean`（约 790 行，被 Inequalities 导入），`ineq_F` 直接调用其中的 `F_merge`。陈述与云端原稿逐字一致。

**记号：** 链值 `ch n t i = (i+1)(n−2t+i)`（0 下标），`U_w(x) = Σ(w_i − x)⁺`，`L_w(x) = Σ(x − w_i)⁺`。记 a′ = a − s，b′ = b − s，则 g(s+y) = (y−b′)⁺ + (a′−y)⁺ − a，所以 C = U(b′) + L(a′) − t·a（`C_eq`）。偏移 s 不需要单独化归，也不需要假设 0 ≤ a、0 ≤ s（同 (T)，关掉了未使用变量提示）。

**a′ ≤ n（`F_low`）：** 证明 C 本身超可加（`C_super`），由此 C(t) ≥ t·C(1) = 叶子值，FM 就等于 C。两块：
- **引理 R（`tops_le`）：** 对一切 x，U_{t1}(x) + U_{t2}(x) ≤ U_{t1+t2}(x)。取两条短链的分割点 p1、p2，长链取后 t − p1 − p2 项。差值是 M1·p2² + M2·p1² + (K−1)M1M2 + K(p2M1 + p1M2)，其中 K = n−1−2t ≥ 1。这个公式来自本地 `notes/F_partial_proof.md` §2，一个公式同时覆盖云端 `maj_case1/2.py` 的两种情形。
- **引理 L（`lows_le`）：** 对 x ≤ n，L_{t1}(x) + L_{t2}(x) ≤ L_{t1+t2}(x)。两条短链的第二个值不可能都 < x，否则 2n − 4t + 4 < n，与 n ≥ 2t+2 矛盾。不妨设 X2 只有第一项可能 < x，则 X1 与长链前 t1 项逐项比较，第一项多出的 min(2t2, …) 正好吸收 X2 的第一项（`first_terms`）。这把本地笔记的引理 L 从 x ≤ n−2 推广到 x ≤ n，与云端的 (ii-a) 一致。

**a′ > n：** 叶子的 g 值都是 −(s+n−2)，FM(t) = t·g(s+n−2) + E(t)⁺，E(t) = U_t(a′) + U_t(b′) − S_t（`FM_eq_E`），只需 E⁺ 超可加（`EE_pos_super`）。E(0) = E(1) = 0。
- **CL 步（`EE_step`，Round 7）：** E(T) > 0 ⇒ E(T+1) ≥ E(T)。用 U_{T+1}(x) = U_T(x − Φ)（Φ = n−2T−2）和 S_{T+1} − S_T = TΦ − 2T。证书 `cl_cert`：令 k = T−q，μ = q−p，r = p+q−T，E = rΦ − 2T − 1 ≥ 0，则 r·6Q 是 (k, μ, r−1, E) 的非负系数多项式（k ≥ 1 时 31 项；k = 0 时代 μ = M+1，9 项）。n 不能多项式代换，所以用 `linear_combination A1 * hE` 把 r·n 换掉，A1 = 3(2k² + 2kμ + 2kr − 2k + r² − r) 是 6Q 中 n 的系数。`EE_mono` 迭代得到 E(t1) > 0 ⇒ E(t) ≥ E(t1)。
- **定理 (W)（`thmW`，Round 8）：** 2 ≤ t2 ≤ t1，x ≥ n 时 S2·β(x) ≥ β0·U_{X2}(x)，β = U_Y − U_{X1} − U_{X2}，β0 = t1t2(n−2t−2)。按 X2 的分割点 p2 分情形：p2 = t2 用引理 R；2 ≤ p2 < t2 用格子证书 `cell_cert`（218 项）；p2 = 1 再按 e = n−2t−2 分：e ≥ 2 用 `sig_cert`（β0(t2−1) ≥ S2），e = 0 时 β0 = 0，e = 1 用 `first_cert`（17 项）和分段线性论证 `piece`。分割点的界 p2 ≤ p1 ≤ p2 + (t1−t2) 来自 X1_i ≤ X2_i 和 X1_{i+d} − X2_i = d(n−t−1)。
- **CC（`EE_super`）：** 由 (W) 在 a′、b′ 两点相加，再用 E(t2) > 0 即 U2(a′) + U2(b′) > S2，得 β(a′) + β(b′) ≥ β0，即 E(t) ≥ E(t1) + E(t2)。

所有正系数证书都写成"代换成自然数后 `ring_nf; positivity`"，不需要把多项式抄进源码。0 下标下的公式先用 `scratchpad` 里的 sympy 脚本逐条核对过（与云端 `clstep_proof.py`、`Pproof.py` 的系数个数一致）。

### 第七轮：(Z) 的链部分
新文件 `TTI/ZChain.lean`（约 320 行），`ineq_Z_chain` 直接调用其中的 `Z_chain`。**证法是本地新找的，比云端 Round 9 简单得多**：不需要分段二次函数、实数松弛和 `zoo_proof.py`/`zrest_proof.py`/`amgm.py` 的证书。

**化归（`C_eq_ZP`）：** 记 z = h − δ，f(u) = u²（n 奇）或 u(u−1)（n 偶）。链值是 f(m) − f(δ)，δ < m ≤ h，所以 −C(z,0) = ZP(f(δ))，其中
`ZP(w) = Σ_{m ≤ h} (min(a, (f(m) − w)⁺) − (f(m) − w − b)⁺)`。
只需证明对一切整数 w ≥ 0 都有 ZP(w) ≥ 0。三种奇偶情形分别是 a = j(j+1)、b = H²；a = j²、b = (H+1)H；a = j(j+1)、b = H(H−1)，其中 H = h − j。

**对 j 归纳，H 固定（`ZP_nonneg`）：** b 只依赖 H，a = A(j) 依赖 j，h = H + j。
- j = 0：a = 0，且 m ≤ H 时 f(m) ≤ b，每项都是 0（`ZP_base`）。
- j → j+1（`ZP_step`）：新旧之差是 `Σ_{m ≤ h} clamp(f(m) − w − a′, 0, d) + min(a, (f(h+1) − w)⁺) − (f(h+1) − w − b)⁺`，其中 a′ = A(j)，d = A(j+1) − A(j)。
  - 超过 a′ 的 f 值彼此相距至少 d。所以阈值从 0 移到 w 时，这些 clamp 总共至多减少 w。这是一个望远镜求和，逐项不等式 `clamp_tele` 用 `split_ifs <;> omega` 证明。
  - 在 w = 0 处，这些 clamp 之和至少是 f(h+1) − b − a（`sum_clamp_ge`，三种情形各是一个恒等式）。
  - 两者合起来，差 ≥ 0。

动手前先做了数值验证：j 递增的单调性对 H < 22 的全部 w 成立；不等式对任意整数阈值 w（不只是 f(δ)）都成立，n < 120 全部检查过。

### 第八轮：唯一性
新文件 `TTI/PathChar.lean`（图论引理），`eq_D1_D2_path` 及辅助引理在 `TTI/Uniqueness.lean`。**只用到 D₂ 相等**，D₁ 的假设没有用到（为保持陈述不变，关掉了这个定理的未使用变量提示）。

- **路的刻画（`iso_path_of_dist`）：** 连通图里若有两点距离为 n − 1，则同构于路。取最短 walk，它的第 i、j 个顶点距离恰为 |i − j|（`geo_dist`，用三角不等式）。由此 i ↦ getVert i 是单射，因而是双射；相邻当且仅当距离为 1，当且仅当 |i − j| = 1。
- **沿测地线（`geo_bounds`）：** c 是 σ 的最小点，测地线 c = g₀, …, g_L = u。侧边大小 s_i = |side(g_i, g_{i+1})| 严格递减（`side_card_lt`），且 2s₀ ≤ n。σ(u) − σ(c) 望远镜求和为 Σ(n − 2s_i)（`geo_sigma`），因此 φ(u) ≤ (n − 2s₀) + (L−1)(n−L)，且 φ(u) ≥ (n − 2s₀) + 2(L−1)。推论 `phi_le`：φ ≤ h(n−h−1) = phiMax。
- **端点（`geo_side_eq`、`geo_far`）：** 若 s₀ = L，则 side(c, g₁) 恰是 {g₁, …, g_L}（包含这 L 个点且基数相同），其中到 c 距离为 L 的只有 u；侧外的点 y 满足 d(u, y) = d(c, y) + L。
- **n 奇：** D₂ 相等加上 v ≠ c 时 φ(v) ≥ 1，得到两个点 x₁ ≠ x₂，都满足 φ = h²。由界得 L = h、s₀ = h。x₂ 不在 x₁ 的侧里，否则 x₂ = x₁，所以 d(x₁, x₂) = 2h = n − 1。
- **n 偶：** 得到 φ(x₁) = φ(x₂) = h(h−1)，另有 c′ ≠ c 满足 φ(c′) = 0。由下界，c′ 与 c 相邻且侧大小为 h，c′ 也是最小点，两侧各有 h 个点（`side_card_add`）。
  - 每个 x_i 以离它较远的那个中心为根，是长为 h 的测地线的端点（`even_chain`）。
  - 两点同侧则相等（`even_same`）；异侧则距离为 h + (h−1) = n − 1（`even_mixed`）。
- **RTree 版的两条引理：**
  - `vals_le_phiMax`：分支的值 ≤ B(s) = s(n−s−1) ≤ phiMax（`vals_le_B`）。
  - `phiMax_attained`：取到 B(s) 的分支必是链（`tight_chain`）。
  - 主定理没有用到这两条，但都已证明，陈述不变。

纸面证明在 `../cloud-session/`（PROOF.md、README Round 5–9）。证书脚本已在本地复核：装好 sympy 后，`E_sym.py`、`maj_case1.py`、`maj_case2.py`、`clstep_proof.py`、`Pproof.py`、`zoo_proof.py`、`zrest_proof.py` 都打印 verified。

## 公理检查（`lake env lean TTI/Axioms.lean`）
列出的 27 个定理全部只依赖 `propext, Classical.choice, Quot.sound`，没有 `sorryAx`。其中包括 `A_le_path`、`A_eq_path_iff`、`key_lemma`、`Dk_le_path`、`ineq_T`、`ineq_F`、`ineq_Z_chain`、`ineq_Z_star`、`eq_D1_D2_path`、`vals_le_phiMax`、`phiMax_attained`、`iso_path_of_dist`。

## 其他文件
- `TTI/Smoke.lean`：装好 Mathlib 后的冒烟测试，不进主库。
- `TTI/Axioms.lean`：公理检查，不进主库。
- `DRAFT_README.md`：云端草稿原来的说明。
- `last_build.log`：最近一次的编译输出。
