# Erdős Problem #64 — A Zero-`sorry` Lean 4 Library of Reductions and Unconditional Bounds

> [!IMPORTANT]
> **Status (honest summary).** This repository does **not** prove the Erdős–Gyárfás conjecture
> (Erdős Problem #64). What it contains is a fully machine-checked Lean 4 + Mathlib library that
> (i) proves the conjecture is **equivalent** to a sharply restricted *open frontier* statement
> `Erdos64OpenFrontier`, (ii) settles the conjecture **unconditionally** on several explicit graph
> classes (all graphs on `≤ 12` vertices, all bipartite graphs on `≤ 15` vertices, all bipartite
> cubic graphs on `≤ 23` vertices, and wide ranges of high-girth cubic graphs), and (iii) derives a
> large catalogue of structural constraints that any minimal counterexample must satisfy.
> Proving `Erdos64OpenFrontier` (i.e. ruling out every frontier counterexample) remains **open**.

**Conjecture (Erdős–Gyárfás, 1995).** Every finite graph with minimum degree `δ(G) ≥ 3` contains a
cycle whose length is a power of two (`2^k`, `k ≥ 2`). Formalised as `Erdos64Conjecture` in
[`Erdos64Conjecture`](lean/Erdos64/Defs.lean#L42).

## Verification status

| Check | Result |
|---|---|
| Toolchain | Lean `v4.36.0`, Mathlib `v4.36.0` ([lean-toolchain](lean/lean-toolchain), [lakefile.toml](lean/lakefile.toml)) |
| `lake build` | **Build completed successfully (2586 jobs)** |
| `sorry` / custom `axiom` / `native_decide` | **none** (the only grep hits are docstrings mentioning the words) |
| `#print axioms` on every headline theorem | `[propext, Classical.choice, Quot.sound]` (the standard Mathlib axioms) |
| Large integer certificates | checked in the kernel via `decide` / `decide +kernel` (no `native_decide`, no floating point, no `ℝ`) |
| Size | 24,633 lines of Lean in 6 modules · 310 public theorems · 147 private lemmas · 58 public definitions |

### Reproduce

```bash
cd lean
lake exe cache get        # Mathlib binary cache
lake build                # builds all 6 modules (≈2586 jobs)
grep -rnE "^\s*(sorry|axiom )|native_decide" Erdos64/   # only docstring hits
lake env lean --stdin <<'EOF'
import Erdos64.Main
#print axioms Erdos64.erdos64_iff_open_frontier
#print axioms Erdos64.erdos64_open_frontier_second_octave_hashimoto
EOF
```

## Module map

| Module | Lines | Public thms | Private lemmas | Public defs | Content |
|---|---:|---:|---:|---:|---|
| [Defs.lean](lean/Erdos64/Defs.lean) | 116 | 9 | 0 | 5 | Core definitions (`HasCycleOfLength`, `IsPowerOfTwo`, `HasPowerOfTwoCycle`, `MinDegreeAtLeast`, `Erdos64Conjecture`) and basic constructors. |
| [SmallN.lean](lean/Erdos64/SmallN.lean) | 760 | 15 | 0 | 0 | Reiman/cherry `C_4` counting; exact closures for `|V| ≤ 9`. |
| [Lemmas.lean](lean/Erdos64/Lemmas.lean) | 8,419 | 50 | 23 | 9 | Connectivity, edge-minimality, Moore bound, bouquet/bridge-doubling surgeries (bridgelessness, cut-vertex structure), exact closures `|V| ≤ 10, 11, 12`, triangle contraction. |
| [Posa.lean](lean/Erdos64/Posa.lean) | 532 | 17 | 0 | 4 | Pósa rotations and arbitrary-`2^k` path-chord obstructions. |
| [Classes.lean](lean/Erdos64/Classes.lean) | 13,856 | 189 | 124 | 37 | Dyadic intervals, Θ-graphs, cycle space, cycle merging, multi-triangle contraction, Tait colourings, bipartite cubic graphs, BFS-tree chord geometry, `C_5`-overlap rigidity, first- and second-octave Hashimoto spectral sieves. |
| [Main.lean](lean/Erdos64/Main.lean) | 950 | 30 | 0 | 3 | `Erdos64OpenFrontier`, the master reduction / equivalence, and all frontier corollaries. |
| **Total** | **24,633** | **310** | **147** | **58** | |

## 1. The master reduction

[`Erdos64OpenFrontier`](lean/Erdos64/Main.lean#L63) quantifies over every finite graph `H` that is simultaneously

* nonempty, with `13 ≤ |V(H)|`, connected, **bridgeless** ([`IsBridgeless`](lean/Erdos64/Main.lean#L37)),
* satisfies `StrictCutVertexStructure` ([`StrictCutVertexStructure`](lean/Erdos64/Main.lean#L47): every cut vertex has degree 4,
  splits `V \ {c}` into two equal halves, and all its neighbours have degree 3),
* `δ(H) ≥ 3`, `C_4`-free, `min(deg u, deg v) = 3` on every edge, and obeys the Reiman cherry bound
  `Σ deg(v)(deg(v) − 1) ≤ |V|(|V| − 1)`,

and asserts that `H` has a cycle of length `2^k` with `k ≥ 3`.

* [`erdos64_master_reduction`](lean/Erdos64/Main.lean#L78): `Erdos64OpenFrontier → Erdos64Conjecture`.
* [`erdos64_iff_open_frontier`](lean/Erdos64/Main.lean#L156): `Erdos64Conjecture ↔ Erdos64OpenFrontier`.

The proof takes a vertex-minimal counterexample, passes to an edge-minimal spanning subgraph
([`exists_edge_minimal_counterexample`](lean/Erdos64/Lemmas.lean#L177)), and then uses the surgery theorems
[`no_bridge_of_vertex_minimal`](lean/Erdos64/Lemmas.lean#L1627) (bridge doubling), [`symmetric_cut_vertex_exact_structure`](lean/Erdos64/Lemmas.lean#L1696)
(bouquet gluing), [`erdos64_of_card_le_twelve`](lean/Erdos64/Lemmas.lean#L7660) (all `|V| ≤ 12`), [`edge_minimal_min_deg_eq_three`](lean/Erdos64/Lemmas.lean#L409)
and [`c4_free_cherry_bound`](lean/Erdos64/SmallN.lean#L51).

## 2. Unconditional closures (the conjecture holds on these classes)

| Class | Theorem |
|---|---|
| all graphs with `δ ≥ 3`, `|V| ≤ 12` | [`erdos64_of_card_le_twelve`](lean/Erdos64/Lemmas.lean#L7660) (built on [`erdos64_of_card_le_nine`](lean/Erdos64/SmallN.lean#L753), [`erdos64_of_card_le_ten`](lean/Erdos64/Lemmas.lean#L3127), [`erdos64_of_card_le_eleven`](lean/Erdos64/Lemmas.lean#L3575)) |
| `δ ≥ d`, `|V| ≤ d(d − 1)` (forces `C_4`) | [`has_c4_of_high_minDegree`](lean/Erdos64/Lemmas.lean#L230) |
| bipartite, `δ ≥ 3`, `|V| ≤ 15` | [`bipartite_erdos64_of_card_le_fifteen`](lean/Erdos64/Classes.lean#L3722) |
| bipartite **cubic**, `|V| ≤ 23` (no girth hypothesis) | [`bipartite_cubic_le23_has_pow2`](lean/Erdos64/Classes.lean#L9265) |
| cubic, girth `≥ 7`, no `C_8`, `|V| ≤ 31` (forces `C_16`) | [`general_girth7_le31_has_pow2`](lean/Erdos64/Classes.lean#L11572) |
| cubic, girth `≥ 9`, `|V| ≤ 131` (forces `C_16`) | [`general_girth9_le130_has_pow2`](lean/Erdos64/Classes.lean#L9237) |
| bipartite cubic, girth `≥ 10`, `|V| ≤ 263` (forces `C_16`) | [`bipartite_girth10_le262_has_pow2`](lean/Erdos64/Classes.lean#L9283) |
| bipartite cubic, girth `≥ 14`, no `C_16`, `|V| ≤ 772` (forces `C_32`) | [`bipartite_girth14_le772_has_pow2`](lean/Erdos64/Classes.lean#L11631) |
| cubic, girth `≥ 15`, no `C_16`, `|V| ≤ 2148` (forces `C_32`) | [`girth15_le2148_has_pow2`](lean/Erdos64/Classes.lean#L11596), [`girth15_le1677_has_pow2`](lean/Erdos64/Classes.lean#L11619) |
| cubic, **all `r ≥ 5`**, girth `≥ 2^(r−1)−1`, no `C_(2^(r−1))`, `|V| ≤ 2^(2^(r−1)−2r)` (forces `C_(2^r)`, zero `decide`) | [`second_octave_infinite_odd_girth`](lean/Erdos64/Classes.lean#L11892) |
| cubic, girth `≥ 2^(r−1)+1`, `(2^(2^(r−1)+1)+2)·|V| < (2^(2^(r−1))+4)^2` (forces `C_(2^r)`) | [`cubic_girth_hashimoto_pow2_cycle`](lean/Erdos64/Classes.lean#L9161), bipartite version [`bipartite_cubic_girth_hashimoto_pow2_cycle`](lean/Erdos64/Classes.lean#L9200) |
| **non-regular** `δ(G) ≥ 3`, **all `r ≥ 3`**, girth `≥ 2^r − 1`, `|E(G)| < 2^(2^(r−1))` (forces `C_(2^r)`, zero regularity, zero `decide`) | [`nonregular_girth_hermitian_pow2_cycle`](lean/Erdos64/Classes.lean#L12408) |
| any connected graph with BFS tail-layer `+2`- or mod-4 `+4`-detour chain at depth `i` | [`erdos64_of_tail_layer_dichotomy`](lean/Erdos64/Classes.lean#L13541) (from [`bfs_layer_pair_path_lifts_to_cycle`](lean/Erdos64/Classes.lean#L13054), [`erdos64_of_tail_layer_plus2_detours`](lean/Erdos64/Classes.lean#L13328), [`erdos64_of_tail_layer_plus4_detours`](lean/Erdos64/Classes.lean#L13413)) |
| any graph whose cycle lengths contain every even number in `[a, 2a]` | [`hasPowerOfTwoCycle_of_even_cycle_interval`](lean/Erdos64/Classes.lean#L80) |

> [!NOTE]
> The cubic Hashimoto closures apply to **3-regular** graphs, while [`nonregular_girth_hermitian_pow2_cycle`](lean/Erdos64/Classes.lean#L12408)
> removes the regularity assumption completely via the real-symmetric dart operator `H_k = B^k + (B^T)^k`
> (`section HermitianNonRegularTrace`), requiring only `δ(G) ≥ 3`, girth `≥ 2^r − 1`, and `|E(G)| < 2^(2^(r−1))`.
> Ruling out arbitrary-girth, arbitrary-order graphs in `Erdos64OpenFrontier` remains open.

## 3. Spectral method: Hashimoto non-backtracking sieves

**First octave.** With the non-backtracking Chebyshev polynomials `f_k` of a 3-regular graph
([`hashimotoPoly`](lean/Erdos64/Classes.lean#L7626)), the identity
`f_(2^r) + 6 f_(2^(r−1)) + 2^(2^(r−1)+1) + 9 = (f_(2^(r−1)) + 3)^2`
([`hashimoto_complete_square_eq`](lean/Erdos64/Classes.lean#L7696)) gives a trace inequality. When girth `> 2^(r−1)`, every
tailless closed non-backtracking walk of length `2^r` is a simple cycle, so `T_(2^r) = 0` under
`¬C_(2^r)` contradicts the inequality for small `|V|`.

**Second octave `[2g, 3g)`** (`section SecondOctaveHashimotoSieve` in Classes.lean):

1. *Topology-free walk sieve.* For girth `g = 2r − 1` with no `C_(2r)` and no `C_(4r)`, every tailless
   closed NB walk of length `4r` contains a closed sub-walk of length `2r − 1` at an exit shift; after
   it the next vertex is forced (third neighbour) and the remaining `2r` steps admit `≤ 2^r` extensions
   because NB paths of length `r` are unique. Hence `T_(4r) ≤ 4r · 2^r · T_(2r−1)`
   (`T_16 ≤ 256 T_7`, `T_32 ≤ 8192 T_15`). The bipartite girth-14 case splits into a barbell case
   (counted 2-to-1) and a suffix-overlap case, giving `T_32 ≤ 36672 T_14`.
2. *Lukács 2-square certificates.* An integer polynomial `E = 2A^2 + (5f_0 − 2f_2)B^2` in the Hashimoto
   basis, where `5f_0 − 2f_2` evaluates to `2(9I − A_G^2) ⪰ 0`, gives `tr E(A_G) ≥ 2A(3)^2 (+ 2A(−3)^2)`
   by a 3-neighbour Cauchy–Schwarz identity over `ℤ`. Explicit `A_i, B_i` (stored in Classes.lean) are
   checked by `checkLukacsCert` with `decide +kernel`, which yields `γ·T_ℓ < T_L` for `|V| ≤ n_max`.
3. The two inequalities contradict each other, so the target power-of-two cycle must exist.

| `g` | `L` | `ℓ` | `γ` (sieve constant) | class | `n_max` |
|---:|---:|---:|---:|---|---:|
| 7 | 16 | 7 | 288 (≥ 256) | general cubic | 31 |
| 15 | 32 | 15 | 8192 | general cubic | 2148 |
| 14 | 32 | 14 | 36672 | bipartite cubic | 772 |

The frontier wrappers are [`erdos64_open_frontier_hashimoto_high_girth`](lean/Erdos64/Main.lean#L730),
[`erdos64_open_frontier_second_octave_hashimoto`](lean/Erdos64/Main.lean#L779), and
[`erdos64_open_frontier_second_octave_infinite_odd_girth`](lean/Erdos64/Main.lean#L811). For a cubic counterexample these give:
girth `≥ 7 ⇒ |V| ≥ 32`; girth `≥ 9 ⇒ |V| ≥ 132`; bipartite `⇒ |V| ≥ 24`; bipartite with girth `≥ 10 ⇒ |V| ≥ 264`;
bipartite with girth `≥ 14 ⇒ |V| ≥ 773`; girth `≥ 15 ⇒ |V| ≥ 2149`; and for **every `r ≥ 5`**,
girth `≥ 2^(r−1) − 1 ⇒ |V| > 2^(2^(r−1) − 2r)` (proved purely algebraically via the 3-term square
`(H_(2^(r−1)) − u_r H_1 + I)^2` with `u_r = 2^(r−2)·2^(2^(r−2))`, zero `decide` certificates,
beating the cubic Moore bound quadratically for all `r ≥ 6`).

## 4. Structural constraints on a minimal counterexample (frontier corollaries in Main.lean)

| Corollary | Content |
|---|---|
| [`erdos64_open_frontier_longest_cycle`](lean/Erdos64/Main.lean#L163) | longest cycle `L` with `5 ≤ L ≤ |V|`, `L ≠ 2^k` |
| [`erdos64_open_frontier_cyclomatic_bound`](lean/Erdos64/Main.lean#L181) | cycle-space dimension `β ≥ 7`, `|V| + 2 ≤ 2β` |
| [`erdos64_open_frontier_edge_boundary_ge_two`](lean/Erdos64/Main.lean#L194) / [`erdos64_open_frontier_vertex_boundary_ge_two`](lean/Erdos64/Main.lean#L201) | 2-edge-connectivity and vertex-boundary expansion |
| [`erdos64_open_frontier_girth_and_longest_cycle`](lean/Erdos64/Main.lean#L218) | simultaneous shortest and longest cycles, neither a power of two |
| [`erdos64_open_frontier_triangle_contraction`](lean/Erdos64/Main.lean#L242) | contracting a degree-3 triangle keeps `δ ≥ 3` and forbids lengths `2^k`, `2^k−1`, `2^k−2` through the new vertex |
| [`erdos64_open_frontier_multi_triangle_contraction`](lean/Erdos64/Main.lean#L284) | simultaneous contraction of disjoint triangles; no `2^k` in `[L + r, L + 2r]` |
| [`erdos64_open_frontier_no_double_total_triangle_cover`](lean/Erdos64/Main.lean#L306) | no two successive total triangle covers |
| [`erdos64_open_frontier_maximal_triangle_core`](lean/Erdos64/Main.lean#L334) | maximal triangle core: degree splits, exact `C_3`/`C_4` hit counts, octave-bridging exclusion |
| [`erdos64_open_frontier_tait_two_factors`](lean/Erdos64/Main.lean#L398) | every Tait 2-factor cycle (also after Kempe swaps) has half-length `≥ 3` and `≠ 2^r` |
| [`erdos64_open_frontier_bipartite_case`](lean/Erdos64/Main.lean#L427) | bipartite: girth `≥ 6`, both parts `≥ 8`, `|V| ≥ 16`, cubic cut-mod-3 balance |
| [`erdos64_open_frontier_bfs_fundamental_cycles`](lean/Erdos64/Main.lean#L476) | BFS fundamental-cycle and two-chord symmetric-difference obstructions; cubic `|V| + 2 ≤ 3·2^D` |
| [`erdos64_open_frontier_three_chord_tree_overlap`](lean/Erdos64/Main.lean#L520) | a tree edge carried by three chords; six forced non-power-of-two cycles |
| [`erdos64_open_frontier_ancestor_spine`](lean/Erdos64/Main.lean#L567) | ancestor-spine ordering of the three LCAs and shared-spine bounds |
| [`erdos64_open_frontier_root_branch_cut`](lean/Erdos64/Main.lean#L630) | large root branch `|V| − 1 ≤ 3|Subtree(x)|` and exact shared-length identity |
| [`erdos64_open_frontier_c5_overlap_le_two`](lean/Erdos64/Main.lean#L693) | overlapping 5-cycles form a unique `Θ(2,3,3)`; clusters have size `≤ 2` |
| [`erdos64_open_frontier_hashimoto_high_girth`](lean/Erdos64/Main.lean#L730) | first-octave spectral order bounds (§3) |
| [`erdos64_open_frontier_second_octave_hashimoto`](lean/Erdos64/Main.lean#L779) | second-octave spectral order bounds (§3) |
| [`erdos64_open_frontier_second_octave_infinite_odd_girth`](lean/Erdos64/Main.lean#L811) | closed-form infinite second-octave family (`∀ r ≥ 5`, `|V| > 2^(2^(r−1)−2r)`, zero `decide`) |
| [`erdos64_open_frontier_nonregular_hermitian_girth`](lean/Erdos64/Main.lean#L830) | **non-regular** `δ ≥ 3` dart-Hashimoto bound (`∀ r ≥ 3`, girth `≥ 2^r−1 ⇒ |E| ≥ 2^(2^(r−1))`, zero `decide`) |
| [`erdos64_open_frontier_average_degree_lt`](lean/Erdos64/Main.lean#L848) | universal sharp average-degree ceiling `2|E(H)| < 6|W|` (all `|W|`, all girths) |
| [`erdos64_open_frontier_tail_layer_dichotomy`](lean/Erdos64/Main.lean#L912) | BFS tail-layer `+2`/`+4`-detour dichotomy exclusion (also [`erdos64_open_frontier_no_bfs_layer_dyadic_path_interval`](lean/Erdos64/Main.lean#L859), [`erdos64_open_frontier_no_tail_layer_dyadic_path_interval`](lean/Erdos64/Main.lean#L872), [`erdos64_open_frontier_no_tail_layer_plus2_detours`](lean/Erdos64/Main.lean#L885), [`erdos64_open_frontier_no_tail_layer_plus4_detours`](lean/Erdos64/Main.lean#L899)) |
| [`erdos64_open_frontier_longest_path_bounds`](lean/Erdos64/Main.lean#L931) | longest simple path `|p| ≥ 6` (`|p| ≥ 9` if girth `≥ 5`) and endpoint `2^k`-chord index exclusions |

## 5. Complete catalogue of public declarations

This list is generated mechanically from the sources (`scratch/gen_docs.py`); private helper lemmas
are not listed. Descriptions are the first sentence of each docstring.

### Defs.lean

| Line | Kind | Name | Description |
|---:|---|---|---|
| [23](lean/Erdos64/Defs.lean#L23) | def | `HasCycleOfLength` | A simple graph `G` has a cycle of length `len` if there is a closed walk `p : G.Walk v v` satisfying Mathlib's `Walk.IsCycle` with `p.length = len`. |
| [27](lean/Erdos64/Defs.lean#L27) | def | `IsPowerOfTwo` | `len` is a power of two of exponent at least 2 (i.e., 4, 8, 16, 32, ...). |
| [31](lean/Erdos64/Defs.lean#L31) | def | `HasPowerOfTwoCycle` | `G` contains a cycle of length $2^k$ for some $k \ge 2$. |
| [35](lean/Erdos64/Defs.lean#L35) | def | `MinDegreeAtLeast` | Every vertex of a finite graph `G` has degree at least `d`. |
| [42](lean/Erdos64/Defs.lean#L42) | def | `Erdos64Conjecture` | Erdős Problem #64 (Erdős–Gyárfás Conjecture) |
| [47](lean/Erdos64/Defs.lean#L47) | theorem | `isPowerOfTwo_four` | `4` is a power of two with exponent `2 ≥ 2`. |
| [51](lean/Erdos64/Defs.lean#L51) | theorem | `isPowerOfTwo_eight` | `8` is a power of two with exponent `3 ≥ 2`. |
| [55](lean/Erdos64/Defs.lean#L55) | theorem | `isPowerOfTwo_sixteen` | `16` is a power of two with exponent `4 ≥ 2`. |
| [59](lean/Erdos64/Defs.lean#L59) | theorem | `hasPowerOfTwoCycle_of_c4` | If `G` contains a 4-cycle, then `G` satisfies the conclusion of Erdős #64. |
| [64](lean/Erdos64/Defs.lean#L64) | theorem | `hasPowerOfTwoCycle_of_c8` | If `G` contains an 8-cycle, then `G` satisfies the conclusion of Erdős #64. |
| [70](lean/Erdos64/Defs.lean#L70) | theorem | `hasCycleOfLength_four_of_vertices` | Explicit 4-cycle constructor: four pairwise distinct vertices `a, b, c, d` forming edges `a ~ b ~ c ~ d ~ a` yield a `Walk.IsCycle` of length 4. |
| [96](lean/Erdos64/Defs.lean#L96) | theorem | `hasCycleOfLength_four_of_two_common_neighbors` | Two distinct vertices `u ≠ v` with two distinct common neighbors `w₁ ≠ w₂` form a 4-cycle in `G`. |
| [104](lean/Erdos64/Defs.lean#L104) | theorem | `hasCycleOfLength_mono` | Monotonicity of `HasCycleOfLength` under subgraph inclusion `H ≤ G`. |
| [111](lean/Erdos64/Defs.lean#L111) | theorem | `hasPowerOfTwoCycle_mono` | Monotonicity of `HasPowerOfTwoCycle` under subgraph inclusion `H ≤ G`. |

### SmallN.lean

| Line | Kind | Name | Description |
|---:|---|---|---|
| [23](lean/Erdos64/SmallN.lean#L23) | theorem | `card_ge_four_of_minDegree_three` | Any nonempty finite graph with minimum degree at least 3 has at least 4 vertices. |
| [32](lean/Erdos64/SmallN.lean#L32) | theorem | `erdos64_of_card_le_three` | Vacuous case: Erdős #64 holds for all graphs with `\|V\| ≤ 3`. |
| [39](lean/Erdos64/SmallN.lean#L39) | theorem | `c4_free_common_neighbors_le_one` | If `G` has no 4-cycle, then any two distinct vertices have at most 1 common neighbor. |
| [51](lean/Erdos64/SmallN.lean#L51) | theorem | `c4_free_cherry_bound` | Reiman / Cherry-Counting Bound |
| [134](lean/Erdos64/SmallN.lean#L134) | theorem | `card_ge_seven_of_c4_free_minDegree_three` | Every `C_4`-free finite nonempty graph with `δ(G) ≥ 3` has at least 7 vertices. |
| [155](lean/Erdos64/SmallN.lean#L155) | theorem | `erdos64_of_card_le_six` | Exact Proof for `\|V\| ≤ 6` |
| [165](lean/Erdos64/SmallN.lean#L165) | theorem | `has_c4_of_card_eq_seven` | Exact Proof for `\|V\| = 7` (Cherry Counting + Handshaking Lemma) |
| [205](lean/Erdos64/SmallN.lean#L205) | theorem | `erdos64_of_card_le_seven` | Exact Proof for `\|V\| ≤ 7` |
| [213](lean/Erdos64/SmallN.lean#L213) | theorem | `regular3_of_c4_free_card_eight` | Any `C_4`-free graph on 8 vertices with `δ(G) ≥ 3` must be 3-regular. |
| [297](lean/Erdos64/SmallN.lean#L297) | theorem | `exists_triangle_of_regular3_c4_free_card_eight` | In a 3-regular `C_4`-free graph on 8 vertices, every vertex's neighborhood contains at least one edge (i.e |
| [363](lean/Erdos64/SmallN.lean#L363) | theorem | `has_c4_of_card_eq_eight` | Exact Proof for `\|V\| = 8` (Cherry Counting + Handshaking + Triangle Partition) |
| [491](lean/Erdos64/SmallN.lean#L491) | theorem | `erdos64_of_card_le_eight` | Exact Proof for `\|V\| ≤ 8` |
| [500](lean/Erdos64/SmallN.lean#L500) | theorem | `has_c4_of_subset_card_four_minDegree_two` | Helper lemma: any 4-vertex subset `R` in which every vertex has at least 2 neighbors inside `R` contains a 4-cycle. |
| [634](lean/Erdos64/SmallN.lean#L634) | theorem | `has_c4_of_card_eq_nine` | Exact Proof for `\|V\| = 9` (Handshaking + Neighborhood Expansion) |
| [753](lean/Erdos64/SmallN.lean#L753) | theorem | `erdos64_of_card_le_nine` | Exact Proof for `\|V\| ≤ 9` |

### Lemmas.lean

| Line | Kind | Name | Description |
|---:|---|---|---|
| [41](lean/Erdos64/Lemmas.lean#L41) | theorem | `hasCycleOfLength_of_induce` | Lifting a cycle from an induced subgraph `G.induce S` back to `G`. |
| [51](lean/Erdos64/Lemmas.lean#L51) | theorem | `hasPowerOfTwoCycle_of_induce` | Lifting a power-of-two cycle from an induced subgraph `G.induce S` back to `G`. |
| [60](lean/Erdos64/Lemmas.lean#L60) | theorem | `component_induce_degree_eq` | Connected Component Degree Preservation |
| [83](lean/Erdos64/Lemmas.lean#L83) | theorem | `component_induce_connected` | The induced subgraph on the connected component of `v₀` is connected. |
| [98](lean/Erdos64/Lemmas.lean#L98) | theorem | `erdos64_of_connected` | Connected Component Reduction |
| [121](lean/Erdos64/Lemmas.lean#L121) | theorem | `minDegree_three_delete_edge_of_deg_ge_four` | Deleting a single edge between two vertices of degree ≥ 4 preserves `MinDegreeAtLeast · 3`. |
| [177](lean/Erdos64/Lemmas.lean#L177) | theorem | `exists_edge_minimal_counterexample` | Edge-Minimal Counterexample Lemma |
| [230](lean/Erdos64/Lemmas.lean#L230) | theorem | `has_c4_of_high_minDegree` | High Minimum-Degree `C_4` Forcing Theorem |
| [251](lean/Erdos64/Lemmas.lean#L251) | theorem | `erdos64_of_high_minDegree` | Corollary: any finite nonempty graph with `MinDegreeAtLeast G d` and `\|V\| ≤ d * (d - 1)` satisfies Erdős #64. |
| [267](lean/Erdos64/Lemmas.lean#L267) | theorem | `longest_path_start_neighbors_on_path` | Longest-Path Endpoint Lemma |
| [280](lean/Erdos64/Lemmas.lean#L280) | theorem | `longest_path_end_neighbors_on_path` | Symmetric statement for the end vertex `v` of a maximum-length simple path. |
| [294](lean/Erdos64/Lemmas.lean#L294) | theorem | `exists_longest_path` | Every finite nonempty graph contains a simple path of maximum length. |
| [321](lean/Erdos64/Lemmas.lean#L321) | theorem | `hasCycleOfLength_eight_of_vertices` | Explicit 8-Cycle Constructor |
| [356](lean/Erdos64/Lemmas.lean#L356) | theorem | `hasPowerOfTwoCycle_of_two_paths_len4` | Theta-Graph Length-4 Lemma |
| [368](lean/Erdos64/Lemmas.lean#L368) | theorem | `has_c4_of_c6_with_antipodal_chord` | Chordal `C_6` Lemma |
| [379](lean/Erdos64/Lemmas.lean#L379) | theorem | `has_c4_and_c8_of_c10_with_chord3` | Chordal `C_10` Lemma |
| [409](lean/Erdos64/Lemmas.lean#L409) | theorem | `edge_minimal_min_deg_eq_three` | Explicit `min (H.degree u) (H.degree v) = 3` corollary of edge-minimality. |
| [422](lean/Erdos64/Lemmas.lean#L422) | theorem | `moore_bound_girth5` | Moore Bound for Girth ≥ 5 |
| [500](lean/Erdos64/Lemmas.lean#L500) | theorem | `has_c8_of_girth5_card_eq_ten` | Exact Girth-≥ 5 Theorem on `\|V\| = 10` (Petersen 8-Cycle Theorem) |
| [704](lean/Erdos64/Lemmas.lean#L704) | theorem | `erdos64_triangleFree_of_card_le_ten` | Girth-≥ 5 Erdős #64 Theorem for `\|V\| ≤ 10` |
| [719](lean/Erdos64/Lemmas.lean#L719) | theorem | `cut_vertex_side_degree_le_two` | Cut-Vertex Degree-Split Bound for Vertex-Minimal Counterexamples |
| [804](lean/Erdos64/Lemmas.lean#L804) | theorem | `cut_vertex_degree_le_four_of_vertex_minimal` | Cut-Vertex Degree Ceiling |
| [844](lean/Erdos64/Lemmas.lean#L844) | abbrev | `BouquetVert` | Vertex type of the `k`-fold bouquet (wedge sum) of `W` glued at a port vertex `c : W`: `none` represents the shared port `c`, and `some (i, ⟨w, hw⟩)`  |
| [848](lean/Erdos64/Lemmas.lean#L848) | def | `bouquetProj` | Projection from `BouquetVert W c k` back to `W`. |
| [854](lean/Erdos64/Lemmas.lean#L854) | def | `bouquetAdj` | Adjacency relation of the `k`-fold bouquet of `B` glued at `c`: copies only meet at `none`, and each copy is isomorphic to `B`. |
| [874](lean/Erdos64/Lemmas.lean#L874) | def | `bouquetGraph` | The `k`-fold bouquet graph `bouquetGraph B c k` obtained by gluing `k` disjoint copies of `B` at the single port vertex `c`. |
| [896](lean/Erdos64/Lemmas.lean#L896) | def | `bouquetHom` | The projection `bouquetProj` is a graph homomorphism from `bouquetGraph B c k` to `B`. |
| [908](lean/Erdos64/Lemmas.lean#L908) | theorem | `bouquetGraph_degree_none` | Degree of the shared port vertex `none` in `bouquetGraph B c k` is `k * B.degree c`. |
| [950](lean/Erdos64/Lemmas.lean#L950) | theorem | `bouquetGraph_degree_some` | Degree of any non-port vertex `some (i, w)` in `bouquetGraph B c k` equals `B.degree w.1`. |
| [986](lean/Erdos64/Lemmas.lean#L986) | theorem | `bouquet_walk_same_copy` | Any walk in `bouquetGraph B c k` that does not visit `none` stays entirely inside a single copy `i : Fin k`. |
| [1022](lean/Erdos64/Lemmas.lean#L1022) | theorem | `hasCycleOfLength_of_bouquetGraph` | No-New-Cycles Theorem for `bouquetGraph B c k` |
| [1141](lean/Erdos64/Lemmas.lean#L1141) | theorem | `bouquetGraph_no_pow2_cycle` | Power-of-two cycle transfer for `bouquetGraph B c k`: if `B` has no power-of-two cycle, then `bouquetGraph B c k` also has no power-of-two cycle! |
| [1151](lean/Erdos64/Lemmas.lean#L1151) | theorem | `one_port_block_has_pow2_cycle_of_erdos64` | 1-Port Leaf-Block Reduction (`Bouquet3`) |
| [1174](lean/Erdos64/Lemmas.lean#L1174) | theorem | `cut_vertex_smaller_side_degree_le_one` | Asymmetric 2-Edge Cut Elimination (`Wedge2`) |
| [1272](lean/Erdos64/Lemmas.lean#L1272) | def | `bridgeDoubleAdj` | Adjacency of `bridgeDoubleGraph A u`: two disjoint copies `Fin 2 × W` of `A` joined by a single bridge edge between `(0, u)` and `(1, u)`. |
| [1283](lean/Erdos64/Lemmas.lean#L1283) | def | `bridgeDoubleGraph` | The bridge-doubled graph on `Fin 2 × W`: two disjoint copies of `A` joined by a single bridge edge `(0, u) ~ (1, u)`. |
| [1300](lean/Erdos64/Lemmas.lean#L1300) | theorem | `bridgeDoubleGraph_degree_port` | Degree of `(i, u)` in `bridgeDoubleGraph A u` is `A.degree u + 1`. |
| [1326](lean/Erdos64/Lemmas.lean#L1326) | theorem | `bridgeDoubleGraph_degree_nonport` | Degree of `(i, w)` for `w ≠ u` in `bridgeDoubleGraph A u` equals `A.degree w`. |
| [1347](lean/Erdos64/Lemmas.lean#L1347) | theorem | `hasCycleOfLength_of_bridgeDoubleGraph` | No-New-Cycles Theorem for `bridgeDoubleGraph A u` |
| [1508](lean/Erdos64/Lemmas.lean#L1508) | theorem | `bridgeDoubleGraph_no_pow2_cycle` | Power-of-two cycle transfer for `bridgeDoubleGraph A u`. |
| [1519](lean/Erdos64/Lemmas.lean#L1519) | theorem | `no_asymmetric_cut_vertex_of_vertex_minimal` | No Asymmetric Cut-Vertex Theorem |
| [1627](lean/Erdos64/Lemmas.lean#L1627) | theorem | `no_bridge_of_vertex_minimal` | Bridgelessness Theorem |
| [1696](lean/Erdos64/Lemmas.lean#L1696) | theorem | `symmetric_cut_vertex_exact_structure` | Exact Structure of Any Cut-Vertex in a Vertex- & Edge-Minimal Counterexample |
| [1866](lean/Erdos64/Lemmas.lean#L1866) | theorem | `no_cut_vertex_of_even_card_vertex_minimal` | Full 2-Connectedness for Even-Order Vertex-Minimal Counterexamples |
| [1902](lean/Erdos64/Lemmas.lean#L1902) | theorem | `no_cut_vertex_of_cubic_vertex_minimal` | Full 2-Connectedness for Cubic (3-Regular) Vertex-Minimal Counterexamples |
| [3127](lean/Erdos64/Lemmas.lean#L3127) | theorem | `erdos64_of_card_le_ten` | Unconditional `\|V\| ≤ 10` Erdős #64 Theorem |
| [3166](lean/Erdos64/Lemmas.lean#L3166) | theorem | `not_triangleFree_c4Free_card_eq_eleven` | Triangle-Free + `C_4`-Free Degree Bound |
| [3575](lean/Erdos64/Lemmas.lean#L3575) | theorem | `erdos64_of_card_le_eleven` | Unconditional `\|V\| ≤ 11` Erdős #64 Theorem |
| [4055](lean/Erdos64/Lemmas.lean#L4055) | abbrev | `ContractTriV` | Vertex type obtained by contracting a triangle `{x, y, z}` to a single vertex `none`. |
| [4060](lean/Erdos64/Lemmas.lean#L4060) | def | `contractTriangle` | Triangle Contraction Graph `H / T` |
| [4087](lean/Erdos64/Lemmas.lean#L4087) | theorem | `card_contractTriV` | Exact Order Reduction (`\|V(H/T)\| = \|V\| - 2`) |
| [4123](lean/Erdos64/Lemmas.lean#L4123) | theorem | `contractTriangle_degree_none` | Contracted Vertex Degree Preservation (`deg_{H/T}(v_T) = 3`) |
| [4216](lean/Erdos64/Lemmas.lean#L4216) | theorem | `contractTriangle_degree_some` | External Vertex Degree Preservation (`deg_{H/T}(some w) = deg_H(w)`) |
| [4289](lean/Erdos64/Lemmas.lean#L4289) | theorem | `contractTriangle_minDegree_three` | Cubic & Minimum-Degree Preservation under Triangle Contraction |
| [4336](lean/Erdos64/Lemmas.lean#L4336) | theorem | `hasCycleOfLength_of_contractTriangle_avoiding_none` | Exact Cycle Lifting (Avoiding `v_T`) |
| [4470](lean/Erdos64/Lemmas.lean#L4470) | theorem | `hasCycleOfLength_of_contractTriangle_through_none` | Exact Cycle Lifting (Passing Through `v_T`) |
| [4614](lean/Erdos64/Lemmas.lean#L4614) | theorem | `hasCycleOfLength_lift_of_contractTriangle` | Unified Triangle-Contraction Cycle-Lifting Theorem |
| [4635](lean/Erdos64/Lemmas.lean#L4635) | theorem | `contractTriangle_no_pred_pow2_through_none` | Contracted-Triangle Power-of-Two Obstruction |
| [7660](lean/Erdos64/Lemmas.lean#L7660) | theorem | `erdos64_of_card_le_twelve` | Unconditional `\|V\| ≤ 12` Erdős #64 Theorem |

### Posa.lean

| Line | Kind | Name | Description |
|---:|---|---|---|
| [33](lean/Erdos64/Posa.lean#L33) | def | `IsSimplePath` | A list-based simple path in `G`: nonempty, pairwise distinct vertices, with consecutive vertices adjacent in `G`. |
| [37](lean/Erdos64/Posa.lean#L37) | theorem | `isChain_reverse_of_symm` | Reversing a chain in an undirected (symmetric) graph preserves `List.IsChain G.Adj`. |
| [63](lean/Erdos64/Posa.lean#L63) | theorem | `posa_rotation` | Pósa Rotation Theorem |
| [93](lean/Erdos64/Posa.lean#L93) | theorem | `longest_simplePath_neighbors_on_path` | Longest Simple-Path Endpoint Confinement |
| [109](lean/Erdos64/Posa.lean#L109) | theorem | `posa_rotation_max_neighbors_on_path` | Pósa Rotation Preserves Maximality |
| [128](lean/Erdos64/Posa.lean#L128) | theorem | `c4_free_path_no_index_three` | `C_4`-Free Path Chord Obstruction (Index 3) |
| [150](lean/Erdos64/Posa.lean#L150) | theorem | `c4_free_path_no_gap_two` | `C_4`-Free Path Chord Obstruction (Gap 2) |
| [174](lean/Erdos64/Posa.lean#L174) | theorem | `c8_free_path_no_index_seven` | `C_8`-Free Path Chord Obstruction (Index 7) |
| [205](lean/Erdos64/Posa.lean#L205) | theorem | `c8_free_path_no_gap_six` | `C_8`-Free Path Chord Obstruction (Gap 6) |
| [241](lean/Erdos64/Posa.lean#L241) | theorem | `walk_of_isChain` | Convert any nonempty `IsChain G.Adj` list `a :: l` into a `G.Walk` from `a` to `(a :: l).getLast _` with exact support `a :: l` and exact length `l.le |
| [260](lean/Erdos64/Posa.lean#L260) | theorem | `hasCycleOfLength_of_simplePath_chord` | General Simple-Path Chord Cycle Theorem (Arbitrary Length `≥ 3`) |
| [302](lean/Erdos64/Posa.lean#L302) | theorem | `pow2_free_path_no_prefix_chord` | Arbitrary-`2^k` Prefix Chord Obstruction |
| [355](lean/Erdos64/Posa.lean#L355) | theorem | `pow2_free_path_no_gap` | Arbitrary-`2^k` Gap Chord Obstruction |
| [385](lean/Erdos64/Posa.lean#L385) | theorem | `longest_simplePath_length_ge_minDegree` | Longest-Path Minimum Length Theorem |
| [415](lean/Erdos64/Posa.lean#L415) | def | `PosaStep` | Single-step Pósa rotation relation between two lists `p` and `q` in `G`. |
| [420](lean/Erdos64/Posa.lean#L420) | def | `PosaEquiv` | Multi-step Pósa rotation equivalence (reflexive-transitive closure of `PosaStep G`). |
| [426](lean/Erdos64/Posa.lean#L426) | theorem | `posaEquiv_preserves` | Pósa Orbit Invariance Theorem |
| [439](lean/Erdos64/Posa.lean#L439) | def | `PosaReachableEndpoints` | The set of all start vertices reachable from a simple path `p` via finite sequences of Pósa rotations. |
| [450](lean/Erdos64/Posa.lean#L450) | theorem | `posa_endpoint_set_closure` | Pósa Reachable-Endpoint Closure Theorem |
| [470](lean/Erdos64/Posa.lean#L470) | theorem | `exists_longest_simplePath` | Every finite nonempty graph contains a maximum-length list-based simple path `IsSimplePath`. |
| [490](lean/Erdos64/Posa.lean#L490) | theorem | `posa_neighbor_yields_adjacent_endpoint` | Pósa Predecessor-Endpoint Lemma |

### Classes.lean

| Line | Kind | Name | Description |
|---:|---|---|---|
| [37](lean/Erdos64/Classes.lean#L37) | theorem | `exists_pow2_in_dyadic_interval` | Dyadic Pigeonhole Theorem |
| [67](lean/Erdos64/Classes.lean#L67) | theorem | `four_dvd_two_pow` | Every power `2 ^ k` with `k ≥ 2` is divisible by 4 (and hence even). |
| [73](lean/Erdos64/Classes.lean#L73) | theorem | `even_two_pow` | Every power `2 ^ k` with `k ≥ 2` is even. |
| [80](lean/Erdos64/Classes.lean#L80) | theorem | `hasPowerOfTwoCycle_of_even_cycle_interval` | Even-Cycle Dyadic Interval Theorem |
| [90](lean/Erdos64/Classes.lean#L90) | theorem | `hasPowerOfTwoCycle_of_mult4_cycle_interval` | Multiple-of-4 Dyadic Interval Theorem |
| [100](lean/Erdos64/Classes.lean#L100) | theorem | `hasPowerOfTwoCycle_of_even_pancyclic` | Even-Pancyclic Graph Theorem |
| [109](lean/Erdos64/Classes.lean#L109) | theorem | `hasPowerOfTwoCycle_of_clique_four` | `K_4`-Containing Graph Theorem |
| [119](lean/Erdos64/Classes.lean#L119) | theorem | `hasPowerOfTwoCycle_of_K22` | `K_{2,2}`-Containing Graph Theorem |
| [129](lean/Erdos64/Classes.lean#L129) | theorem | `hasPowerOfTwoCycle_of_hamiltonian_pow2` | Hamiltonian Power-of-Two Graph Theorem |
| [165](lean/Erdos64/Classes.lean#L165) | theorem | `hasCycleOfLength_of_two_internally_disjoint_paths` | Two Internally-Disjoint Simple Paths Form a Cycle |
| [271](lean/Erdos64/Classes.lean#L271) | theorem | `theta_graph_three_cycles` | $\Theta$-Graph Three-Cycle Theorem |
| [293](lean/Erdos64/Classes.lean#L293) | theorem | `theta_graph_has_even_cycle` | $\Theta$-Graph Even-Cycle Theorem |
| [322](lean/Erdos64/Classes.lean#L322) | theorem | `theta_graph_pow2_obstruction` | $\Theta$-Graph Power-of-Two Obstruction |
| [350](lean/Erdos64/Classes.lean#L350) | theorem | `cycle_with_chord_three_cycles` | Chordal-Cycle Three-Cycle Theorem |
| [376](lean/Erdos64/Classes.lean#L376) | theorem | `cycle_plus_ear_two_cycles` | Cycle-Plus-Ear Theorem |
| [409](lean/Erdos64/Classes.lean#L409) | theorem | `hasPowerOfTwoCycle_of_two_step_ears` | Ear-Chain +2-Detour Dyadic Theorem |
| [425](lean/Erdos64/Classes.lean#L425) | theorem | `longest_cycle_ear_maximality` | Longest-Cycle Ear-Maximality Theorem |
| [453](lean/Erdos64/Classes.lean#L453) | theorem | `hasCycleOfLength_le_card` | Every simple cycle in a finite graph `G` has length at most `Fintype.card V`. |
| [473](lean/Erdos64/Classes.lean#L473) | theorem | `exists_cycle_ge_minDegree_plus_one` | Dirac's Minimum-Degree Cycle Theorem |
| [569](lean/Erdos64/Classes.lean#L569) | theorem | `exists_longest_cycle_of_minDegree` | Existence of a Maximum-Length Simple Cycle |
| [599](lean/Erdos64/Classes.lean#L599) | theorem | `two_mul_card_edges_ge_of_minDegree` | Handshaking Edge Lower Bound |
| [611](lean/Erdos64/Classes.lean#L611) | def | `cyclomaticNumber` | The **cyclomatic number** (first Betti number / `𝔽₂`-cycle-space dimension for connected graphs): `β(G) = \|E(G)\| + 1 - \|V\|`. |
| [618](lean/Erdos64/Classes.lean#L618) | theorem | `cyclomaticNumber_ge_of_minDegree_three` | Cycle-Space Dimension Bound for `δ(G) ≥ 3` |
| [627](lean/Erdos64/Classes.lean#L627) | def | `IsEvenSubgraph` | A subgraph `F ≤ G` is an **even (Eulerian) subgraph** (`F ∈ Z₁(G; 𝔽₂)`) if every vertex has even degree in `F`. |
| [632](lean/Erdos64/Classes.lean#L632) | def | `symmDiffGraph` | Symmetric difference (`𝔽₂`-addition) of two simple graphs `F₁` and `F₂`. |
| [651](lean/Erdos64/Classes.lean#L651) | theorem | `symmDiffGraph_degree_add` | Exact `𝔽₂`-Degree Identity under Symmetric Difference |
| [681](lean/Erdos64/Classes.lean#L681) | theorem | `isEvenSubgraph_symmDiff` | `𝔽₂`-Cycle-Space Closure Theorem |
| [699](lean/Erdos64/Classes.lean#L699) | theorem | `symmDiffGraph_edgeFinset_card` | Exact `𝔽₂`-Edge-Count Identity |
| [723](lean/Erdos64/Classes.lean#L723) | theorem | `nonempty_even_subgraph_has_cycle` | Every Nonempty Even Subgraph Contains a Simple Cycle |
| [773](lean/Erdos64/Classes.lean#L773) | theorem | `exists_crossing_edge_of_connected` | In any connected graph `G`, every nonempty proper vertex subset `U` has at least one crossing edge to its complement `Uᶜ`. |
| [797](lean/Erdos64/Classes.lean#L797) | theorem | `bridgeless_edge_boundary_ge_two` | 2-Edge-Connectivity / Edge-Boundary Expansion Theorem |
| [827](lean/Erdos64/Classes.lean#L827) | def | `extVertexBoundary` | The external vertex boundary `N_ext(U) = {b ∈ Uᶜ \| ∃ a ∈ U, G.Adj a b}`. |
| [837](lean/Erdos64/Classes.lean#L837) | theorem | `vertex_boundary_ge_two_of_cut_bisection` | Vertex-Boundary Expansion Theorem under Cut-Vertex Bisection |
| [887](lean/Erdos64/Classes.lean#L887) | theorem | `hasPowerOfTwoCycle_of_adjustable_connector` | Adjustable-Length Path Connector Theorem |
| [908](lean/Erdos64/Classes.lean#L908) | theorem | `c4_free_two_step_switch_base_ge_two` | `C_4`-Free `+2`-Switch Base-Length Obstruction |
| [932](lean/Erdos64/Classes.lean#L932) | theorem | `isSimplePath_glue` | Simple-Path Gluing Lemma |
| [962](lean/Erdos64/Classes.lean#L962) | theorem | `merge_two_arcs_via_bridge_pair` | Arc-Pair Bridge Merging Lemma |
| [1029](lean/Erdos64/Classes.lean#L1029) | theorem | `merge_two_disjoint_cycles_four_lengths` | Two-Cycle Bridge-Pair Merging Theorem |
| [1075](lean/Erdos64/Classes.lean#L1075) | theorem | `merge_two_disjoint_cycles_via_matching_edges` | 2-Factor Matching-Edge Merging Theorem |
| [1115](lean/Erdos64/Classes.lean#L1115) | theorem | `merge_two_pentagons_has_pow2_cycle` | Double-Pentagon Unconditional Erdős #64 Theorem |
| [1153](lean/Erdos64/Classes.lean#L1153) | theorem | `merge_triangle_heptagon_has_pow2_cycle` | Triangle-Heptagon Unconditional Erdős #64 Theorem |
| [1190](lean/Erdos64/Classes.lean#L1190) | theorem | `merge_two_triangles_has_c4` | Double-Triangle Unconditional `C_4` Theorem |
| [1218](lean/Erdos64/Classes.lean#L1218) | theorem | `isSimplePath_reverse_endpoints` | Simple-Path Endpoint Reversal |
| [1241](lean/Erdos64/Classes.lean#L1241) | theorem | `merge_two_disjoint_cycles_three_matching_edges` | Three-Crossing-Edge 12-Cycle Merging Theorem |
| [1354](lean/Erdos64/Classes.lean#L1354) | theorem | `merge_three_edges_forced_pairs_has_pow2_cycle` | Unconditional 3-Crossing-Edge Forced-Pairs Theorem |
| [1404](lean/Erdos64/Classes.lean#L1404) | theorem | `cycle_symmDiff_single_path_length` | Single-Path-Intersection Cycle Merging Theorem |
| [1440](lean/Erdos64/Classes.lean#L1440) | theorem | `exists_shortest_cycle_of_minDegree` | Existence of a Shortest Simple Cycle / Girth |
| [1470](lean/Erdos64/Classes.lean#L1470) | theorem | `girth_cycle_is_chordless` | Shortest-Cycle (Girth) Chordlessness Theorem |
| [1487](lean/Erdos64/Classes.lean#L1487) | theorem | `girth_cycle_ear_minimality` | Shortest-Cycle Ear-Minimality Theorem (Exact Dual of `longest_cycle_ear_maximality`) |
| [1514](lean/Erdos64/Classes.lean#L1514) | theorem | `girth_ge_five_no_common_external_neighbor` | Girth `≥ 5` Disjoint External-Leg Theorem |
| [1582](lean/Erdos64/Classes.lean#L1582) | def | `triFinset` | The 3-element vertex finset of a triangle triple `(x, y, z)`. |
| [1586](lean/Erdos64/Classes.lean#L1586) | structure | `DisjointDeg3Triangles` | A family of `m` pairwise vertex-disjoint degree-3 triangles in `H`. |
| [1599](lean/Erdos64/Classes.lean#L1599) | abbrev | `MultiContractV` | Vertex type of simultaneous contraction of `m` disjoint degree-3 triangles: `Sum.inl i` is the contracted vertex for triangle `i`, and `Sum.inr w` is  |
| [1605](lean/Erdos64/Classes.lean#L1605) | def | `fiber` | The fiber of vertices in `V` represented by a vertex `u : MultiContractV D`. |
| [1612](lean/Erdos64/Classes.lean#L1612) | def | `contractMultiTriangles` | Simultaneous contraction of all `m` disjoint degree-3 triangles in `D`. |
| [1620](lean/Erdos64/Classes.lean#L1620) | theorem | `fiber_disjoint` | Distinct vertices of `MultiContractV D` have pairwise disjoint fibers in `V`. |
| [1649](lean/Erdos64/Classes.lean#L1649) | theorem | `exists_unique_fiber` | Every vertex `a : V` belongs to a unique fiber `fiber D u`. |
| [1679](lean/Erdos64/Classes.lean#L1679) | theorem | `card_multiContractV` | Exact Order Formula for Multi-Triangle Contraction |
| [1767](lean/Erdos64/Classes.lean#L1767) | theorem | `multiContract_unique_crossing_edge` | The `C_4`-Free Unique Crossing-Edge Theorem |
| [1813](lean/Erdos64/Classes.lean#L1813) | theorem | `contractMultiTriangles_degree_inl` | Exact Degree of Contracted Vertices (`deg = 3`) |
| [1861](lean/Erdos64/Classes.lean#L1861) | theorem | `contractMultiTriangles_degree_inr` | Exact Degree of Uncontracted Vertices (`deg = H.degree w`) |
| [1904](lean/Erdos64/Classes.lean#L1904) | theorem | `contractMultiTriangles_minDegree_three` | Minimum-Degree Preservation Under Simultaneous Multi-Triangle Contraction |
| [2018](lean/Erdos64/Classes.lean#L2018) | theorem | `hasCycleOfLength_interval_of_contractMultiTriangles` | Exact `[L + r, L + 2r]` Multi-Triangle Cycle-Lifting Theorem |
| [2360](lean/Erdos64/Classes.lean#L2360) | theorem | `hasPowerOfTwoCycle_of_multiContract_dyadic` | Dyadic Coverage Corollary for Multi-Triangle Contraction |
| [2376](lean/Erdos64/Classes.lean#L2376) | def | `IsTotalTriangleCover` | A family `D : DisjointDeg3Triangles H m` is a **total degree-3 triangle cover** of `H` (i.e |
| [2384](lean/Erdos64/Classes.lean#L2384) | theorem | `hasCycleOfLength_two_to_three_of_total_cover` | Total-Truncation `[2L, 3L]` Interval Lifting Theorem |
| [2414](lean/Erdos64/Classes.lean#L2414) | theorem | `total_cover_core_girth_ge_five_and_dyadic_band` | Total-Cover Core Obstruction Theorem (Girth `≥ 5` + 2/3 Dyadic Band Exclusion) |
| [2439](lean/Erdos64/Classes.lean#L2439) | theorem | `hasPowerOfTwoCycle_of_double_total_triangle_cover` | Unconditional Double-Truncation Erdős #64 Theorem |
| [2485](lean/Erdos64/Classes.lean#L2485) | def | `IsMaximalDisjointDeg3Triangles` | A family `D : DisjointDeg3Triangles H m` is **maximal** if every degree-3 triangle `(x, y, z)` in `H` shares at least one vertex with some triangle of |
| [2493](lean/Erdos64/Classes.lean#L2493) | theorem | `three_mul_le_card_of_disjointDeg3Triangles` | Every family of `m` pairwise vertex-disjoint degree-3 triangles satisfies `3 * m ≤ \|V\|`. |
| [2505](lean/Erdos64/Classes.lean#L2505) | def | `extendDisjointDeg3Triangles` | Extending a family `D : DisjointDeg3Triangles H m` by one additional vertex-disjoint degree-3 triangle `(x, y, z)`. |
| [2560](lean/Erdos64/Classes.lean#L2560) | theorem | `exists_maximal_disjoint_deg3_triangles` | Maximal Disjoint Degree-3 Triangle Core Existence Theorem |
| [2598](lean/Erdos64/Classes.lean#L2598) | theorem | `maximal_core_uncontracted_triangle_deg_split` | Uncontracted Triangle Degree Split Under Maximality |
| [2638](lean/Erdos64/Classes.lean#L2638) | theorem | `multiContract_hits_le_length` | Helper: the number of contracted triangles hit by a cycle `p` is at most `p.length`. |
| [2662](lean/Erdos64/Classes.lean#L2662) | theorem | `multiContract_no_pow2_band` | Multi-Hit Cycle Band Obstruction Theorem |
| [2706](lean/Erdos64/Classes.lean#L2706) | theorem | `multiContract_triangle_hits` | Exact Triangle Hit Classification in the Contracted Core |
| [2724](lean/Erdos64/Classes.lean#L2724) | theorem | `multiContract_c4_hits_one` | Exact `C_4` Hit Classification in the Contracted Core |
| [2743](lean/Erdos64/Classes.lean#L2743) | theorem | `multiContract_inl_cycle_girth_and_band` | Contracted-Vertex Subgraph Obstruction |
| [2765](lean/Erdos64/Classes.lean#L2765) | theorem | `hasPowerOfTwoCycle_of_two_multiContract_cycles_bridge` | Two-Cycle Interval-Bridging Theorem in `contractMultiTriangles H D` |
| [2804](lean/Erdos64/Classes.lean#L2804) | structure | `TaitColoring` | A **Tait 3-edge-coloring** of `G`: three pairwise-disjoint perfect matchings `m 0, m 1, m 2 : V → V` contained in `G` |
| [2812](lean/Erdos64/Classes.lean#L2812) | def | `IsThreeEdgeColorableCubic` | A finite cubic graph is **3-edge-colorable** (Tait-colorable) if it is 3-regular and admits a `TaitColoring`. |
| [2817](lean/Erdos64/Classes.lean#L2817) | theorem | `taitColoring_minDegree_three` | Every graph admitting a `TaitColoring` has minimum degree at least `3`. |
| [2840](lean/Erdos64/Classes.lean#L2840) | def | `taitTwoFactor` | The alternating 2-factor `M_{k₁} ∪ M_{k₂}` of a Tait 3-edge-coloring `C`. |
| [2853](lean/Erdos64/Classes.lean#L2853) | theorem | `taitTwoFactor_le` | Every alternating 2-factor is a spanning subgraph of `G`. |
| [2861](lean/Erdos64/Classes.lean#L2861) | theorem | `taitTwoFactor_degree_eq_two` | For distinct colors `k₁ ≠ k₂`, `taitTwoFactor C k₁ k₂` is exact 2-regular (`∀ v, deg v = 2`). |
| [2873](lean/Erdos64/Classes.lean#L2873) | def | `taitStep` | The two-step alternating permutation `σ(v) = m k₂ (m k₁ v)` along a `(k₁, k₂)`-2-factor. |
| [2878](lean/Erdos64/Classes.lean#L2878) | theorem | `taitStep_injective` | `taitStep C k₁ k₂` is injective (indeed a permutation of `V`). |
| [2888](lean/Erdos64/Classes.lean#L2888) | theorem | `taitStep_ne_self` | For distinct colors `k₁ ≠ k₂`, `taitStep C k₁ k₂` has no fixed points. |
| [2900](lean/Erdos64/Classes.lean#L2900) | theorem | `taitStep_iter_ne_first` | Algebraic Alternating-Walk Parity Lemma |
| [2925](lean/Erdos64/Classes.lean#L2925) | theorem | `exists_taitStep_period` | Existence of a positive period for `taitStep C k₁ k₂` on any finite vertex set `V`. |
| [2959](lean/Erdos64/Classes.lean#L2959) | theorem | `taitOrbitPeriod_pos` | — |
| [2965](lean/Erdos64/Classes.lean#L2965) | theorem | `taitOrbitPeriod_iter` | — |
| [2971](lean/Erdos64/Classes.lean#L2971) | theorem | `taitOrbitPeriod_min` | — |
| [2979](lean/Erdos64/Classes.lean#L2979) | theorem | `two_le_taitOrbitPeriod` | — |
| [2994](lean/Erdos64/Classes.lean#L2994) | theorem | `even_two_factors_of_tait_coloring` | Alternating Even-Cycle 2-Factor Theorem |
| [3121](lean/Erdos64/Classes.lean#L3121) | def | `inTaitAltCycle` | Membership of `u` in the `(k₁, k₂)`-alternating cycle component containing `v`. |
| [3125](lean/Erdos64/Classes.lean#L3125) | theorem | `inTaitAltCycle_m_left` | — |
| [3141](lean/Erdos64/Classes.lean#L3141) | theorem | `inTaitAltCycle_m_right` | — |
| [3243](lean/Erdos64/Classes.lean#L3243) | theorem | `hasPowerOfTwoCycle_of_tait_orbit_pow2` | Power-of-Two Orbit Closure for Tait-Colorable Graphs |
| [3256](lean/Erdos64/Classes.lean#L3256) | theorem | `hasPowerOfTwoCycle_of_tait_c4_or_c8_component` | Immediate `C_4` / `C_8` Component Closure for Tait-Colorable Graphs |
| [3267](lean/Erdos64/Classes.lean#L3267) | theorem | `hasPowerOfTwoCycle_of_tait_hamiltonian_pow2` | Hamiltonian Power-of-Two Tait Theorem |
| [3281](lean/Erdos64/Classes.lean#L3281) | theorem | `tait_twoFactor_no_pow2_orbit_obstruction` | Tait 2-Factor Obstruction for `NoPow2Cycle` Graphs |
| [3293](lean/Erdos64/Classes.lean#L3293) | def | `IsBipartite` | A graph `G` is **bipartite** if it admits a proper 2-coloring `f : V → Bool`. |
| [3297](lean/Erdos64/Classes.lean#L3297) | theorem | `even_cycle_of_isBipartite` | Every closed walk (and hence every cycle) in a bipartite graph has **even** length. |
| [3382](lean/Erdos64/Classes.lean#L3382) | theorem | `merge_three_edges_bipartite_forced_pairs_has_pow2_cycle` | Unconditional Bipartite 3-Edge Even-Cycle Merging Theorem |
| [3476](lean/Erdos64/Classes.lean#L3476) | theorem | `bipartite_noPow2_girth_ge_six` | Bipartite Girth `≥ 6` Theorem |
| [3514](lean/Erdos64/Classes.lean#L3514) | theorem | `bipartite_sum_degrees_parts` | Helper: double counting edges between the two bipartition parts `A` and `B`. |
| [3605](lean/Erdos64/Classes.lean#L3605) | theorem | `bipartite_c4Free_part_card_ge_of_adj` | Bipartite `C_4`-Free Degree-Expansion & Moore Bound |
| [3685](lean/Erdos64/Classes.lean#L3685) | theorem | `bipartite_moore_bound_ge_fourteen` | Bipartite Moore Bound (`\|A\| ≥ 7`, `\|B\| ≥ 7`, `\|V\| ≥ 14`) |
| [3722](lean/Erdos64/Classes.lean#L3722) | theorem | `bipartite_erdos64_of_card_le_fifteen` | Unconditional Closure of ALL Bipartite `δ ≥ 3` Graphs on `\|V\| ≤ 15` |
| [4041](lean/Erdos64/Classes.lean#L4041) | theorem | `bipartite_noPow2_both_parts_ge_eight` | Bipartite `NoPow2Cycle` Strict Lower Bound (`\|A\| ≥ 8`, `\|B\| ≥ 8`, `\|V\| ≥ 16`) |
| [4108](lean/Erdos64/Classes.lean#L4108) | theorem | `bipartite_c6_two_antipodal_ext_edges_has_c8` | `C_6` Antipodal External-Edge `C_8`-Forcing Theorem |
| [4174](lean/Erdos64/Classes.lean#L4174) | theorem | `bipartite_cubic_balanced_and_cut_mod_three` | Bipartite Cubic Cut-Mod-3 & Automatic Bridgelessness Theorem |
| [4240](lean/Erdos64/Classes.lean#L4240) | structure | `RootedSpanningTree` | A **rooted spanning tree** of `G` given by `root`, `parent`, and exact tree `depth`. |
| [4251](lean/Erdos64/Classes.lean#L4251) | def | `IsBFSTree` | A rooted spanning tree `T` is a **BFS spanning tree** if every edge of `G` changes tree depth by at most `1`. |
| [4255](lean/Erdos64/Classes.lean#L4255) | theorem | `RootedSpanningTree.depth_eq_zero_iff` | In a rooted spanning tree, `depth v = 0` iff `v = root`. |
| [4270](lean/Erdos64/Classes.lean#L4270) | theorem | `graphDist_self` | — |
| [4275](lean/Erdos64/Classes.lean#L4275) | theorem | `graphDist_le` | — |
| [4280](lean/Erdos64/Classes.lean#L4280) | theorem | `exists_walk_length_eq_graphDist` | — |
| [4291](lean/Erdos64/Classes.lean#L4291) | theorem | `exists_bfs_spanning_tree` | Existence of a BFS Spanning Tree for Every Connected Graph |
| [4337](lean/Erdos64/Classes.lean#L4337) | def | `pathToRoot` | The unique tree path from `v` up to `T.root` (length `T.depth v + 1`, strictly decreasing depth). |
| [4341](lean/Erdos64/Classes.lean#L4341) | theorem | `parent_iter_depth` | — |
| [4355](lean/Erdos64/Classes.lean#L4355) | theorem | `parent_iter_root` | — |
| [4360](lean/Erdos64/Classes.lean#L4360) | theorem | `parent_iter_adj` | — |
| [4372](lean/Erdos64/Classes.lean#L4372) | def | `upPrefix` | The prefix of `pathToRoot` of length `a` starting at `v` (stopping just before `T.parent^[a] v`). |
| [4385](lean/Erdos64/Classes.lean#L4385) | theorem | `fundamental_cycle_of_tree_chord` | Fundamental Cycle Theorem for Any Rooted Spanning Tree Chord |
| [4563](lean/Erdos64/Classes.lean#L4563) | theorem | `bfs_fundamental_cycle_bounds` | BFS Fundamental-Cycle Parity & Depth Bound Corollary |
| [4589](lean/Erdos64/Classes.lean#L4589) | theorem | `cubic_bfs_level_and_order_bound` | Logarithmic BFS Depth Bound for Connected Cubic Graphs (`\|V\| + 2 ≤ 3 * 2 ^ D`) |
| [4686](lean/Erdos64/Classes.lean#L4686) | def | `treeGraph` | The spanning tree subgraph `treeGraph T ≤ G` consisting solely of the parent edges of `T`. |
| [4694](lean/Erdos64/Classes.lean#L4694) | theorem | `treeGraph_le` | — |
| [4701](lean/Erdos64/Classes.lean#L4701) | theorem | `treeGraph_adj_eq_parent_of_depth_le` | — |
| [4711](lean/Erdos64/Classes.lean#L4711) | theorem | `treeGraph_acyclic` | Acyclicity of Every Rooted Spanning Tree |
| [4869](lean/Erdos64/Classes.lean#L4869) | theorem | `treeGraph_unique_path` | Unique Simple Path in a Rooted Spanning Tree |
| [5049](lean/Erdos64/Classes.lean#L5049) | theorem | `treePath_props` | — |
| [5281](lean/Erdos64/Classes.lean#L5281) | theorem | `bfs_two_chord_symmDiff_cycle` | BFS Two-Chord Symmetric-Difference Cycle Theorem |
| [5468](lean/Erdos64/Classes.lean#L5468) | theorem | `bfs_no_two_chord_pow2_diff` | BFS Two-Chord Symmetric-Difference `NoPow2Cycle` Obstruction |
| [5577](lean/Erdos64/Classes.lean#L5577) | theorem | `exists_tree_edge_high_chord_load` | General Pigeonhole Tree-Edge Chord-Load Theorem |
| [5741](lean/Erdos64/Classes.lean#L5741) | theorem | `exists_three_chords_sharing_tree_edge` | Pigeonhole 3-Chord Tree-Edge Overlap & Triple Symmetric-Difference Theorem |
| [5832](lean/Erdos64/Classes.lean#L5832) | def | `inTreeSubtree` | The subtree of `T` rooted at `x`: all vertices `v` whose ancestor chain `pathToRoot T v` passes through `x` (equivalently `∃ k ≤ T.depth v, T.parent^[ |
| [5836](lean/Erdos64/Classes.lean#L5836) | theorem | `inTreeSubtree_depth_le` | Ancestor relation: `w` is an ancestor of `x` iff `x ∈ Subtree(w)`. |
| [5844](lean/Erdos64/Classes.lean#L5844) | theorem | `ancestor_eq_parent_iter_sub` | Every ancestor `w` of `x` is uniquely determined by `T.depth x - T.depth w`: `T.parent^[T.depth x - T.depth w] x = w`. |
| [5855](lean/Erdos64/Classes.lean#L5855) | theorem | `ancestor_spine_total_order` | Total Ordering Along the Ancestor Spine |
| [5898](lean/Erdos64/Classes.lean#L5898) | theorem | `tree_edge_chord_ancestor_spine` | Subtree-Cut Duality & Ancestor-Spine Theorem for Chords Traversing `(x, T.parent x)` |
| [6005](lean/Erdos64/Classes.lean#L6005) | theorem | `shared_spine_length_ge_of_ancestor_lcas` | Shared Ancestor-Spine Lower Bound on `s_{12}` |
| [6056](lean/Erdos64/Classes.lean#L6056) | def | `commonPrefixLen` | Length of the longest common prefix of two lists. |
| [6065](lean/Erdos64/Classes.lean#L6065) | theorem | `commonPrefixLen_ultrametric` | Exact Tree-Branch Ultrametric Inequality |
| [6087](lean/Erdos64/Classes.lean#L6087) | def | `downFromRoot` | The unique downward tree path from `T.root` down to `v` (length `T.depth v + 1`, where element `k` has exact depth `k`). |
| [6090](lean/Erdos64/Classes.lean#L6090) | theorem | `downFromRoot_length` | — |
| [6094](lean/Erdos64/Classes.lean#L6094) | theorem | `downFromRoot_getElem` | — |
| [6102](lean/Erdos64/Classes.lean#L6102) | theorem | `downFromRoot_getElem_depth` | — |
| [6110](lean/Erdos64/Classes.lean#L6110) | theorem | `downFromRoot_nodup` | — |
| [6120](lean/Erdos64/Classes.lean#L6120) | theorem | `mem_downFromRoot_iff` | — |
| [6196](lean/Erdos64/Classes.lean#L6196) | theorem | `inTreeSubtree_trans` | Helper: every vertex `v` is in `Subtree(x)` for a depth-1 vertex `x` iff `x = T.parent^[T.depth v - 1] v` (and `v ≠ T.root`). |
| [6210](lean/Erdos64/Classes.lean#L6210) | theorem | `root_child_chord_lca_eq_root` | Root-Child LCA Lock & Exact Tree-Path Decomposition |
| [6236](lean/Erdos64/Classes.lean#L6236) | theorem | `root_child_chord_exact_shared_len` | Exact Shared-Length Identity at a Root-Child Edge `(x, T.root)` |
| [6445](lean/Erdos64/Classes.lean#L6445) | theorem | `exists_large_root_child_subtree` | Pigeonhole Large Root-Child Subtree Theorem (`3 * \|Subtree(x)\| ≥ \|V\| - 1`) |
| [6516](lean/Erdos64/Classes.lean#L6516) | def | `IsFiveCycle` | A 5-cycle in `G`, represented as a list of 5 distinct vertices whose consecutive pairs (wrapping around from last to head) are adjacent in `G`. |
| [6905](lean/Erdos64/Classes.lean#L6905) | def | `IsTheta233` | Structural definition of $\Theta(2, 3, 3)$ on 7 distinct vertices |
| [6916](lean/Erdos64/Classes.lean#L6916) | theorem | `c5_overlap_theta233` | `C_5`-Overlap Pair Rigidity (`c5_overlap_theta233`) |
| [7477](lean/Erdos64/Classes.lean#L7477) | theorem | `c5_no_third_overlapping_theta233` | `C_5`-Overlap Triple Exclusion (`c5_no_third_overlapping_theta233`) |
| [7570](lean/Erdos64/Classes.lean#L7570) | theorem | `c5_overlap_size_le_two` | $C_5$-Overlap Rigidity Theorem (`c5_overlap_size_le_two`) |
| [7626](lean/Erdos64/Classes.lean#L7626) | def | `hashimotoPoly` | The Hashimoto non-backtracking Chebyshev polynomials for $3$-regular graphs (`d - 1 = 2`), over an arbitrary commutative ring `R`: `f_0(x) = 2`, `f_1( |
| [7633](lean/Erdos64/Classes.lean#L7633) | theorem | `hashimotoPoly_add` | Addition law for `hashimotoPoly`: for all `k ≤ m`, `f_{m+k}(x) + 2^k * f_{m-k}(x) = f_m(x) * f_k(x)`. |
| [7682](lean/Erdos64/Classes.lean#L7682) | theorem | `hashimotoPoly_two_mul` | Exact doubling identity: `f_{2m}(x) = f_m(x)^2 - 2 * 2^m`. |
| [7696](lean/Erdos64/Classes.lean#L7696) | theorem | `hashimoto_complete_square_eq` | Hashimoto Complete-the-Square Polynomial Identity |
| [7711](lean/Erdos64/Classes.lean#L7711) | theorem | `hashimoto_complete_square_nonneg` | Hashimoto Complete-the-Square Non-Negativity Certificate |
| [7719](lean/Erdos64/Classes.lean#L7719) | theorem | `hashimotoPoly_three` | Exact evaluation at the trivial $3$-regular eigenvalue `λ = 3`: `f_k(3) = 2^k + 1`. |
| [7734](lean/Erdos64/Classes.lean#L7734) | theorem | `hashimotoPoly_neg_three` | Exact evaluation at the bipartite $3$-regular eigenvalue `λ = -3`: `f_k(-3) = (-2)^k + (-1)^k`. |
| [9161](lean/Erdos64/Classes.lean#L9161) | theorem | `cubic_girth_hashimoto_pow2_cycle` | General $3$-Regular High-Girth Hashimoto Power-of-Two Cycle Theorem |
| [9200](lean/Erdos64/Classes.lean#L9200) | theorem | `bipartite_cubic_girth_hashimoto_pow2_cycle` | Bipartite $3$-Regular High-Girth Hashimoto Power-of-Two Cycle Theorem |
| [9237](lean/Erdos64/Classes.lean#L9237) | theorem | `general_girth9_le130_has_pow2` | General $3$-Regular Girth-$\ge 9$ Bound (`\|V\| ≤ 130`, optimal `≤ 131`) |
| [9250](lean/Erdos64/Classes.lean#L9250) | theorem | `bipartite_girth6_le22_has_pow2` | Bipartite $3$-Regular Girth-$\ge 6$ Bound (`\|V\| ≤ 22`, optimal `≤ 23`) |
| [9265](lean/Erdos64/Classes.lean#L9265) | theorem | `bipartite_cubic_le23_has_pow2` | Unconditional Bipartite Cubic `\|V\| ≤ 23` Closure |
| [9283](lean/Erdos64/Classes.lean#L9283) | theorem | `bipartite_girth10_le262_has_pow2` | Bipartite $3$-Regular Girth-$\ge 10$ Bound (`\|V\| ≤ 262`, optimal `≤ 263`) |
| [11572](lean/Erdos64/Classes.lean#L11572) | theorem | `general_girth7_le31_has_pow2` | Second-Octave General Girth-`≥ 7` Closure (`\|V\| ≤ 31`) |
| [11596](lean/Erdos64/Classes.lean#L11596) | theorem | `girth15_le2148_has_pow2` | Second-Octave General Girth-`≥ 15` Closure (`\|V\| ≤ 2,148`) |
| [11619](lean/Erdos64/Classes.lean#L11619) | theorem | `girth15_le1677_has_pow2` | Second-Octave General Girth-`≥ 15` Closure (`\|V\| ≤ 1,677`) |
| [11631](lean/Erdos64/Classes.lean#L11631) | theorem | `bipartite_girth14_le772_has_pow2` | Second-Octave Bipartite Girth-`≥ 14` Closure (`\|V\| ≤ 772`) |
| [11892](lean/Erdos64/Classes.lean#L11892) | theorem | `second_octave_infinite_odd_girth` | Closed-Form Infinite Second-Octave Odd-Girth Closure (`∀ r ≥ 5`, Zero `decide`) |
| [11938](lean/Erdos64/Classes.lean#L11938) | def | `matTranspose` | Matrix transpose on `ι → ι → ℤ`. |
| [11942](lean/Erdos64/Classes.lean#L11942) | def | `matPow` | Matrix integer power `matPow B k` on `ι → ι → ℤ`. |
| [11946](lean/Erdos64/Classes.lean#L11946) | theorem | `matPow_add` | — |
| [11954](lean/Erdos64/Classes.lean#L11954) | theorem | `matPow_two_mul` | — |
| [11960](lean/Erdos64/Classes.lean#L11960) | theorem | `matTrace_add_transpose_sq` | Exact Real-Symmetric Frobenius–Trace Identity (`Tr((B + B^T)^2) = 2 Tr(B^2) + 2 \|\|B\|\|_F^2`) |
| [11979](lean/Erdos64/Classes.lean#L11979) | theorem | `card_mul_matTrace_add_transpose_sq_ge` | Row-Sum Cauchy–Schwarz Bound for `H = B + B^T` |
| [12010](lean/Erdos64/Classes.lean#L12010) | theorem | `card_sq_mul_matTrace_add_transpose_sq_ge` | Flat-Vector Cauchy–Schwarz Bound for `H = B + B^T` |
| [12050](lean/Erdos64/Classes.lean#L12050) | theorem | `hermitian_trace_sq_lower_bound` | Universal Non-Regular Real-Symmetric Trace Lower Bound (Zero `sorry`s, Zero Regularity) |
| [12063](lean/Erdos64/Classes.lean#L12063) | theorem | `hermitian_trace_pow_two_mul_lower_bound` | Universal `2k`-th Power Non-Regular Trace Lower Bound (`B = M^k`) |
| [12074](lean/Erdos64/Classes.lean#L12074) | abbrev | `GraphDart` | Oriented edges (darts) of a simple graph `G`: ordered adjacent pairs `(u, v)`. |
| [12078](lean/Erdos64/Classes.lean#L12078) | def | `nbMatrix` | Directed-edge non-backtracking (Hashimoto) adjacency matrix `B_G` on `GraphDart G`: `nbMatrix G d₁ d₂ = 1` iff `d₁.1.2 = d₂.1.1 ∧ d₁.1.1 ≠ d₂.1.2`, el |
| [12092](lean/Erdos64/Classes.lean#L12092) | theorem | `card_graphDart_eq_twice_edges` | Exact cardinality of `GraphDart G`: `\|GraphDart G\| = 2 * \|E(G)\|`. |
| [12151](lean/Erdos64/Classes.lean#L12151) | theorem | `nbWalkCount_ge` | Non-Regular Non-Backtracking Walk Expansion Bound (`nbWalkCount_ge`) |
| [12281](lean/Erdos64/Classes.lean#L12281) | theorem | `nbMatrix_pow_entry_le_one_of_girth` | Girth Entry Bound (`nbMatrix_pow_entry_le_one_of_girth`) |
| [12354](lean/Erdos64/Classes.lean#L12354) | theorem | `hasCycleOfLength_of_nbMatrix_trace_pos` | Trace-to-Simple-Cycle Bridge for Non-Regular Graphs (`hasCycleOfLength_of_nbMatrix_trace_pos`) |
| [12408](lean/Erdos64/Classes.lean#L12408) | theorem | `nonregular_girth_hermitian_pow2_cycle` | First Non-Regular `δ(G) ≥ 3` Spectral Power-of-Two Cycle Theorem (`nonregular_girth_hermitian_pow2_cycle`, Zero Regularity Assumption, Zero `decide`) |
| [12492](lean/Erdos64/Classes.lean#L12492) | def | `cutGraph` | The bipartite spanning subgraph of `G` consisting of all edges crossing a 2-coloring `c : V → Bool`. |
| [12502](lean/Erdos64/Classes.lean#L12502) | def | `cutDartCount` | Total directed crossing edges (twice the number of crossing edges) for a 2-coloring `c`. |
| [12510](lean/Erdos64/Classes.lean#L12510) | theorem | `exists_bipartite_spanning_subgraph_ge_half_edges` | Max-Cut Bipartite Spanning Subgraph (`exists_bipartite_spanning_subgraph_ge_half_edges`) |
| [12625](lean/Erdos64/Classes.lean#L12625) | theorem | `exists_induced_minDegree_of_sum_deg_gt` | Iterative Degree Peeling (`exists_induced_minDegree_of_sum_deg_gt`) |
| [12691](lean/Erdos64/Classes.lean#L12691) | theorem | `exists_bipartite_minDegree_subgraph` | Bipartite Large-Minimum-Degree Reduction (`exists_bipartite_minDegree_subgraph`) |
| [12720](lean/Erdos64/Classes.lean#L12720) | theorem | `bipartite_bfs_layer_color` | Bipartite BFS-Layer Independence (`bipartite_bfs_layer_indep`) |
| [12743](lean/Erdos64/Classes.lean#L12743) | lemma | `exists_walk_length_eq_bfsLayerDist` | — |
| [12749](lean/Erdos64/Classes.lean#L12749) | lemma | `bfsLayerDist_le_length` | — |
| [12754](lean/Erdos64/Classes.lean#L12754) | lemma | `bfsLayerDist_le_add_of_adj` | — |
| [12761](lean/Erdos64/Classes.lean#L12761) | theorem | `bipartite_bfs_layer_indep` | — |
| [12778](lean/Erdos64/Classes.lean#L12778) | theorem | `exists_dense_bfs_layer_pair` | Dense BFS Layer-Pair Averaging (`exists_dense_bfs_layer_pair`) |
| [12891](lean/Erdos64/Classes.lean#L12891) | theorem | `avg_degree_lt_six_of_min_deg_edge_eq_three` | Universal Average-Degree Bound for Frontier Graphs (`avg_degree_lt_six_of_min_deg_edge_eq_three`) |
| [12949](lean/Erdos64/Classes.lean#L12949) | theorem | `hasCycleOfLength_of_le` | Monotonicity of `HasCycleOfLength` under subgraph inclusion `H ≤ G`. |
| [12954](lean/Erdos64/Classes.lean#L12954) | lemma | `bfsLayerDist_takeUntil_dropUntil` | — |
| [12971](lean/Erdos64/Classes.lean#L12971) | lemma | `bfsLayerDist_strict_on_dropUntil` | — |
| [13010](lean/Erdos64/Classes.lean#L13010) | lemma | `isSimplePath_of_walk_isPath` | — |
| [13054](lean/Erdos64/Classes.lean#L13054) | theorem | `bfs_layer_pair_path_lifts_to_cycle` | BFS Layer-Pair / Tail Path-to-Cycle Lifting Theorem (`bfs_layer_pair_path_lifts_to_cycle`, Zero Custom Axioms, Zero `native_decide`) |
| [13182](lean/Erdos64/Classes.lean#L13182) | theorem | `erdos64_of_bfs_layer_even_path_interval` | Universal BFS-Layer Even-Path-Interval Power-of-Two Cycle Theorem (`erdos64_of_bfs_layer_even_path_interval`, Zero Custom Axioms, Zero `native_decide` |
| [13226](lean/Erdos64/Classes.lean#L13226) | theorem | `erdos64_of_tail_layer_even_path_interval` | Direct Non-Bipartite Tail-Layer Power-of-Two Cycle Theorem (`erdos64_of_tail_layer_even_path_interval`, Zero Custom Axioms, Zero `native_decide`) |
| [13237](lean/Erdos64/Classes.lean#L13237) | lemma | `isPath_append_of_disj` | Helper: appending two paths `p : G.Walk u w` and `q : G.Walk w v` whose supports meet only at `w` yields a simple path `p.append q`. |
| [13261](lean/Erdos64/Classes.lean#L13261) | inductive | `DetourChain` | Independent `+2`-Detour Chain (`DetourChain G P S u v m ℓ₀`) |
| [13278](lean/Erdos64/Classes.lean#L13278) | theorem | `even_path_interval_of_disjoint_plus2_detours` | Independent `+2`-Detour Path-Interval Generator (`even_path_interval_of_disjoint_plus2_detours`, Zero Custom Axioms) |
| [13328](lean/Erdos64/Classes.lean#L13328) | theorem | `erdos64_of_tail_layer_plus2_detours` | Tail-Layer `+2`-Detour Chain Power-of-Two Cycle Theorem (`erdos64_of_tail_layer_plus2_detours`, Zero Custom Axioms, Zero `native_decide`) |
| [13345](lean/Erdos64/Classes.lean#L13345) | inductive | `StepDetourChain` | Generalized `+s`-Detour Chain (`StepDetourChain G P S u v m s ℓ₀`) |
| [13362](lean/Erdos64/Classes.lean#L13362) | theorem | `step_path_interval_of_disjoint_detours` | Generalized `+s`-Detour Path-Interval Generator (`step_path_interval_of_disjoint_detours`, Zero Custom Axioms) |
| [13413](lean/Erdos64/Classes.lean#L13413) | theorem | `erdos64_of_tail_layer_plus4_detours` | Tail-Layer `+4`-Detour Chain Power-of-Two Cycle Theorem (`erdos64_of_tail_layer_plus4_detours`, Zero Custom Axioms, Zero `native_decide`) |
| [13459](lean/Erdos64/Classes.lean#L13459) | theorem | `theta_yields_plus2_or_plus4_detour` | Three-Path `Θ`-Graph Cycle & `+2`/`+4`-Detour Generator (`theta_yields_plus2_or_plus4_detour`, Zero Custom Axioms) |
| [13541](lean/Erdos64/Classes.lean#L13541) | theorem | `erdos64_of_tail_layer_dichotomy` | Unified Mod-2 / Mod-4 Tail-Layer Dichotomy (`erdos64_of_tail_layer_dichotomy`, Zero Custom Axioms, Zero `native_decide`) |
| [13560](lean/Erdos64/Classes.lean#L13560) | theorem | `longest_simplePath_endpoint_forbidden_indices` | Longest Simple-Path Endpoint Forbidden Indices (`longest_simplePath_endpoint_forbidden_indices`, Zero Custom Axioms) |
| [13620](lean/Erdos64/Classes.lean#L13620) | theorem | `longest_simplePath_length_ge_six_of_c4_free` | Longest Simple-Path Lower Bound (`longest_simplePath_length_ge_six_of_c4_free`, Zero Custom Axioms) |
| [13711](lean/Erdos64/Classes.lean#L13711) | theorem | `longest_simplePath_length_ge_nine_of_girth5` | Girth-5 Longest Simple-Path Lower Bound (`longest_simplePath_length_ge_nine_of_girth5`, Zero Custom Axioms) |

### Main.lean

| Line | Kind | Name | Description |
|---:|---|---|---|
| [37](lean/Erdos64/Main.lean#L37) | def | `IsBridgeless` | A finite graph `H` is **bridgeless** if no edge `u ~ v` separates `W` into two disjoint parts `A` (`u ∈ A`) and `B` (`v ∈ B`) with `u ~ v` as the uniq |
| [47](lean/Erdos64/Main.lean#L47) | def | `StrictCutVertexStructure` | Every cut-vertex `c` in `H` must bisect `W \ {c}` into two **EXACTLY EQUAL** halves `A.card = B.card` (hence `Fintype.card W = 2 * A.card + 1` is odd  |
| [63](lean/Erdos64/Main.lean#L63) | def | `Erdos64OpenFrontier` | The exact remaining open frontier of Erdős Problem #64: every connected, **bridgeless**, `C_4`-free, vertex-minimal & edge-minimal graph on `≥ 13` ver |
| [78](lean/Erdos64/Main.lean#L78) | theorem | `erdos64_master_reduction` | Master Reduction Theorem |
| [147](lean/Erdos64/Main.lean#L147) | theorem | `erdos64_implies_open_frontier` | Converse: `Erdos64Conjecture` trivially implies `Erdos64OpenFrontier`. |
| [156](lean/Erdos64/Main.lean#L156) | theorem | `erdos64_iff_open_frontier` | Exact Equivalence Theorem |
| [163](lean/Erdos64/Main.lean#L163) | theorem | `erdos64_open_frontier_longest_cycle` | Longest-Cycle Structural Corollary for `Erdos64OpenFrontier` |
| [181](lean/Erdos64/Main.lean#L181) | theorem | `erdos64_open_frontier_cyclomatic_bound` | `𝔽₂`-Cycle-Space Dimension Corollary for `Erdos64OpenFrontier` |
| [194](lean/Erdos64/Main.lean#L194) | theorem | `erdos64_open_frontier_edge_boundary_ge_two` | Frontier Edge-Boundary & Vertex-Boundary Expansion Corollaries |
| [201](lean/Erdos64/Main.lean#L201) | theorem | `erdos64_open_frontier_vertex_boundary_ge_two` | — |
| [218](lean/Erdos64/Main.lean#L218) | theorem | `erdos64_open_frontier_girth_and_longest_cycle` | Dual Girth & Longest-Cycle Structural Corollary for `Erdos64OpenFrontier` |
| [242](lean/Erdos64/Main.lean#L242) | theorem | `erdos64_open_frontier_triangle_contraction` | Triangle-Contraction Obstruction Corollary for `Erdos64OpenFrontier` |
| [284](lean/Erdos64/Main.lean#L284) | theorem | `erdos64_open_frontier_multi_triangle_contraction` | Simultaneous Multi-Triangle Contraction Corollary for `Erdos64OpenFrontier` |
| [306](lean/Erdos64/Main.lean#L306) | theorem | `erdos64_open_frontier_no_double_total_triangle_cover` | Double-Truncation Exclusion Corollary for `Erdos64OpenFrontier` |
| [334](lean/Erdos64/Main.lean#L334) | theorem | `erdos64_open_frontier_maximal_triangle_core` | Maximal Triangle-Core Structural Theorem for `Erdos64OpenFrontier` |
| [398](lean/Erdos64/Main.lean#L398) | theorem | `erdos64_open_frontier_tait_two_factors` | Tait 3-Edge-Coloring & Kempe 2-Factor Obstruction for `Erdos64OpenFrontier` |
| [427](lean/Erdos64/Main.lean#L427) | theorem | `erdos64_open_frontier_bipartite_case` | Bipartite Frontier Theorem for `Erdos64OpenFrontier` |
| [476](lean/Erdos64/Main.lean#L476) | theorem | `erdos64_open_frontier_bfs_fundamental_cycles` | BFS Spanning-Tree Fundamental-Cycle & Two-Chord Symmetric-Difference Obstruction |
| [520](lean/Erdos64/Main.lean#L520) | theorem | `erdos64_open_frontier_three_chord_tree_overlap` | Pigeonhole 3-Chord Tree-Edge Overlap Theorem for `Erdos64OpenFrontier` |
| [567](lean/Erdos64/Main.lean#L567) | theorem | `erdos64_open_frontier_ancestor_spine` | Ancestor-Spine Multi-Chord Ordering & Shared-Spine Bound for `Erdos64OpenFrontier` |
| [630](lean/Erdos64/Main.lean#L630) | theorem | `erdos64_open_frontier_root_branch_cut` | Root-Branch Cut Partition & Exact Shared-Length Barrier for `Erdos64OpenFrontier` |
| [693](lean/Erdos64/Main.lean#L693) | theorem | `erdos64_open_frontier_c5_overlap_le_two` | $C_5$-Overlap Rigidity for `Erdos64OpenFrontier` |
| [730](lean/Erdos64/Main.lean#L730) | theorem | `erdos64_open_frontier_hashimoto_high_girth` | Hashimoto Complete-the-Square Spectral Exclusions for `Erdos64OpenFrontier` |
| [779](lean/Erdos64/Main.lean#L779) | theorem | `erdos64_open_frontier_second_octave_hashimoto` | Second-Octave `[2g, 3g)` Hashimoto-Lukács Trace-Sieve Exclusions for `Erdos64OpenFrontier` (Zero `sorry`s, Zero Custom Axioms, Zero `native_decide`) |
| [811](lean/Erdos64/Main.lean#L811) | theorem | `erdos64_open_frontier_second_octave_infinite_odd_girth` | Closed-Form Infinite Second-Octave Odd-Girth Exclusion for `Erdos64OpenFrontier` (`∀ r ≥ 5`, Zero Custom Axioms, Zero `decide` Certificates) |
| [830](lean/Erdos64/Main.lean#L830) | theorem | `erdos64_open_frontier_nonregular_hermitian_girth` | Non-Regular `δ(H) ≥ 3` Hermitian Spectral Exclusion for `Erdos64OpenFrontier` (`∀ r ≥ 3`, Zero Regularity Assumption, Zero Custom Axioms, Zero `decide |
| [848](lean/Erdos64/Main.lean#L848) | theorem | `erdos64_open_frontier_average_degree_lt` | Universal Average-Degree Bound on `Erdos64OpenFrontier` (`erdos64_open_frontier_average_degree_lt`, Zero Custom Axioms, Zero `native_decide`) |
| [859](lean/Erdos64/Main.lean#L859) | theorem | `erdos64_open_frontier_no_bfs_layer_dyadic_path_interval` | BFS Layer-Pair / Tail Dyadic Even-Path Exclusion for `Erdos64OpenFrontier` (`erdos64_open_frontier_no_bfs_layer_dyadic_path_interval`, Zero Custom Axi |
| [872](lean/Erdos64/Main.lean#L872) | theorem | `erdos64_open_frontier_no_tail_layer_dyadic_path_interval` | Direct Tail-Layer Dyadic Even-Path Exclusion for `Erdos64OpenFrontier` (`erdos64_open_frontier_no_tail_layer_dyadic_path_interval`, Zero Custom Axioms |
| [885](lean/Erdos64/Main.lean#L885) | theorem | `erdos64_open_frontier_no_tail_layer_plus2_detours` | Tail-Layer `+2`-Detour Chain Exclusion for `Erdos64OpenFrontier` (`erdos64_open_frontier_no_tail_layer_plus2_detours`, Zero Custom Axioms) |
| [899](lean/Erdos64/Main.lean#L899) | theorem | `erdos64_open_frontier_no_tail_layer_plus4_detours` | Tail-Layer `+4`-Detour Chain Exclusion for `Erdos64OpenFrontier` (`erdos64_open_frontier_no_tail_layer_plus4_detours`, Zero Custom Axioms) |
| [912](lean/Erdos64/Main.lean#L912) | theorem | `erdos64_open_frontier_tail_layer_dichotomy` | Unified Mod-2 / Mod-4 Tail-Layer Dichotomy Exclusion for `Erdos64OpenFrontier` (`erdos64_open_frontier_tail_layer_dichotomy`, Zero Custom Axioms) |
| [931](lean/Erdos64/Main.lean#L931) | theorem | `erdos64_open_frontier_longest_path_bounds` | Longest Simple-Path Chord & Length Bounds for `Erdos64OpenFrontier` (`erdos64_open_frontier_longest_path_bounds`, Zero Custom Axioms) |

## Paper

A self-contained write-up is in [paper/erdos64_formal_bounds.tex](paper/erdos64_formal_bounds.tex).

## Other files

The Python/C files in the repository root (`erdos_64_*.py`, `*_kernel.c`, …) are exploratory
search/SAT experiments used to guide the formal work; they are **not** part of the verified
development, and nothing in the Lean library depends on them.
