import Erdos64.Defs
import Erdos64.SmallN
import Erdos64.Lemmas
import Erdos64.Posa
import Erdos64.Classes

/-!
# Erdős Problem #64 — Phase 4: Master Reduction & Formal Status (`Main.lean`)

Assembles all zero-`sorry` theorems from `Defs.lean`, `SmallN.lean`, `Lemmas.lean`,
and `Posa.lean` into the **Master Reduction Theorem (`erdos64_master_reduction`)**,
isolating the exact remaining open mathematical frontier of Erdős Problem #64 ($1,000 Prize)
with **ZERO `sorry`s** and **ZERO custom axioms** anywhere in the repository.

## Formally proved in Lean 4 + Mathlib (zero `sorry`s):
1. **All graphs on `|V| ≤ 9` vertices** (`erdos64_of_card_le_nine`) — the exact
   theoretical ceiling of `C_4`-only forcing.
2. **All triangle-free graphs on `|V| ≤ 10` vertices** (`erdos64_triangleFree_of_card_le_ten`) —
   proving the Petersen 8-cycle case completely in Lean 4.
3. **All dense / high minimum-degree graphs** (`erdos64_of_high_minDegree`):
   `|V| ≤ d * (d - 1)` with `δ(G) ≥ d` forces `C_4`.
4. **Moore bound for girth ≥ 5** (`moore_bound_girth5`): `d² + 1 ≤ |V|`.
5. **100% Bridgelessness** (`no_bridge_of_vertex_minimal`) & **Zero Asymmetric Cut-Vertices**
   (`no_asymmetric_cut_vertex_of_vertex_minimal`) via `bridgeDoubleGraph` and `bouquetGraph`.
6. **Pósa Rotation & Arbitrary-`2^k` Path-Chord Obstructions** (`Posa.lean`):
   `posa_rotation`, `pow2_free_path_no_prefix_chord`, `pow2_free_path_no_gap`,
   and `longest_simplePath_length_ge_minDegree`.
-/

namespace Erdos64

open SimpleGraph Finset

/-- A finite graph `H` is **bridgeless** if no edge `u ~ v` separates `W` into
two disjoint parts `A` (`u ∈ A`) and `B` (`v ∈ B`) with `u ~ v` as the unique edge
crossing between `A` and `B`. -/
def IsBridgeless {W : Type*} [DecidableEq W] (H : SimpleGraph W) : Prop :=
  ∀ (u v : W) (A B : Finset W),
    u ∈ A → v ∈ B → Disjoint A B →
    (∀ x : W, x ∈ A ∨ x ∈ B) →
    (∀ a ∈ A, ∀ b ∈ B, H.Adj a b → a = u ∧ b = v) → False

/-- Every cut-vertex `c` in `H` must bisect `W \ {c}` into two **EXACTLY EQUAL**
halves `A.card = B.card` (hence `Fintype.card W = 2 * A.card + 1` is odd — so all
even-order and cubic graphs are 2-connected!), with `|N(c) ∩ A| = 2`,
`|N(c) ∩ B| = 2`, `H.degree c = 4`, and every neighbor `w` of `c` having `H.degree w = 3`. -/
def StrictCutVertexStructure {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  ∀ (c : W) (A B : Finset W),
    c ∉ A → c ∉ B → Disjoint A B → A.Nonempty → B.Nonempty →
    (∀ v : W, v = c ∨ v ∈ A ∨ v ∈ B) → (∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) →
    A.card = B.card ∧
    Fintype.card W = 2 * A.card + 1 ∧
    (H.neighborFinset c ∩ A).card = 2 ∧
    (H.neighborFinset c ∩ B).card = 2 ∧
    H.degree c = 4 ∧
    (∀ w : W, H.Adj c w → H.degree w = 3)

/-- The exact remaining open frontier of Erdős Problem #64:
every connected, **bridgeless**, `C_4`-free, vertex-minimal & edge-minimal graph on
`≥ 13` vertices with `δ(H) ≥ 3`, `min(deg u, deg v) = 3` on every edge, and
`StrictCutVertexStructure H` contains a cycle of length `2^k` (`k ≥ 3`). -/
def Erdos64OpenFrontier : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Nonempty W →
    13 ≤ Fintype.card W →
    H.Connected →
    IsBridgeless H →
    StrictCutVertexStructure H →
    MinDegreeAtLeast H 3 →
    ¬ HasCycleOfLength H 4 →
    (∀ u v : W, H.Adj u v → min (H.degree u) (H.degree v) = 3) →
    (∑ v : W, H.degree v * (H.degree v - 1) ≤ Fintype.card W * (Fintype.card W - 1)) →
    ∃ k : ℕ, 3 ≤ k ∧ HasCycleOfLength H (2 ^ k)

/-- **Master Reduction Theorem (Zero `sorry`s):**
Closing `Erdos64OpenFrontier` implies the full `Erdos64Conjecture`. -/
theorem erdos64_master_reduction (hfront : Erdos64OpenFrontier) : Erdos64Conjecture := by
  by_contra hnot
  have hex : ∃ n : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Nonempty V ∧ Fintype.card V = n ∧ MinDegreeAtLeast G 3 ∧ ¬ HasPowerOfTwoCycle G := by
    unfold Erdos64Conjecture at hnot
    push Not at hnot
    rcases hnot with ⟨V, _, _, G, _, hne, hdeg, hno⟩
    exact ⟨Fintype.card V, V, inferInstance, inferInstance, G, inferInstance, hne, rfl, hdeg, hno⟩
  classical
  -- Step 1: Pick a vertex-minimal counterexample (minimum order n₀)
  have hspec := Nat.find_spec hex
  rcases hspec with ⟨V, _, _, G, _, hne, hcard, hdeg, hno⟩
  have hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Nonempty W → Fintype.card W < Fintype.card V → MinDegreeAtLeast K 3 → HasPowerOfTwoCycle K := by
    intro W _ _ K _ hneW hlt hdegW
    by_contra hnoW
    have hlt' : Fintype.card W < Nat.find hex := by omega
    exact Nat.find_min hex hlt' ⟨W, inferInstance, inferInstance, K, inferInstance, hneW, rfl, hdegW, hnoW⟩
  -- Step 2: Pass to an edge-minimal spanning counterexample H ≤ G (same vertex count n₀!)
  obtain ⟨H, _, _, hHdeg, hHno, hHcrit⟩ := exists_edge_minimal_counterexample G hdeg hno
  -- Step 3: H must be connected
  have hHconn : H.Connected := by
    obtain ⟨v₀⟩ := hne
    let C : Set V := {u | H.Reachable v₀ u}
    have hC_all : ∀ u : V, u ∈ C := by
      intro u
      by_contra hu
      let K : SimpleGraph C := H.induce C
      have hneC : Nonempty C := ⟨⟨v₀, Reachable.refl v₀⟩⟩
      have hKdeg : MinDegreeAtLeast K 3 := by
        intro x
        rw [component_induce_degree_eq H v₀ C rfl x]
        exact hHdeg x.1
      have hcard_lt : Fintype.card C < Fintype.card V := by
        have hlt : (Finset.univ.filter fun x : V => x ∈ C).card < (Finset.univ : Finset V).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_univ_iff]
          intro hEq
          have : u ∈ Finset.univ.filter fun x : V => x ∈ C := hEq.symm ▸ Finset.mem_univ u
          exact hu (Finset.mem_filter.mp this).2
        have hcoe : Fintype.card C = (Finset.univ.filter fun x : V => x ∈ C).card := by
          rw [Fintype.card_subtype]
        simpa [hcoe] using hlt
      exact hHno (hasPowerOfTwoCycle_of_induce (hmin C K hneC hcard_lt hKdeg))
    have : Nonempty V := ⟨v₀⟩
    exact Connected.mk fun a b => (hC_all a).symm.trans (hC_all b)
  -- Step 4: H is 100% bridgeless!
  have hHbr : IsBridgeless H := fun u v A B huA hvB hdisj hpart hbr =>
    no_bridge_of_vertex_minimal H hHdeg hHno hmin huA hvB hdisj hpart hbr
  -- Step 5: Exact cut-vertex structure (every cut-vertex bisects V \ {c} equally with deg 4 and all deg-3 neighbors!)
  have hHcut : StrictCutVertexStructure H := fun c A B hcA hcB hdisj hAne hBne hpart hsep =>
    symmetric_cut_vertex_exact_structure H hHdeg hHno hHcrit hmin hcA hcB hdisj hAne hBne hpart hsep
  -- Step 6: H is C_4-free and therefore has |V| ≥ 13 (since ALL |V| ≤ 12 are proved!)
  have hHc4 : ¬ HasCycleOfLength H 4 := fun hc4 => hHno (hasPowerOfTwoCycle_of_c4 hc4)
  have hH13 : 13 ≤ Fintype.card V := by
    by_contra hlt
    have hle12 : Fintype.card V ≤ 12 := by omega
    exact hHno (erdos64_of_card_le_twelve H hne hHdeg hle12)
  -- Step 7: min(deg u, deg v) = 3 on every edge + Reiman cherry bound
  have hHmin3 : ∀ u v : V, H.Adj u v → min (H.degree u) (H.degree v) = 3 :=
    fun u v huv => edge_minimal_min_deg_eq_three H hHdeg hHcrit huv
  have hHcherry : ∑ v : V, H.degree v * (H.degree v - 1) ≤ Fintype.card V * (Fintype.card V - 1) :=
    c4_free_cherry_bound H hHc4
  -- Step 8: Apply Erdos64OpenFrontier to H
  obtain ⟨k, hk3, hcyc⟩ := hfront V H hne hH13 hHconn hHbr hHcut hHdeg hHc4 hHmin3 hHcherry
  exact hHno ⟨2 ^ k, ⟨k, rfl, by omega⟩, hcyc⟩

/-- Converse: `Erdos64Conjecture` trivially implies `Erdos64OpenFrontier`. -/
theorem erdos64_implies_open_frontier (hconj : Erdos64Conjecture) : Erdos64OpenFrontier := by
  intro W _ _ H _ hne _ _ _ _ hdeg hc4 _ _
  obtain ⟨len, ⟨k, rfl, hk2⟩, hcyc⟩ := hconj W H hne hdeg
  by_cases hk : k = 2
  · subst hk
    exact absurd hcyc hc4
  · exact ⟨k, by omega, hcyc⟩

/-- **Exact Equivalence Theorem:** `Erdos64Conjecture ↔ Erdos64OpenFrontier`. -/
theorem erdos64_iff_open_frontier : Erdos64Conjecture ↔ Erdos64OpenFrontier :=
  ⟨erdos64_implies_open_frontier, erdos64_master_reduction⟩

/-- **Longest-Cycle Structural Corollary for `Erdos64OpenFrontier` (Zero `sorry`s):**
Any graph `H` in the open frontier with `¬ HasPowerOfTwoCycle H` possesses a
maximum-length simple cycle `L` satisfying `5 ≤ L ≤ Fintype.card W` and `∀ k ≥ 2, L ≠ 2 ^ k`,
to which `longest_cycle_ear_maximality` (`r ≤ min d₁ d₂ ≤ L / 2`) applies on every external ear. -/
theorem erdos64_open_frontier_longest_cycle {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hdeg : MinDegreeAtLeast H 3) (hno : ¬ HasPowerOfTwoCycle H) :
    ∃ L : ℕ, 5 ≤ L ∧ L ≤ Fintype.card W ∧
      HasCycleOfLength H L ∧
      (∀ m : ℕ, HasCycleOfLength H m → m ≤ L) ∧
      (∀ k : ℕ, 2 ≤ k → L ≠ 2 ^ k) := by
  obtain ⟨L, hL4, hLle, hLcyc, hLmax⟩ :=
    exists_longest_cycle_of_minDegree H (by decide : 2 ≤ 3) hdeg
  have hLne : ∀ k : ℕ, 2 ≤ k → L ≠ 2 ^ k := by
    intro k hk hEq
    exact hno ⟨2 ^ k, ⟨k, rfl, hk⟩, hEq ▸ hLcyc⟩
  have hLne4 : L ≠ 4 := hLne 2 (by decide)
  exact ⟨L, by omega, hLle, hLcyc, hLmax, hLne⟩

/-- **`𝔽₂`-Cycle-Space Dimension Corollary for `Erdos64OpenFrontier` (Zero `sorry`s):**
Any graph `H` in the open frontier (`|W| ≥ 11`, `δ(H) ≥ 3`) has cycle-space dimension
`β(H) ≥ 7` and `|W| + 2 ≤ 2 * β(H)`. -/
theorem erdos64_open_frontier_cyclomatic_bound {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (h11 : 11 ≤ Fintype.card W) (hdeg : MinDegreeAtLeast H 3) :
    7 ≤ cyclomaticNumber H ∧ Fintype.card W + 2 ≤ 2 * cyclomaticNumber H := by
  have h2 := cyclomaticNumber_ge_of_minDegree_three H hdeg
  exact ⟨by omega, h2⟩

/-- **Frontier Edge-Boundary & Vertex-Boundary Expansion Corollaries (Zero `sorry`s):**
In any graph `H` satisfying the `Erdos64OpenFrontier` hypotheses:
1. Every nonempty proper subset `U ⊂ W` has edge boundary `|∂E(U)| ≥ 2`.
2. Every nonempty subset `U` with `|U| ≤ |W| - 2` and `2 * |U| + 1 ≠ |W|` (in particular
   every `1 ≤ |U| < (|W| - 1) / 2`, and every `1 ≤ |U| ≤ |W| - 2` when `|W|` is even)
   has external vertex boundary `|N_ext(U)| ≥ 2`. -/
theorem erdos64_open_frontier_edge_boundary_ge_two {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected) (hbr : IsBridgeless H)
    {U : Finset W} (hUne : U.Nonempty) (hUcne : Uᶜ.Nonempty) :
    2 ≤ ((U ×ˢ Uᶜ).filter (fun p => H.Adj p.1 p.2)).card :=
  bridgeless_edge_boundary_ge_two hconn hbr hUne hUcne

theorem erdos64_open_frontier_vertex_boundary_ge_two {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected) (hcut : StrictCutVertexStructure H)
    {U : Finset W} (hUne : U.Nonempty)
    (hUle : U.card + 2 ≤ Fintype.card W)
    (hne_half : 2 * U.card + 1 ≠ Fintype.card W) :
    2 ≤ (extVertexBoundary H U).card :=
  vertex_boundary_ge_two_of_cut_bisection hconn
    (fun c A B hcA hcB hdisj hAne hBne hpart hsep =>
      (hcut c A B hcA hcB hdisj hAne hBne hpart hsep).2.1)
    hUne hUle hne_half

/-- **Dual Girth & Longest-Cycle Structural Corollary for `Erdos64OpenFrontier` (Zero `sorry`s):**
Any graph `H` in `Erdos64OpenFrontier` with `¬ HasPowerOfTwoCycle H` admits BOTH a shortest
cycle `g` (to which `girth_cycle_ear_minimality` applies: `max d₁ d₂ ≤ r`) and a longest
cycle `L` (to which `longest_cycle_ear_maximality` applies: `r ≤ min d₁ d₂`), satisfying
`3 ≤ g ≤ L ≤ Fintype.card W`, `5 ≤ L`, and `∀ k ≥ 2, g ≠ 2 ^ k ∧ L ≠ 2 ^ k`. -/
theorem erdos64_open_frontier_girth_and_longest_cycle {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hdeg : MinDegreeAtLeast H 3) (hno : ¬ HasPowerOfTwoCycle H) :
    ∃ g L : ℕ, 3 ≤ g ∧ 5 ≤ L ∧ g ≤ L ∧ L ≤ Fintype.card W ∧
      HasCycleOfLength H g ∧ (∀ m : ℕ, HasCycleOfLength H m → g ≤ m) ∧
      HasCycleOfLength H L ∧ (∀ m : ℕ, HasCycleOfLength H m → m ≤ L) ∧
      (∀ k : ℕ, 2 ≤ k → g ≠ 2 ^ k ∧ L ≠ 2 ^ k) := by
  obtain ⟨g, hg3, _, hgcyc, hgmin⟩ :=
    exists_shortest_cycle_of_minDegree H (by decide : 2 ≤ 3) hdeg
  obtain ⟨L, hL5, hLle, hLcyc, hLmax, hLne⟩ :=
    erdos64_open_frontier_longest_cycle H hdeg hno
  have hgL : g ≤ L := hgmin L hLcyc
  have hgne : ∀ k : ℕ, 2 ≤ k → g ≠ 2 ^ k := fun k hk hEq =>
    hno ⟨2 ^ k, ⟨k, rfl, hk⟩, hEq ▸ hgcyc⟩
  exact ⟨g, L, hg3, hL5, hgL, hLle, hgcyc, hgmin, hLcyc, hLmax, fun k hk => ⟨hgne k hk, hLne k hk⟩⟩

/-- **Triangle-Contraction Obstruction Corollary for `Erdos64OpenFrontier` (Zero `sorry`s):**
For any minimal counterexample `H` with `δ(H) ≥ 3` and `¬ HasPowerOfTwoCycle H` containing a
degree-3 triangle `T = {x, y, z}`, the contracted graph `K = contractTriangle H x y z` on
`|W| - 2` vertices satisfies:
1. `Fintype.card (ContractTriV x y z) + 2 = Fintype.card W`,
2. `MinDegreeAtLeast K 3` and `K.degree none = 3`,
3. NO cycle avoiding `v_T` (`none`) has length `2^k` (`k ≥ 2`), and
4. NO cycle passing through `v_T` (`none`) has length `2^k - 1` or `2^k - 2` (`k ≥ 2`). -/
theorem erdos64_open_frontier_triangle_contraction {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3) (hno : ¬ HasPowerOfTwoCycle H)
    {x y z : W} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (hdx : H.degree x = 3) (hdy : H.degree y = 3) (hdz : H.degree z = 3) :
    Fintype.card (ContractTriV x y z) + 2 = Fintype.card W ∧
    MinDegreeAtLeast (contractTriangle H x y z) 3 ∧
    (contractTriangle H x y z).degree none = 3 ∧
    (∀ (u : ContractTriV x y z) (p : (contractTriangle H x y z).Walk u u),
      p.IsCycle → none ∉ p.support → ∀ k : ℕ, 2 ≤ k → p.length ≠ 2 ^ k) ∧
    (∀ (p : (contractTriangle H x y z).Walk none none),
      p.IsCycle → ∀ k : ℕ, 2 ≤ k → p.length ≠ 2 ^ k - 1 ∧ p.length ≠ 2 ^ k - 2) := by
  have hc4 : ¬ HasCycleOfLength H 4 := fun h => hno (hasPowerOfTwoCycle_of_c4 h)
  have hcard : Fintype.card (ContractTriV x y z) + 2 = Fintype.card W := by
    have hsub := card_contractTriV hxy.ne hyz.ne hzx.ne.symm
    have h3 : 3 ≤ Fintype.card W := by
      have hcard3 : ({x, y, z} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hyz.ne]
        · simp [hxy.ne, hzx.ne.symm]
      calc 3 = ({x, y, z} : Finset W).card := hcard3.symm
        _ ≤ (Finset.univ : Finset W).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card W := Finset.card_univ
    omega
  refine ⟨hcard,
    contractTriangle_minDegree_three H hc4 hdeg hxy hyz hzx hdx hdy hdz,
    contractTriangle_degree_none H hc4 hxy hyz hzx hdx hdy hdz, ?_, ?_⟩
  · intro u p hp hno_none k hk hlen
    have hcycH : HasCycleOfLength H (2 ^ k) :=
      hlen ▸ hasCycleOfLength_of_contractTriangle_avoiding_none hp hno_none
    exact hno ⟨2 ^ k, ⟨k, rfl, hk⟩, hcycH⟩
  · intro p hp k hk
    exact contractTriangle_no_pred_pow2_through_none H hno hxy hyz hzx hdx hdy hdz hp k hk

/-- **Simultaneous Multi-Triangle Contraction Corollary for `Erdos64OpenFrontier` (Zero `sorry`s):**
For any minimal counterexample `H` (`δ(H) ≥ 3`, `¬ HasPowerOfTwoCycle H`) and ANY family
`D : DisjointDeg3Triangles H m` of `m` pairwise vertex-disjoint degree-3 triangles, the
simultaneous quotient `K = contractMultiTriangles H D` satisfies:
1. `Fintype.card (MultiContractV D) + 2 * m = Fintype.card W`,
2. `MinDegreeAtLeast K 3` and every contracted vertex `Sum.inl i` has exact degree `3`,
3. For EVERY simple cycle `p` of length `L` in `K` passing through `r` contracted triangles,
   NO power of two `2^k` (`k ≥ 2`) lies in the consecutive lifting interval `[L + r, L + 2 * r]`! -/
theorem erdos64_open_frontier_multi_triangle_contraction {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3) (hno : ¬ HasPowerOfTwoCycle H)
    {m : ℕ} (D : DisjointDeg3Triangles H m)
    [DecidableRel (contractMultiTriangles H D).Adj] :
    Fintype.card (MultiContractV D) + 2 * m = Fintype.card W ∧
    MinDegreeAtLeast (contractMultiTriangles H D) 3 ∧
    (∀ i : Fin m, (contractMultiTriangles H D).degree (Sum.inl i) = 3) ∧
    (∀ (u : MultiContractV D) (p : (contractMultiTriangles H D).Walk u u), p.IsCycle →
      ∀ k : ℕ, 2 ≤ k →
        ¬ (p.length + (p.support.tail.filter Sum.isLeft).length ≤ 2 ^ k ∧
           2 ^ k ≤ p.length + 2 * (p.support.tail.filter Sum.isLeft).length)) := by
  have hc4 : ¬ HasCycleOfLength H 4 := fun h => hno (hasPowerOfTwoCycle_of_c4 h)
  refine ⟨card_multiContractV D,
    contractMultiTriangles_minDegree_three H hc4 hdeg D,
    fun i => contractMultiTriangles_degree_inl H hc4 D i, ?_⟩
  intro u p hp k hk ⟨hlo, hhi⟩
  exact hno (hasPowerOfTwoCycle_of_multiContract_dyadic H D hp hk hlo hhi)

/-- **Double-Truncation Exclusion Corollary for `Erdos64OpenFrontier` (Zero `sorry`s):**
No counterexample `H` to Erdős #64 (`δ(H) ≥ 3`, `¬ HasPowerOfTwoCycle H`) can admit two
successive total degree-3 triangle covers `D₁` on `H` and `D₂` on `H / D₁`. -/
theorem erdos64_open_frontier_no_double_total_triangle_cover {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hdeg : MinDegreeAtLeast H 3) (hno : ¬ HasPowerOfTwoCycle H)
    {m₁ : ℕ} (D₁ : DisjointDeg3Triangles H m₁) (htot₁ : IsTotalTriangleCover D₁)
    [DecidableRel (contractMultiTriangles H D₁).Adj]
    {m₂ : ℕ} (D₂ : DisjointDeg3Triangles (contractMultiTriangles H D₁) m₂)
    (htot₂ : IsTotalTriangleCover D₂) : False :=
  hno (hasPowerOfTwoCycle_of_double_total_triangle_cover H hdeg D₁ htot₁ D₂ htot₂)

/-- **Maximal Triangle-Core Structural Theorem for `Erdos64OpenFrontier` (Zero `sorry`s):**
Every minimal counterexample `H` in `Erdos64OpenFrontier` (`δ(H) ≥ 3`,
`min(deg u, deg v) = 3` on every edge, `¬ HasPowerOfTwoCycle H`) admits a **maximal** family
`D : DisjointDeg3Triangles H m` of pairwise vertex-disjoint degree-3 triangles whose contracted
core `K = contractMultiTriangles H D` satisfies ALL of the following simultaneously:
1. **Maximality:** every degree-3 triangle in `H` intersects `⋃ i, D.tri i`;
2. **Exact Order & Minimum Degree:** `|V(K)| + 2 * m = |W|`, `δ(K) ≥ 3`, and every contracted
   vertex `Sum.inl i` has exact degree `3`;
3. **Uncontracted Triangle Degree Split:** every triangle on three uncontracted vertices in `K`
   has **exact degree split** `(≥ 4, 3, 3)` (in particular, if `H` is cubic, the uncontracted
   vertices induce a triangle-free subgraph);
4. **Full `[L + r, L + 2r]` Dyadic Band Exclusion:** for every simple cycle `p` in `K` of length
   `L` hitting `r` contracted triangles, no power of two `2^k` (`k ≥ 2`) lies in `[L + r, L + 2r]`;
5. **Exact Triangle & `C_4` Hit Classification:** every `3`-cycle in `K` hits `0` or `2` contracted
   triangles (never `1` or `3`), and every `4`-cycle in `K` hits **EXACTLY `1`** contracted triangle;
6. **Contracted-Subgraph Obstruction:** every cycle wholly on contracted vertices (`r = L`) has
   length `L ≥ 5` and avoids `[2 * L, 3 * L] ∋ 2^k` for all `k ≥ 3`;
7. **No Octave-Bridging Cycle Pair:** no two cycles `p₁, p₂` in `K` have touching/overlapping
   lifted intervals jointly spanning a dyadic octave `[A, 2A]` (`A ≥ 4`). -/
theorem erdos64_open_frontier_maximal_triangle_core {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3)
    (hmin3 : ∀ u v : W, H.Adj u v → min (H.degree u) (H.degree v) = 3)
    (hno : ¬ HasPowerOfTwoCycle H) :
    ∃ (m : ℕ) (D : DisjointDeg3Triangles H m) (_ : DecidableRel (contractMultiTriangles H D).Adj),
      IsMaximalDisjointDeg3Triangles D ∧
      Fintype.card (MultiContractV D) + 2 * m = Fintype.card W ∧
      MinDegreeAtLeast (contractMultiTriangles H D) 3 ∧
      (∀ i : Fin m, (contractMultiTriangles H D).degree (Sum.inl i) = 3) ∧
      (∀ w₁ w₂ w₃ : {w : W // ∀ i : Fin m, w ∉ triFinset (D.tri i)},
        (contractMultiTriangles H D).Adj (Sum.inr w₁) (Sum.inr w₂) →
        (contractMultiTriangles H D).Adj (Sum.inr w₂) (Sum.inr w₃) →
        (contractMultiTriangles H D).Adj (Sum.inr w₃) (Sum.inr w₁) →
        (4 ≤ H.degree w₁.1 ∧ H.degree w₂.1 = 3 ∧ H.degree w₃.1 = 3) ∨
        (H.degree w₁.1 = 3 ∧ 4 ≤ H.degree w₂.1 ∧ H.degree w₃.1 = 3) ∨
        (H.degree w₁.1 = 3 ∧ H.degree w₂.1 = 3 ∧ 4 ≤ H.degree w₃.1)) ∧
      (∀ (u : MultiContractV D) (p : (contractMultiTriangles H D).Walk u u), p.IsCycle →
        ∀ k : ℕ, 2 ≤ k →
          ¬ (p.length + (p.support.tail.filter Sum.isLeft).length ≤ 2 ^ k ∧
             2 ^ k ≤ p.length + 2 * (p.support.tail.filter Sum.isLeft).length)) ∧
      (∀ (u : MultiContractV D) (p : (contractMultiTriangles H D).Walk u u), p.IsCycle →
        p.length = 3 →
        (p.support.tail.filter Sum.isLeft).length = 0 ∨
        (p.support.tail.filter Sum.isLeft).length = 2) ∧
      (∀ (u : MultiContractV D) (p : (contractMultiTriangles H D).Walk u u), p.IsCycle →
        p.length = 4 →
        (p.support.tail.filter Sum.isLeft).length = 1) ∧
      (∀ (u : MultiContractV D) (p : (contractMultiTriangles H D).Walk u u), p.IsCycle →
        (p.support.tail.filter Sum.isLeft).length = p.length →
        5 ≤ p.length ∧ ∀ k : ℕ, 3 ≤ k → ¬ (2 * p.length ≤ 2 ^ k ∧ 2 ^ k ≤ 3 * p.length)) ∧
      (∀ (u₁ u₂ : MultiContractV D)
        (p₁ : (contractMultiTriangles H D).Walk u₁ u₁)
        (p₂ : (contractMultiTriangles H D).Walk u₂ u₂),
        p₁.IsCycle → p₂.IsCycle →
        p₂.length + (p₂.support.tail.filter Sum.isLeft).length ≤
          p₁.length + 2 * (p₁.support.tail.filter Sum.isLeft).length + 1 →
        ¬ (2 * (p₁.length + (p₁.support.tail.filter Sum.isLeft).length) ≤
          p₂.length + 2 * (p₂.support.tail.filter Sum.isLeft).length)) := by
  classical
  have hc4 : ¬ HasCycleOfLength H 4 := fun h => hno (hasPowerOfTwoCycle_of_c4 h)
  have hedge : ∀ u v : W, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3 := by
    intro u v huv
    have h := hmin3 u v huv
    omega
  obtain ⟨m, D, hmax⟩ := exists_maximal_disjoint_deg3_triangles H
  letI : DecidableRel (contractMultiTriangles H D).Adj := Classical.decRel _
  refine ⟨m, D, inferInstance, hmax, card_multiContractV D,
    contractMultiTriangles_minDegree_three H hc4 hdeg D,
    fun i => contractMultiTriangles_degree_inl H hc4 D i,
    fun w₁ w₂ w₃ h12 h23 h31 =>
      maximal_core_uncontracted_triangle_deg_split H hdeg hedge D hmax w₁ w₂ w₃ h12 h23 h31,
    fun u p hp => (multiContract_no_pow2_band H hno D hp).2.1,
    fun u p hp h3 => multiContract_triangle_hits H hno D hp h3,
    fun u p hp h4 => multiContract_c4_hits_one H hno D hp h4,
    fun u p hp hall => multiContract_inl_cycle_girth_and_band H hno D hp hall,
    fun u₁ u₂ p₁ p₂ hp₁ hp₂ htouch hspan =>
      hno (hasPowerOfTwoCycle_of_two_multiContract_cycles_bridge H D hp₁ hp₂ htouch hspan)⟩

/-- **Tait 3-Edge-Coloring & Kempe 2-Factor Obstruction for `Erdos64OpenFrontier` (Zero `sorry`s):**
For any counterexample `H` to Erdős #64 (`¬ HasPowerOfTwoCycle H`) that admits a Tait
3-edge-coloring `C`, EVERY alternating 2-factor component `(k₁, k₂)` of `C` — and of every
Kempe-switched coloring `taitKempeSwap C a b w` — has even length `2 * d ≥ 6` (`d ≥ 3`) with
`d ≠ 2 ^ r` for all `r ≥ 1` (and if `|W| = 2 ^ k` with `k ≥ 2`, NO 2-factor can be Hamiltonian). -/
theorem erdos64_open_frontier_tait_two_factors {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hno : ¬ HasPowerOfTwoCycle H)
    (C : TaitColoring H) :
    (∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → ∀ v : W,
      3 ≤ taitOrbitPeriod C k₁ k₂ v ∧
      ∀ r : ℕ, 1 ≤ r → taitOrbitPeriod C k₁ k₂ v ≠ 2 ^ r) ∧
    (∀ a b : Fin 3, ∀ w : W, ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → ∀ v : W,
      3 ≤ taitOrbitPeriod (taitKempeSwap C a b w) k₁ k₂ v ∧
      ∀ r : ℕ, 1 ≤ r → taitOrbitPeriod (taitKempeSwap C a b w) k₁ k₂ v ≠ 2 ^ r) ∧
    (∀ k : ℕ, 2 ≤ k → Fintype.card W = 2 ^ k →
      ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → ∀ v : W,
        2 * taitOrbitPeriod C k₁ k₂ v ≠ Fintype.card W) := by
  refine ⟨fun k₁ k₂ hk v => tait_twoFactor_no_pow2_orbit_obstruction hno C hk v,
    fun a b w k₁ k₂ hk v =>
      tait_twoFactor_no_pow2_orbit_obstruction hno (taitKempeSwap C a b w) hk v,
    fun k hk2 hcard k₁ k₂ hk v hham =>
      hno (hasPowerOfTwoCycle_of_tait_hamiltonian_pow2 C hk v hk2 hcard hham)⟩

/-- **Bipartite Frontier Theorem for `Erdos64OpenFrontier` (Zero `sorry`s):**
Every finite nonempty bipartite counterexample `H` to Erdős #64 (`δ(H) ≥ 3`, `¬ HasPowerOfTwoCycle H`)
with bipartition `f : W → Bool` satisfies:
1. **Girth `≥ 6` & Even Cycles:** every cycle in `H` has even length `L ≥ 6`,
2. **Raised Order & Part-Size Frontier:** BOTH bipartition parts have size `≥ 8` and **`16 ≤ |W|`**
   (unconditionally closing all bipartite `δ ≥ 3` graphs on `|W| ≤ 15`, including the Heawood graph),
3. **Degree-4 Part Expansion:** any vertex `u` with `deg u ≥ 4` forces its bipartition part to have
   size `≥ 9`,
4. **Cubic Balancedness & Automatic Bridgelessness:** if `H` is cubic (`∀ v, deg v = 3`), then
   `|A| = |B|`, every cut `S` satisfies `eAB % 3 = eBA % 3`, **no 1-edge cut (bridge) exists**,
   and every 2-edge cut is balanced (`eAB = eBA = 1 ∧ |S ∩ A| = |S ∩ B|`). -/
theorem erdos64_open_frontier_bipartite_case {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    {f : W → Bool} (hf : ∀ u v : W, H.Adj u v → f u ≠ f v)
    (hdeg : MinDegreeAtLeast H 3) (hno : ¬ HasPowerOfTwoCycle H) :
    (∀ L : ℕ, HasCycleOfLength H L → Even L ∧ 6 ≤ L) ∧
    8 ≤ (Finset.univ.filter (fun w => f w = true)).card ∧
    8 ≤ (Finset.univ.filter (fun w => f w = false)).card ∧
    16 ≤ Fintype.card W ∧
    (∀ u : W, 4 ≤ H.degree u → 9 ≤ (Finset.univ.filter (fun w => f w = f u)).card) ∧
    ((∀ v : W, H.degree v = 3) →
      (Finset.univ.filter (fun v => f v = true)).card =
        (Finset.univ.filter (fun v => f v = false)).card ∧
      ∀ S : Finset W,
        let SA := S.filter (fun v => f v = true)
        let SB := S.filter (fun v => f v = false)
        let ScA := Sᶜ.filter (fun v => f v = true)
        let ScB := Sᶜ.filter (fun v => f v = false)
        let eAB := ∑ a ∈ SA, (H.neighborFinset a ∩ ScB).card
        let eBA := ∑ b ∈ SB, (H.neighborFinset b ∩ ScA).card
        eAB % 3 = eBA % 3 ∧ eAB + eBA ≠ 1 ∧
        (eAB + eBA = 2 → eAB = 1 ∧ eBA = 1 ∧ SA.card = SB.card)) := by
  have hc4 : ¬ HasCycleOfLength H 4 := fun h => hno ⟨4, ⟨2, by decide, by decide⟩, h⟩
  have ⟨hA8, hB8, hV16⟩ := bipartite_noPow2_both_parts_ge_eight H hf hdeg hno
  refine ⟨fun L hL => bipartite_noPow2_girth_ge_six ⟨f, hf⟩ hno hL, hA8, hB8, hV16, ?_, ?_⟩
  · intro u hdu
    have hpos : 0 < (H.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hge := bipartite_c4Free_part_card_ge_of_adj H hf hc4 hdeg ((H.mem_neighborFinset _ _).mp hv)
    omega
  · intro hcubic
    have ⟨hbal, hcut⟩ := bipartite_cubic_balanced_and_cut_mod_three H hf hcubic
    refine ⟨hbal, fun S => ?_⟩
    have ⟨_, hmod, hne1, h2⟩ := hcut S
    exact ⟨hmod, hne1, h2⟩

/-- **BFS Spanning-Tree Fundamental-Cycle & Two-Chord Symmetric-Difference Obstruction (Zero `sorry`s):**
For every connected counterexample `H` to Erdős #64 (`¬ HasPowerOfTwoCycle H`) and every root
`r : W`, there exists a BFS spanning tree `T` rooted at `r` (`T.depth v = graphDist H hconn r v`,
`IsBFSTree T`) such that:
1. Every non-tree chord `u ~ v` (`u ≠ T.parent v`, `v ≠ T.parent u`) determines a unique LCA `w`
   with `(T.depth u - T.depth w) + (T.depth v - T.depth w) + 1` **never equal to `2 ^ k`**
   (`k ≥ 2`), bounded above by `2 * max (T.depth u) (T.depth v) + 1`,
2. Every pair of distinct non-tree chords `e₁, e₂` sharing at least one tree edge
   (`2 ≤ ((treePath T u₁ v₁).filter (· ∈ treePath T u₂ v₂)).length`) has exact shared tree-path
   length `s = (P₁.filter (· ∈ P₂)).length - 1 ≥ 1` and symmetric-difference cycle length
   **`P₁.length + P₂.length - 2 * s ≠ 2 ^ k`** for all `k ≥ 2`,
3. If `H` is cubic (`∀ v, H.degree v = 3`), every depth bound `D ≥ 1` (`∀ v, T.depth v ≤ D`)
   satisfies the logarithmic compression bound **`Fintype.card W + 2 ≤ 3 * 2 ^ D`**. -/
theorem erdos64_open_frontier_bfs_fundamental_cycles {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected) (hno : ¬ HasPowerOfTwoCycle H) (r : W) :
    ∃ T : RootedSpanningTree H,
      T.root = r ∧
      IsBFSTree T ∧
      (∀ v : W, T.depth v = graphDist H hconn r v) ∧
      (∀ u v : W, H.Adj u v → u ≠ T.parent v → v ≠ T.parent u →
        ∃ w : W, ∃ a b : ℕ,
          T.parent^[a] u = w ∧ T.parent^[b] v = w ∧
          a + T.depth w = T.depth u ∧ b + T.depth w = T.depth v ∧
          2 ≤ a + b ∧
          ∀ k : ℕ, 2 ≤ k → a + b + 1 ≠ 2 ^ k) ∧
      (∀ u₁ v₁ u₂ v₂ : W,
        H.Adj u₁ v₁ → u₁ ≠ T.parent v₁ → v₁ ≠ T.parent u₁ →
        H.Adj u₂ v₂ → u₂ ≠ T.parent v₂ → v₂ ≠ T.parent u₂ →
        ((u₁ ≠ u₂ ∨ v₁ ≠ v₂) ∧ (u₁ ≠ v₂ ∨ v₁ ≠ u₂)) →
        2 ≤ ((treePath T u₁ v₁).filter (fun z => z ∈ treePath T u₂ v₂)).length →
        let P₁ := treePath T u₁ v₁
        let P₂ := treePath T u₂ v₂
        let s := (P₁.filter (fun z => z ∈ P₂)).length - 1
        ∀ k : ℕ, 2 ≤ k → P₁.length + P₂.length - 2 * s ≠ 2 ^ k) ∧
      ((∀ v : W, H.degree v = 3) →
        ∀ D : ℕ, (∀ v : W, T.depth v ≤ D) → 1 ≤ D → Fintype.card W + 2 ≤ 3 * 2 ^ D) := by
  obtain ⟨T, hroot, hbfs, hdist⟩ := exists_bfs_spanning_tree H hconn r
  refine ⟨T, hroot, hbfs, hdist, ?_, ?_, ?_⟩
  · intro u v huv hnt1 hnt2
    obtain ⟨w, a, b, hwa, hwb, hda, hdb, hab2, hcyc⟩ :=
      fundamental_cycle_of_tree_chord T huv hnt1 hnt2
    refine ⟨w, a, b, hwa, hwb, hda, hdb, hab2, ?_⟩
    intro k hk hEq
    exact hno ⟨2 ^ k, ⟨k, rfl, hk⟩, hEq ▸ hcyc⟩
  · intro u₁ v₁ u₂ v₂ he₁ hnt₁a hnt₁b he₂ hnt₂a hnt₂b hdiff hshare
    exact bfs_no_two_chord_pow2_diff T hno he₁ hnt₁a hnt₁b he₂ hnt₂a hnt₂b hdiff hshare
  · intro hcubic
    exact (cubic_bfs_level_and_order_bound H hcubic T).2.2

/-- **Pigeonhole 3-Chord Tree-Edge Overlap Theorem for `Erdos64OpenFrontier` (Zero `sorry`s):**
For every connected triangle-free (`girth ≥ 5`) counterexample `H` to Erdős #64 (`δ(H) ≥ 3`,
`¬ HasCycleOfLength H 3`, `¬ HasPowerOfTwoCycle H`) and every root `r : W`, its BFS spanning tree
`T` has a tree edge `(x, T.parent x)` (`x ≠ r`) shared by **at least THREE pairwise distinct
non-tree chords** `(u₁, v₁), (u₂, v₂), (u₃, v₃)`, all 6 resulting cycles (3 fundamental cycles +
3 pairwise symmetric-difference cycles `|P_i| + |P_j| - 2 * s_{ij}`) existing in `H` and NONE
having length `2 ^ k` (`k ≥ 2`)! -/
theorem erdos64_open_frontier_three_chord_tree_overlap {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : MinDegreeAtLeast H 3)
    (hc3 : ¬ HasCycleOfLength H 3) (hno : ¬ HasPowerOfTwoCycle H) (r : W) :
    ∃ (T : RootedSpanningTree H) (x u₁ v₁ u₂ v₂ u₃ v₃ : W),
      T.root = r ∧ IsBFSTree T ∧ x ≠ r ∧
      (x ∈ treePath T u₁ v₁ ∧ T.parent x ∈ treePath T u₁ v₁) ∧
      (x ∈ treePath T u₂ v₂ ∧ T.parent x ∈ treePath T u₂ v₂) ∧
      (x ∈ treePath T u₃ v₃ ∧ T.parent x ∈ treePath T u₃ v₃) ∧
      (let P₁ := treePath T u₁ v₁
       let P₂ := treePath T u₂ v₂
       let P₃ := treePath T u₃ v₃
       let s₁₂ := (P₁.filter (fun z => z ∈ P₂)).length - 1
       let s₁₃ := (P₁.filter (fun z => z ∈ P₃)).length - 1
       let s₂₃ := (P₂.filter (fun z => z ∈ P₃)).length - 1
       1 ≤ s₁₂ ∧ 1 ≤ s₁₃ ∧ 1 ≤ s₂₃ ∧
       ∀ k : ℕ, 2 ≤ k →
         P₁.length ≠ 2 ^ k ∧ P₂.length ≠ 2 ^ k ∧ P₃.length ≠ 2 ^ k ∧
         P₁.length + P₂.length - 2 * s₁₂ ≠ 2 ^ k ∧
         P₁.length + P₃.length - 2 * s₁₃ ≠ 2 ^ k ∧
         P₂.length + P₃.length - 2 * s₂₃ ≠ 2 ^ k) := by
  have hc4 : ¬ HasCycleOfLength H 4 := fun h => hno ⟨4, ⟨2, by decide, by decide⟩, h⟩
  obtain ⟨T, hroot, hbfs, _⟩ := exists_bfs_spanning_tree H hconn r
  obtain ⟨x, u₁, v₁, u₂, v₂, u₃, v₃, hx_ne, _, _, _, _, _, _, hp1, hp2, hp3,
    hs12, hs13, hs23, hc1, hc2, hc3', hcm12, hcm13, hcm23⟩ :=
    exists_three_chords_sharing_tree_edge H hdeg hc3 hc4 T
  refine ⟨T, x, u₁, v₁, u₂, v₂, u₃, v₃, hroot, hbfs, hroot ▸ hx_ne, hp1, hp2, hp3,
    hs12, hs13, hs23, ?_⟩
  intro k hk
  refine ⟨fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hc1⟩,
    fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hc2⟩,
    fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hc3'⟩,
    fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hcm12⟩,
    fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hcm13⟩,
    fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hcm23⟩⟩

/-- **Ancestor-Spine Multi-Chord Ordering & Shared-Spine Bound for `Erdos64OpenFrontier` (Zero `sorry`s):**
In ANY connected triangle-free (`girth ≥ 5`) counterexample `H` to Erdős #64 (`δ(H) ≥ 3`,
`¬ HasCycleOfLength H 3`, `¬ HasPowerOfTwoCycle H`) and every root `r : W`, its BFS spanning tree
`T` contains a tree edge `(x, T.parent x)` (`x ≠ r`) shared by 3 distinct non-tree chords
`(u₁, v₁), (u₂, v₂), (u₃, v₃)` such that:
1. All three LCAs `w₁, w₂, w₃` are **strict ancestors of `x`**, totally ordered along the single
   ancestor spine `pathToRoot T x`,
2. Each chord crosses the subtree cut `Subtree(x)` (exactly one endpoint in `Subtree(x)`),
3. Every pair `(i, j)` satisfies the exact shared-spine lower bound
   `T.depth x - max (T.depth w_i) (T.depth w_j) ≤ s_{ij}`, AND none of the 6 resulting cycles
   (`P₁, P₂, P₃` and the 3 pairwise symmetric differences) has length `2 ^ k` (`k ≥ 2`)! -/
theorem erdos64_open_frontier_ancestor_spine {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : MinDegreeAtLeast H 3)
    (hc3 : ¬ HasCycleOfLength H 3) (hno : ¬ HasPowerOfTwoCycle H) (r : W) :
    ∃ (T : RootedSpanningTree H) (x u₁ v₁ u₂ v₂ u₃ v₃ : W),
      T.root = r ∧ IsBFSTree T ∧ x ≠ r ∧
      inTreeSubtree T (treeLCA T u₁ v₁) x ∧ T.depth (treeLCA T u₁ v₁) < T.depth x ∧
      inTreeSubtree T (treeLCA T u₂ v₂) x ∧ T.depth (treeLCA T u₂ v₂) < T.depth x ∧
      inTreeSubtree T (treeLCA T u₃ v₃) x ∧ T.depth (treeLCA T u₃ v₃) < T.depth x ∧
      (let P₁ := treePath T u₁ v₁
       let P₂ := treePath T u₂ v₂
       let P₃ := treePath T u₃ v₃
       let w₁ := treeLCA T u₁ v₁
       let w₂ := treeLCA T u₂ v₂
       let w₃ := treeLCA T u₃ v₃
       let s₁₂ := (P₁.filter (fun z => z ∈ P₂)).length - 1
       let s₁₃ := (P₁.filter (fun z => z ∈ P₃)).length - 1
       let s₂₃ := (P₂.filter (fun z => z ∈ P₃)).length - 1
       T.depth x - max (T.depth w₁) (T.depth w₂) ≤ s₁₂ ∧
       T.depth x - max (T.depth w₁) (T.depth w₃) ≤ s₁₃ ∧
       T.depth x - max (T.depth w₂) (T.depth w₃) ≤ s₂₃ ∧
       ∀ k : ℕ, 2 ≤ k →
         P₁.length ≠ 2 ^ k ∧ P₂.length ≠ 2 ^ k ∧ P₃.length ≠ 2 ^ k ∧
         P₁.length + P₂.length - 2 * s₁₂ ≠ 2 ^ k ∧
         P₁.length + P₃.length - 2 * s₁₃ ≠ 2 ^ k ∧
         P₂.length + P₃.length - 2 * s₂₃ ≠ 2 ^ k) := by
  have hc4 : ¬ HasCycleOfLength H 4 := fun h => hno ⟨4, ⟨2, by decide, by decide⟩, h⟩
  obtain ⟨T, hroot, hbfs, _⟩ := exists_bfs_spanning_tree H hconn r
  obtain ⟨x, u₁, v₁, u₂, v₂, u₃, v₃, hx_ne, _, _, _, _, _, _, ⟨hx1, hpx1⟩, ⟨hx2, hpx2⟩, ⟨hx3, hpx3⟩,
    _, _, _, hc1, hc2, hc3', hcm12, hcm13, hcm23⟩ :=
    exists_three_chords_sharing_tree_edge H hdeg hc3 hc4 T
  have ⟨_, hw1_anc, hw1_lt, _⟩ := tree_edge_chord_ancestor_spine T hx_ne hx1 hpx1
  have ⟨_, hw2_anc, hw2_lt, _⟩ := tree_edge_chord_ancestor_spine T hx_ne hx2 hpx2
  have ⟨_, hw3_anc, hw3_lt, _⟩ := tree_edge_chord_ancestor_spine T hx_ne hx3 hpx3
  have hsp12 := (shared_spine_length_ge_of_ancestor_lcas T hx_ne hx1 hpx1 hx2 hpx2).2
  have hsp13 := (shared_spine_length_ge_of_ancestor_lcas T hx_ne hx1 hpx1 hx3 hpx3).2
  have hsp23 := (shared_spine_length_ge_of_ancestor_lcas T hx_ne hx2 hpx2 hx3 hpx3).2
  refine ⟨T, x, u₁, v₁, u₂, v₂, u₃, v₃, hroot, hbfs, hroot ▸ hx_ne,
    hw1_anc, hw1_lt, hw2_anc, hw2_lt, hw3_anc, hw3_lt, hsp12, hsp13, hsp23, ?_⟩
  intro k hk
  refine ⟨fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hc1⟩,
    fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hc2⟩,
    fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hc3'⟩,
    fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hcm12⟩,
    fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hcm13⟩,
    fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hcm23⟩⟩

/-- **Root-Branch Cut Partition & Exact Shared-Length Barrier for `Erdos64OpenFrontier` (Zero `sorry`s):**
In ANY connected counterexample `H` to Erdős #64 (`¬ HasPowerOfTwoCycle H`) and any root `r : W`
of degree `3` (`H.degree r = 3`, as in every cubic core), the BFS spanning tree `T` rooted at `r`
admits a root child `x : W` (`x ≠ r ∧ T.parent x = r ∧ T.depth x = 1`) such that:
1. **Large Root-Branch Subtree:** `Fintype.card W - 1 ≤ 3 * |Subtree(x)|`,
2. **Universal Depth-0 LCA Lock:** Every pair `(u, v)` whose tree path traverses `(x, r)` has
   `treeLCA T u v = r`,
3. **Exact Shared-Length Identity & Non-Power-of-Two Barrier:** For ANY two distinct non-tree
   chords `(u₁, v₁), (u₂, v₂)` crossing the root-child cut (`u₁, u₂ ∈ Subtree(x)`,
   `v₁, v₂ ∉ Subtree(x)`), letting `P₁ = treePath T u₁ v₁`, `P₂ = treePath T u₂ v₂`,
   `s = (P₁.filter (· ∈ P₂)).length - 1`, `c_in = commonPrefixLen (downFromRoot T u₁) (downFromRoot T u₂)`,
   and `c_out = commonPrefixLen (downFromRoot T v₁) (downFromRoot T v₂)`:
   - `treeLCA T u₁ v₁ = r ∧ treeLCA T u₂ v₂ = r`,
   - `s = (c_in - 1) + (c_out - 1)` (with `2 ≤ c_in`, `1 ≤ c_out`),
   - Whenever `v₁, v₂` lie in different non-`x` root branches, **`s = 1 + commonPrefixLen ((downFromRoot T u₁).drop 2) ((downFromRoot T u₂).drop 2)`**,
   - AND for every `k ≥ 2`: `P₁.length ≠ 2 ^ k`, `P₂.length ≠ 2 ^ k`, and `P₁.length + P₂.length - 2 * s ≠ 2 ^ k`! -/
theorem erdos64_open_frontier_root_branch_cut {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected) (r : W) (hdeg_r : H.degree r = 3)
    (hno : ¬ HasPowerOfTwoCycle H) :
    ∃ (T : RootedSpanningTree H) (x : W),
      T.root = r ∧ IsBFSTree T ∧ x ≠ r ∧ T.parent x = r ∧ T.depth x = 1 ∧
      Fintype.card W - 1 ≤ 3 * (Finset.univ.filter (fun v => inTreeSubtree T x v)).card ∧
      (∀ u v : W, x ∈ treePath T u v → r ∈ treePath T u v → treeLCA T u v = r) ∧
      (∀ u₁ v₁ u₂ v₂ : W,
        H.Adj u₁ v₁ → u₁ ≠ T.parent v₁ → v₁ ≠ T.parent u₁ →
        H.Adj u₂ v₂ → u₂ ≠ T.parent v₂ → v₂ ≠ T.parent u₂ →
        ((u₁ ≠ u₂ ∨ v₁ ≠ v₂) ∧ (u₁ ≠ v₂ ∨ v₁ ≠ u₂)) →
        inTreeSubtree T x u₁ → ¬ inTreeSubtree T x v₁ →
        inTreeSubtree T x u₂ → ¬ inTreeSubtree T x v₂ →
        let P₁ := treePath T u₁ v₁
        let P₂ := treePath T u₂ v₂
        let s := (P₁.filter (fun z => z ∈ P₂)).length - 1
        let c_in := commonPrefixLen (downFromRoot T u₁) (downFromRoot T u₂)
        let c_out := commonPrefixLen (downFromRoot T v₁) (downFromRoot T v₂)
        treeLCA T u₁ v₁ = r ∧ treeLCA T u₂ v₂ = r ∧
        2 ≤ c_in ∧ 1 ≤ c_out ∧
        s = (c_in - 1) + (c_out - 1) ∧
        ((∀ y : W, T.depth y = 1 → ¬ (inTreeSubtree T y v₁ ∧ inTreeSubtree T y v₂)) →
          s = 1 + commonPrefixLen ((downFromRoot T u₁).drop 2) ((downFromRoot T u₂).drop 2)) ∧
        ∀ k : ℕ, 2 ≤ k →
          P₁.length ≠ 2 ^ k ∧ P₂.length ≠ 2 ^ k ∧ P₁.length + P₂.length - 2 * s ≠ 2 ^ k) := by
  have hcard2 : 2 ≤ Fintype.card W := by
    have hle : (H.neighborFinset r).card ≤ Fintype.card W := Finset.card_le_univ _
    have hdeg_eq : (H.neighborFinset r).card = 3 := hdeg_r
    omega
  obtain ⟨T, hroot, hbfs, _⟩ := exists_bfs_spanning_tree H hconn r
  have hdeg_T : H.degree T.root ≤ 3 := by rw [hroot, hdeg_r]
  obtain ⟨x, hx_ne, hx_par, hx_dep, hsub_bound⟩ :=
    exists_large_root_child_subtree H T hdeg_T hcard2
  refine ⟨T, x, hroot, hbfs, hroot ▸ hx_ne, hroot ▸ hx_par, hx_dep, hsub_bound, ?_, ?_⟩
  · intro u v hx_mem hr_mem
    have ⟨hlca, _⟩ := root_child_chord_lca_eq_root T hx_ne hx_par hx_mem (hroot.symm ▸ hr_mem)
    exact hlca.trans hroot
  · intro u₁ v₁ u₂ v₂ he₁ hnt₁a hnt₁b he₂ hnt₂a hnt₂b hdiff hu₁ hv₁ hu₂ hv₂
    dsimp only
    obtain ⟨hlca1, hlca2, hc_in, hc_out, hs_eq, hdiff_outer⟩ :=
      root_child_chord_exact_shared_len T hx_ne hx_par hu₁ hv₁ hu₂ hv₂
    have hshare : 2 ≤ ((treePath T u₁ v₁).filter (fun z => z ∈ treePath T u₂ v₂)).length := by
      omega
    obtain ⟨_, _, _, hc1, hc2, hcm⟩ :=
      bfs_two_chord_symmDiff_cycle T he₁ hnt₁a hnt₁b he₂ hnt₂a hnt₂b hdiff hshare
    refine ⟨hlca1.trans hroot, hlca2.trans hroot, hc_in, hc_out, hs_eq, hdiff_outer, ?_⟩
    intro k hk
    exact ⟨fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hc1⟩,
      fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hc2⟩,
      fun h => hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h ▸ hcm⟩⟩

/-- **$C_5$-Overlap Rigidity for `Erdos64OpenFrontier` (Zero `sorry`s):**
In ANY finite triangle-free subcubic counterexample `H` to Erdős #64 (`∀ v, H.degree v ≤ 3`,
`¬ HasCycleOfLength H 3`, `¬ HasPowerOfTwoCycle H` — in particular every triangle-free cubic
core in `Erdos64OpenFrontier`):
1. **Unique $\Theta(2, 3, 3)$ Pair Overlap:** Any two vertex-distinct 5-cycles `C₁, C₂` sharing
   at least one vertex (in particular, sharing an edge) MUST share an exact $P_2$ (3 vertices,
   2 edges) and form a 7-vertex $\Theta(2, 3, 3)$ subgraph (`IsTheta233 H u m w x₁ x₂ y₁ y₂`);
2. **Cluster Size `≤ 2`:** No third 5-cycle `C₃` (with vertex set distinct from both `C₁` and `C₂`)
   can share any vertex (or edge) with `C₁ ∪ C₂`!
Hence every connected component of overlapping 5-cycles in `H` has size **at most 2** (either an
isolated $C_5$ or a single $\Theta(2, 3, 3)$). -/
theorem erdos64_open_frontier_c5_overlap_le_two {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hsub : ∀ v : W, H.degree v ≤ 3)
    (hc3 : ¬ HasCycleOfLength H 3)
    (hno : ¬ HasPowerOfTwoCycle H) :
    (∀ C₁ C₂ : List W, IsFiveCycle H C₁ → IsFiveCycle H C₂ →
      (∃ x : W, x ∈ C₁ ∧ x ∈ C₂) → (∃ z ∈ C₂, z ∉ C₁) →
      ∃ u m w x₁ x₂ y₁ y₂ : W,
        IsTheta233 H u m w x₁ x₂ y₁ y₂ ∧
        (∀ z : W, z ∈ C₁ ↔ z ∈ ([u, m, w, x₁, x₂] : List W)) ∧
        (∀ z : W, z ∈ C₂ ↔ z ∈ ([u, m, w, y₁, y₂] : List W))) ∧
    (∀ C₁ C₂ C₃ : List W, IsFiveCycle H C₁ → IsFiveCycle H C₂ → IsFiveCycle H C₃ →
      (∃ z ∈ C₂, z ∉ C₁) → (∃ z ∈ C₃, z ∉ C₁) → (∃ z ∈ C₃, z ∉ C₂) →
      (∃ x : W, x ∈ C₁ ∧ x ∈ C₂) → (∃ x : W, x ∈ C₃ ∧ (x ∈ C₁ ∨ x ∈ C₂)) → False) := by
  have hc4 : ¬ HasCycleOfLength H 4 := fun h => hno (hasPowerOfTwoCycle_of_c4 h)
  have hc8 : ¬ HasCycleOfLength H 8 := fun h => hno (hasPowerOfTwoCycle_of_c8 h)
  refine ⟨fun C₁ C₂ hC₁ hC₂ hsh hdiff =>
      c5_overlap_theta233 H hsub hc3 hc4 hc8 hC₁ hC₂ hsh hdiff,
    fun C₁ C₂ C₃ hC₁ hC₂ hC₃ h12 h13 h23 hsh12 hsh3 =>
      c5_overlap_size_le_two H hsub hc3 hc4 hc8 hC₁ hC₂ hC₃ h12 h13 h23 hsh12 hsh3⟩

/-- **Hashimoto Complete-the-Square Spectral Exclusions for `Erdos64OpenFrontier` (Zero `sorry`s):**
For ANY finite nonempty $3$-regular counterexample `H` to Erdős #64 (`∀ v, H.degree v = 3`,
`¬ HasPowerOfTwoCycle H`), the Hashimoto complete-the-square polynomial certificate
(`hashimoto_complete_square_nonneg`) forces ALL of the following unconditional order lower bounds:
1. **Parametric General High-Girth Exclusion (`r ≥ 3`):** If `H` has girth `≥ 2^(r-1) + 1`, then
   `(2^(2^(r-1)) + 4)^2 ≤ (2^(2^(r-1) + 1) + 2) * |W|`;
2. **General Girth-`≥ 9` Exclusion:** If `H` has girth `≥ 9`, then **`132 ≤ |W|`**
   (unconditionally closing all $3$-regular girth-`≥ 9` graphs on `|W| ≤ 131`, in particular `≤ 130`);
3. **Unconditional Bipartite Cubic Exclusion (NO girth hypothesis!):** If `H` is bipartite, then
   **`24 ≤ |W|`** (unconditionally closing ALL bipartite $3$-regular graphs on `|W| ≤ 23`, in
   particular all girth-`≥ 6` bipartite cubic graphs on `|W| ≤ 22`);
4. **Parametric Bipartite High-Girth Exclusion (`r ≥ 3`):** If `H` is bipartite with girth
   `≥ 2^(r-1) + 1`, then `2 * (2^(2^(r-1)) + 4)^2 ≤ (2^(2^(r-1) + 1) + 2) * |W|`;
5. **Bipartite Girth-`≥ 10` Exclusion:** If `H` is bipartite with girth `≥ 10`, then
   **`264 ≤ |W|`** (unconditionally closing all bipartite $3$-regular girth-`≥ 10` graphs on
   `|W| ≤ 263`, in particular `≤ 262`). -/
theorem erdos64_open_frontier_hashimoto_high_girth {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hcubic : ∀ v : W, H.degree v = 3)
    (hno : ¬ HasPowerOfTwoCycle H) :
    (∀ r : ℕ, 3 ≤ r →
      (∀ c : ℕ, 3 ≤ c → c < 2 ^ (r - 1) + 1 → ¬ HasCycleOfLength H c) →
      (2 ^ (2 ^ (r - 1)) + 4) ^ 2 ≤ (2 ^ (2 ^ (r - 1) + 1) + 2) * Fintype.card W) ∧
    ((∀ c : ℕ, 3 ≤ c → c < 9 → ¬ HasCycleOfLength H c) → 132 ≤ Fintype.card W) ∧
    (IsBipartite H → 24 ≤ Fintype.card W) ∧
    (IsBipartite H → ∀ r : ℕ, 3 ≤ r →
      (∀ c : ℕ, 3 ≤ c → c < 2 ^ (r - 1) + 1 → ¬ HasCycleOfLength H c) →
      2 * (2 ^ (2 ^ (r - 1)) + 4) ^ 2 ≤ (2 ^ (2 ^ (r - 1) + 1) + 2) * Fintype.card W) ∧
    (IsBipartite H → (∀ c : ℕ, 3 ≤ c → c < 10 → ¬ HasCycleOfLength H c) →
      264 ≤ Fintype.card W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr hgirth
    by_contra hlt
    push Not at hlt
    have hcyc := cubic_girth_hashimoto_pow2_cycle H hcubic hr hgirth hlt
    exact hno ⟨2 ^ r, ⟨r, rfl, by omega⟩, hcyc⟩
  · intro hg9
    by_contra hlt
    exact hno (general_girth9_le130_has_pow2 H hcubic hg9 (by omega)).2
  · intro hbip
    by_contra hlt
    exact hno (bipartite_cubic_le23_has_pow2 H hbip hcubic (by omega))
  · intro hbip r hr hgirth
    by_contra hlt
    push Not at hlt
    have hcyc := bipartite_cubic_girth_hashimoto_pow2_cycle H hbip hcubic hr hgirth hlt
    exact hno ⟨2 ^ r, ⟨r, rfl, by omega⟩, hcyc⟩
  · intro hbip hg10
    by_contra hlt
    exact hno (bipartite_girth10_le262_has_pow2 H hbip hcubic hg10 (by omega)).2

/-- **Second-Octave `[2g, 3g)` Hashimoto-Lukács Trace-Sieve Exclusions for `Erdos64OpenFrontier`
(Zero `sorry`s, Zero Custom Axioms, Zero `native_decide`):**
For ANY finite nonempty $3$-regular counterexample `H` to Erdős #64 (`∀ v, H.degree v = 3`,
`¬ HasPowerOfTwoCycle H`), the second-octave topology-free non-backtracking walk sieve combined
with kernel-verified 2-square Lukács integer certificates (`checkLukacsCert`) forces:
1. **General Girth-`≥ 7` Exclusion:** If `H` has girth `≥ 7`, then **`32 ≤ |W|`**
   (unconditionally closing all $3$-regular girth-`≥ 7` graphs on `|W| ≤ 31`, in particular
   the McGee 7-cage on `24` vertices and the Coxeter graph on `28` vertices!);
2. **General Girth-`≥ 15` Exclusion:** If `H` has girth `≥ 15`, then **`2149 ≤ |W|`**
   (in particular `1678 ≤ |W|`, unconditionally closing all $3$-regular girth-`≥ 15` graphs on
   `|W| ≤ 2,148`);
3. **Bipartite Girth-`≥ 14` Exclusion:** If `H` is bipartite with girth `≥ 14`, then
   **`773 ≤ |W|`** (unconditionally closing all bipartite $3$-regular girth-`≥ 14` graphs on
   `|W| ≤ 772`). -/
theorem erdos64_open_frontier_second_octave_hashimoto {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hcubic : ∀ v : W, H.degree v = 3)
    (hno : ¬ HasPowerOfTwoCycle H) :
    ((∀ c : ℕ, 3 ≤ c → c < 7 → ¬ HasCycleOfLength H c) → 32 ≤ Fintype.card W) ∧
    ((∀ c : ℕ, 3 ≤ c → c < 15 → ¬ HasCycleOfLength H c) → 2149 ≤ Fintype.card W) ∧
    ((∀ c : ℕ, 3 ≤ c → c < 15 → ¬ HasCycleOfLength H c) → 1678 ≤ Fintype.card W) ∧
    (IsBipartite H → (∀ c : ℕ, 3 ≤ c → c < 14 → ¬ HasCycleOfLength H c) →
      773 ≤ Fintype.card W) := by
  have hno8 : ¬ HasCycleOfLength H 8 := fun h => hno (hasPowerOfTwoCycle_of_c8 h)
  have hno16 : ¬ HasCycleOfLength H 16 := fun h => hno ⟨16, isPowerOfTwo_sixteen, h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hg7
    by_contra hlt
    exact hno (general_girth7_le31_has_pow2 H hcubic hg7 hno8 (by omega)).2
  · intro hg15
    by_contra hlt
    exact hno (girth15_le2148_has_pow2 H hcubic hg15 hno16 (by omega)).2
  · intro hg15
    by_contra hlt
    exact hno (girth15_le1677_has_pow2 H hcubic hg15 hno16 (by omega)).2
  · intro hbip hg14
    by_contra hlt
    exact hno (bipartite_girth14_le772_has_pow2 H hbip hcubic hg14 hno16 (by omega)).2

/-- **Closed-Form Infinite Second-Octave Odd-Girth Exclusion for `Erdos64OpenFrontier`
(`∀ r ≥ 5`, Zero `sorry`s, Zero Custom Axioms, Zero `decide` Certificates):**
For EVERY finite nonempty $3$-regular counterexample `H` to Erdős #64 (`∀ v, H.degree v = 3`,
`¬ HasPowerOfTwoCycle H`) and EVERY `r ≥ 5`:
if `H` has girth `≥ 2 ^ (r - 1) - 1`, then
$$2^{2^{r-1} - 2r} < |W|$$
(beating the cubic Moore bound $3 \cdot 2^{2^{r-2} - 1}$ quadratically for all $r \ge 6$!). -/
theorem erdos64_open_frontier_second_octave_infinite_odd_girth {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hcubic : ∀ v : W, H.degree v = 3)
    (hno : ¬ HasPowerOfTwoCycle H)
    {r : ℕ} (hr : 5 ≤ r)
    (hgirth : ∀ c : ℕ, 3 ≤ c → c < 2 ^ (r - 1) - 1 → ¬ HasCycleOfLength H c) :
    2 ^ (2 ^ (r - 1) - 2 * r) < Fintype.card W := by
  have hno_half : ¬ HasCycleOfLength H (2 ^ (r - 1)) :=
    fun h => hno ⟨2 ^ (r - 1), ⟨r - 1, rfl, by omega⟩, h⟩
  by_contra hle
  push Not at hle
  exact hno (second_octave_infinite_odd_girth H hcubic hr hgirth hno_half hle).2

/-- **Non-Regular `δ(H) ≥ 3` Hermitian Spectral Exclusion for `Erdos64OpenFrontier`
(`∀ r ≥ 3`, Zero Regularity Assumption, Zero `sorry`s, Zero Custom Axioms, Zero `decide`):**
For EVERY finite nonempty counterexample `H` to Erdős #64 with `MinDegreeAtLeast H 3`
(completely non-regular — arbitrary degrees `≥ 3`!) and EVERY `r ≥ 3`:
if `H` has girth `≥ 2 ^ r - 1`, then
$$2^{2^{r-1}} \le |E(H)|.$$ -/
theorem erdos64_open_frontier_nonregular_hermitian_girth {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hdeg : MinDegreeAtLeast H 3)
    (hno : ¬ HasPowerOfTwoCycle H)
    {r : ℕ} (hr : 3 ≤ r)
    (hgirth : ∀ c : ℕ, 3 ≤ c → c < 2 ^ r - 1 → ¬ HasCycleOfLength H c) :
    2 ^ (2 ^ (r - 1)) ≤ H.edgeFinset.card := by
  by_contra hlt
  push Not at hlt
  exact hno (nonregular_girth_hermitian_pow2_cycle H hdeg hr hgirth hlt).2

/-- **Universal Average-Degree Bound on `Erdos64OpenFrontier`
(`erdos64_open_frontier_average_degree_lt`, Zero `sorry`s, Zero Custom Axioms, Zero `native_decide`):**
Every finite nonempty graph `H` satisfying the `Erdos64OpenFrontier` edge-minimality condition
(`∀ u v, H.Adj u v → min (H.degree u) (H.degree v) = 3`) unconditionally satisfies the sharp
universal average-degree bound
$$2 |E(H)| < 6 |W|$$
for ALL orders `|W|` and ALL girths! -/
theorem erdos64_open_frontier_average_degree_lt {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Nonempty W]
    (hedge3 : ∀ u v : W, H.Adj u v → min (H.degree u) (H.degree v) = 3) :
    2 * H.edgeFinset.card < 6 * Fintype.card W :=
  avg_degree_lt_six_of_min_deg_edge_eq_three H hedge3

/-- **BFS Layer-Pair / Tail Dyadic Even-Path Exclusion for `Erdos64OpenFrontier`
(`erdos64_open_frontier_no_bfs_layer_dyadic_path_interval`, Zero `sorry`s, Zero Custom Axioms):**
No counterexample `H` to Erdős #64 can contain a connected subgraph `B ≤ H` with root `r`,
layer `i`, and two distinct vertices `u ≠ v` at depth `i` joined in layers `≥ i` by simple paths
of every even length in `[2 * a, 4 * a + 2 * i]` (`a ≥ 1`). -/
theorem erdos64_open_frontier_no_bfs_layer_dyadic_path_interval {W : Type} [Fintype W] [DecidableEq W]
    (H B : SimpleGraph W) (hle : B ≤ H) (hconn : B.Connected)
    (hno : ¬ HasPowerOfTwoCycle H) (r u v : W) {i a : ℕ} (ha : 1 ≤ a)
    (hu : bfsLayerDist B hconn r u = i) (hv : bfsLayerDist B hconn r v = i) (huv : u ≠ v) :
    ¬ (∀ ℓ : ℕ, 2 * a ≤ ℓ → ℓ ≤ 4 * a + 2 * i → Even ℓ →
      ∃ p : B.Walk u v, p.IsPath ∧ p.length = ℓ ∧ ∀ x ∈ p.support, i ≤ bfsLayerDist B hconn r x) :=
  fun hpaths => hno (erdos64_of_bfs_layer_even_path_interval H B hle hconn r u v ha hu hv huv hpaths)

/-- **Direct Tail-Layer Dyadic Even-Path Exclusion for `Erdos64OpenFrontier`
(`erdos64_open_frontier_no_tail_layer_dyadic_path_interval`, Zero `sorry`s, Zero Custom Axioms):**
In any connected counterexample `H` to Erdős #64 (no bipartiteness or regularity assumption), no
root `r`, depth `i`, and distinct vertices `u ≠ v` at depth `i` can be joined in BFS layers `≥ i`
by simple paths of every even length in `[2 * a, 4 * a + 2 * i]` (`a ≥ 1`). -/
theorem erdos64_open_frontier_no_tail_layer_dyadic_path_interval {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected)
    (hno : ¬ HasPowerOfTwoCycle H) (r u v : W) {i a : ℕ} (ha : 1 ≤ a)
    (hu : bfsLayerDist H hconn r u = i) (hv : bfsLayerDist H hconn r v = i) (huv : u ≠ v) :
    ¬ (∀ ℓ : ℕ, 2 * a ≤ ℓ → ℓ ≤ 4 * a + 2 * i → Even ℓ →
      ∃ p : H.Walk u v, p.IsPath ∧ p.length = ℓ ∧ ∀ x ∈ p.support, i ≤ bfsLayerDist H hconn r x) :=
  fun hpaths => hno (erdos64_of_tail_layer_even_path_interval H hconn r u v ha hu hv huv hpaths)

/-- **Tail-Layer `+2`-Detour Chain Exclusion for `Erdos64OpenFrontier`
(`erdos64_open_frontier_no_tail_layer_plus2_detours`, Zero `sorry`s, Zero Custom Axioms):**
No connected counterexample `H` to Erdős #64 can contain a root `r`, depth `i`, distinct vertices
`u ≠ v` at depth `i`, and a `DetourChain` of base length `2 * a` (`a ≥ 1`) with `m ≥ a + i`
independent `+2`-detours staying in BFS layers `≥ i`. -/
theorem erdos64_open_frontier_no_tail_layer_plus2_detours {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected)
    (hno : ¬ HasPowerOfTwoCycle H) (r u v : W) {S : Set W} {i a m : ℕ}
    (ha : 1 ≤ a) (hm : a + i ≤ m)
    (hu : bfsLayerDist H hconn r u = i) (hv : bfsLayerDist H hconn r v = i) (huv : u ≠ v) :
    IsEmpty (DetourChain H (fun x => i ≤ bfsLayerDist H hconn r x) S u v m (2 * a)) :=
  ⟨fun C => hno (erdos64_of_tail_layer_plus2_detours H hconn r u v ha hm hu hv huv C)⟩

/-- **Tail-Layer `+4`-Detour Chain Exclusion for `Erdos64OpenFrontier`
(`erdos64_open_frontier_no_tail_layer_plus4_detours`, Zero `sorry`s, Zero Custom Axioms):**
In any connected counterexample `H` to Erdős #64 whose cycle lengths are all divisible by 4,
no distinct vertices `u ≠ v` at BFS depth `i` from root `r` can admit a `StepDetourChain` with
step `s = 4`, base length `ℓ₀`, and `m` independent `+4`-detours in layers `≥ i` with
`ℓ₀ + 2 * i ≤ 4 * m`. -/
theorem erdos64_open_frontier_no_tail_layer_plus4_detours {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected)
    (hno : ¬ HasPowerOfTwoCycle H) (r u v : W) {S : Set W} {i m ℓ₀ : ℕ}
    (hm : ℓ₀ + 2 * i ≤ 4 * m)
    (hu : bfsLayerDist H hconn r u = i) (hv : bfsLayerDist H hconn r v = i) (huv : u ≠ v)
    (hdiv4 : ∀ L : ℕ, HasCycleOfLength H L → 4 ∣ L) :
    IsEmpty (StepDetourChain H (fun x => i ≤ bfsLayerDist H hconn r x) S u v m 4 ℓ₀) :=
  ⟨fun C => hno (erdos64_of_tail_layer_plus4_detours H hconn r u v hm hu hv huv hdiv4 C)⟩

/-- **Unified Mod-2 / Mod-4 Tail-Layer Dichotomy Exclusion for `Erdos64OpenFrontier`
(`erdos64_open_frontier_tail_layer_dichotomy`, Zero `sorry`s, Zero Custom Axioms):**
No connected counterexample `H` to Erdős #64 can satisfy either branch of the tail-layer
`+2`/`+4`-detour dichotomy at any root `r`, BFS depth `i`, and distinct vertices `u ≠ v` at depth `i`. -/
theorem erdos64_open_frontier_tail_layer_dichotomy {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (hconn : H.Connected)
    (hno : ¬ HasPowerOfTwoCycle H) (r u v : W) {i : ℕ}
    (hu : bfsLayerDist H hconn r u = i) (hv : bfsLayerDist H hconn r v = i) (huv : u ≠ v) :
    ¬ ((∃ (S : Set W) (a m : ℕ), 1 ≤ a ∧ a + i ≤ m ∧
          Nonempty (DetourChain H (fun x => i ≤ bfsLayerDist H hconn r x) S u v m (2 * a))) ∨
       ((∀ L : ℕ, HasCycleOfLength H L → 4 ∣ L) ∧
          ∃ (S : Set W) (m ℓ₀ : ℕ), ℓ₀ + 2 * i ≤ 4 * m ∧
            Nonempty (StepDetourChain H (fun x => i ≤ bfsLayerDist H hconn r x) S u v m 4 ℓ₀))) :=
  fun hdich => hno (erdos64_of_tail_layer_dichotomy H hconn r u v hu hv huv hdich)

/-- **Longest Simple-Path Chord & Length Bounds for `Erdos64OpenFrontier`
(`erdos64_open_frontier_longest_path_bounds`, Zero `sorry`s, Zero Custom Axioms):**
In any finite counterexample `H` to Erdős #64 with `MinDegreeAtLeast H 3`, every longest simple
path `p = u :: t`:
1. has at least `6` vertices (edge-length `≥ 5`),
2. has at least `9` vertices (edge-length `≥ 8`) whenever `H` is triangle-free (`girth ≥ 5`), and
3. forbids every endpoint chord at head index `j` with `IsPowerOfTwo (j + 1)` and tail index `j`
   with `IsPowerOfTwo ((u :: t).length - j)`. -/
theorem erdos64_open_frontier_longest_path_bounds {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3) (hno : ¬ HasPowerOfTwoCycle H)
    {u : W} {t : List W} (hp : IsSimplePath H (u :: t))
    (hmax : ∀ q : List W, IsSimplePath H q → q.length ≤ (u :: t).length) :
    6 ≤ (u :: t).length ∧
    (¬ HasCycleOfLength H 3 → 9 ≤ (u :: t).length) ∧
    (∀ (j : ℕ) (hj : j < (u :: t).length),
      H.Adj u ((u :: t)[j]'hj) → ¬ IsPowerOfTwo (j + 1)) ∧
    (∀ (j : ℕ) (hj : j < (u :: t).length),
      H.Adj ((u :: t).getLast (List.cons_ne_nil u t)) ((u :: t)[j]'hj) →
      ¬ IsPowerOfTwo ((u :: t).length - j)) := by
  have hc4 : ¬ HasCycleOfLength H 4 := fun h => hno ⟨4, ⟨2, rfl, le_rfl⟩, h⟩
  have hc8 : ¬ HasCycleOfLength H 8 := fun h => hno ⟨8, ⟨3, rfl, by decide⟩, h⟩
  have hforb := longest_simplePath_endpoint_forbidden_indices H hno hp
  exact ⟨longest_simplePath_length_ge_six_of_c4_free H hdeg hc4 hp hmax,
         fun hc3 => longest_simplePath_length_ge_nine_of_girth5 H hdeg hc3 hc4 hc8 hp hmax,
         hforb.1, hforb.2⟩

end Erdos64
