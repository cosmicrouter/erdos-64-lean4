import Erdos64.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem #64 — Phase 2: Exact Small-$n$ Proofs (`SmallN.lean`)

Zero-`sorry` Lean 4 proofs of Erdős Problem #64 for all finite graphs with
$|V| \le 8$ (using Reiman cherry-counting, the Handshaking Lemma, and
neighborhood-disjointness expansion), complementing our `CaDiCaL` exact
`UNSAT` certificates for $n \in \{4, \dots, 11\}$.
-/

namespace Erdos64

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Any nonempty finite graph with minimum degree at least 3 has at least 4 vertices. -/
theorem card_ge_four_of_minDegree_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) : 4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := hne
  have h1 : 3 ≤ G.degree v := hdeg v
  have h2 : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

omit [DecidableEq V] in
/-- Vacuous case: Erdős #64 holds for all graphs with `|V| ≤ 3`. -/
theorem erdos64_of_card_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V ≤ 3) :
    HasPowerOfTwoCycle G := by
  have h4 := card_ge_four_of_minDegree_three G hne hdeg
  omega

/-- If `G` has no 4-cycle, then any two distinct vertices have at most 1 common neighbor. -/
theorem c4_free_common_neighbors_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc4 : ¬ HasCycleOfLength G 4) {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  by_contra h
  have h1 : 1 < (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
  rw [Finset.one_lt_card] at h1
  rcases h1 with ⟨w₁, hw₁, w₂, hw₂, hne⟩
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw₁ hw₂
  exact hc4 (hasCycleOfLength_four_of_two_common_neighbors huv hne hw₁.1 hw₁.2 hw₂.1 hw₂.2)

/-- **Reiman / Cherry-Counting Bound:**
If `G` has no 4-cycle, then `∑ v, deg(v) * (deg(v) - 1) ≤ |V| * (|V| - 1)`. -/
theorem c4_free_cherry_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc4 : ¬ HasCycleOfLength G 4) :
    ∑ v : V, G.degree v * (G.degree v - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  -- Define the set of ordered cherries (x, (u, v)) with u ≠ v and x ~ u, x ~ v
  let S : Finset (V × V × V) :=
    Finset.univ.filter fun t => t.2.1 ≠ t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2
  -- Lower count: fiber over the center vertex x
  have h_lower : S.card = ∑ x : V, G.degree x * (G.degree x - 1) := by
    have h1 : S.card = ∑ x : V, (S.filter fun t => t.1 = x).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp
      · intro x _ y _ hxy
        exact Finset.disjoint_left.mpr fun t ht1 ht2 =>
          hxy ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    -- Fiber over x is in bijection with (G.neighborFinset x).offDiag
    have hbij : (S.filter fun t => t.1 = x).card = (G.neighborFinset x).offDiag.card := by
      refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
      · intro t ht
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_offDiag, mem_neighborFinset]
        exact ⟨ht.1.2.1 |> fun h => ht.2 ▸ h, ht.1.2.2 |> fun h => ht.2 ▸ h, ht.1.1⟩
      · intro t₁ ht₁ t₂ ht₂ hEq
        simp only [Finset.mem_filter] at ht₁ ht₂
        exact Prod.ext (ht₁.2.trans ht₂.2.symm) hEq
      · intro p hp
        simp only [Finset.mem_offDiag, mem_neighborFinset] at hp
        refine ⟨(x, p), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hp.2.2, hp.1, hp.2.1⟩, trivial⟩
    rw [hbij, Finset.offDiag_card, card_neighborFinset_eq_degree]
    cases h : G.degree x with
    | zero => simp
    | succ d => simp [Nat.mul_succ, Nat.succ_mul]
  -- Upper count: fiber over ordered distinct pairs (u, v) in univ.offDiag
  have h_upper : S.card ≤ (Finset.univ : Finset V).offDiag.card := by
    have h1 : S.card = ∑ p ∈ (Finset.univ : Finset V).offDiag, (S.filter fun t => t.2 = p).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp only [S, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · intro ht
          exact ⟨t.2, ht.1, ht, rfl⟩
        · rintro ⟨_, _, ht, _⟩
          exact ht
      · intro p _ q _ hpq
        exact Finset.disjoint_left.mpr fun t ht1 ht2 =>
          hpq ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
    rw [h1]
    calc ∑ p ∈ (Finset.univ : Finset V).offDiag, (S.filter fun t => t.2 = p).card
        ≤ ∑ _p ∈ (Finset.univ : Finset V).offDiag, 1 := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
          have hbij : (S.filter fun t => t.2 = p).card ≤
              (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
            refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
            · intro t ht
              simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              simp only [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset]
              have h1' : G.Adj t.1 p.1 := ht.2 ▸ ht.1.2.1
              have h2' : G.Adj t.1 p.2 := ht.2 ▸ ht.1.2.2
              exact ⟨h1'.symm, h2'.symm⟩
            · intro t₁ ht₁ t₂ ht₂ hEq
              simp only [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
              exact Prod.ext hEq (ht₁.2.trans ht₂.2.symm)
          exact hbij.trans (c4_free_common_neighbors_le_one G hc4 hp)
      _ = (Finset.univ : Finset V).offDiag.card := by simp
  have hoff : (Finset.univ : Finset V).offDiag.card = Fintype.card V * (Fintype.card V - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ]
    cases Fintype.card V with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_succ]
      omega
  omega

/-- Every `C_4`-free finite nonempty graph with `δ(G) ≥ 3` has at least 7 vertices. -/
theorem card_ge_seven_of_c4_free_minDegree_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) (hc4 : ¬ HasCycleOfLength G 4) :
    7 ≤ Fintype.card V := by
  have hbound := c4_free_cherry_bound G hc4
  have hsum : 6 * Fintype.card V ≤ ∑ v : V, G.degree v * (G.degree v - 1) := by
    calc 6 * Fintype.card V
        = ∑ _v : V, 6 := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v * (G.degree v - 1) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hv : 3 ≤ G.degree v := hdeg v
          have h1 : 2 ≤ G.degree v - 1 := by omega
          exact Nat.mul_le_mul hv h1
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hle : 6 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := hsum.trans hbound
  have hle' : 6 ≤ Fintype.card V - 1 := by
    rw [mul_comm] at hle
    exact Nat.le_of_mul_le_mul_left hle hpos
  omega

/-- **Exact Proof for `|V| ≤ 6`:** Every finite nonempty graph with `δ(G) ≥ 3` and
`|V| ≤ 6` contains a 4-cycle (hence satisfies Erdős #64). -/
theorem erdos64_of_card_le_six (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V ≤ 6) :
    HasPowerOfTwoCycle G := by
  apply hasPowerOfTwoCycle_of_c4
  by_contra hc4
  have h7 := card_ge_seven_of_c4_free_minDegree_three G hne hdeg hc4
  omega

/-- **Exact Proof for `|V| = 7` (Cherry Counting + Handshaking Lemma):**
Every graph on 7 vertices with `δ(G) ≥ 3` contains a 4-cycle. -/
theorem has_c4_of_card_eq_seven (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V = 7) :
    HasCycleOfLength G 4 := by
  by_contra hc4
  have hbound := c4_free_cherry_bound G hc4
  rw [hcard] at hbound
  -- Every vertex must have degree * (degree - 1) = 6, hence degree = 3
  have hterm : ∀ v : V, 6 ≤ G.degree v * (G.degree v - 1) := by
    intro v
    have hv := hdeg v
    have h1 : 2 ≤ G.degree v - 1 := by omega
    exact Nat.mul_le_mul hv h1
  have hsum_eq : ∑ v : V, G.degree v * (G.degree v - 1) = ∑ _v : V, 6 := by
    have hge : ∑ _v : V, 6 ≤ ∑ v : V, G.degree v * (G.degree v - 1) :=
      Finset.sum_le_sum fun v _ => hterm v
    have h6 : ∑ _v : V, 6 = 42 := by simp [hcard]
    omega
  have hall_eq : ∀ v : V, G.degree v * (G.degree v - 1) = 6 := by
    intro v
    have := (Finset.sum_eq_sum_iff_of_le (fun u _ => hterm u)).mp hsum_eq.symm v (Finset.mem_univ v)
    exact this.symm
  have hall3 : ∀ v : V, G.degree v = 3 := by
    intro v
    have hv := hall_eq v
    have hge := hdeg v
    have hlt : G.degree v < 4 := by
      by_contra h4
      have h4' : 4 ≤ G.degree v := by omega
      have : 12 ≤ G.degree v * (G.degree v - 1) := Nat.mul_le_mul h4' (show 3 ≤ G.degree v - 1 by omega)
      omega
    omega
  -- Contradiction with the Handshaking Lemma: ∑ deg(v) = 21 is odd!
  have hshake := G.sum_degrees_eq_twice_card_edges
  have h21 : ∑ v : V, G.degree v = 21 := by
    calc ∑ v : V, G.degree v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hall3 v
      _ = 21 := by simp [hcard]
  omega

/-- **Exact Proof for `|V| ≤ 7`:** Every finite nonempty graph with `δ(G) ≥ 3` and
`|V| ≤ 7` contains a 4-cycle (hence satisfies Erdős #64). -/
theorem erdos64_of_card_le_seven (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V ≤ 7) :
    HasPowerOfTwoCycle G := by
  by_cases h7 : Fintype.card V = 7
  · exact hasPowerOfTwoCycle_of_c4 (has_c4_of_card_eq_seven G hdeg h7)
  · exact erdos64_of_card_le_six G hne hdeg (by omega)

/-- Any `C_4`-free graph on 8 vertices with `δ(G) ≥ 3` must be 3-regular. -/
theorem regular3_of_c4_free_card_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V = 8)
    (hc4 : ¬ HasCycleOfLength G 4) : ∀ v : V, G.degree v = 3 := by
  have hbound := c4_free_cherry_bound G hc4
  rw [hcard] at hbound
  -- No vertex can have degree ≥ 5: 5*4 + 7*6 = 62 > 56
  have hle4 : ∀ v : V, G.degree v ≤ 4 := by
    intro v
    by_contra h5
    have h5' : 5 ≤ G.degree v := by omega
    have hv20 : 20 ≤ G.degree v * (G.degree v - 1) :=
      Nat.mul_le_mul h5' (show 4 ≤ G.degree v - 1 by omega)
    have hrest : 42 ≤ ∑ u ∈ Finset.univ.erase v, G.degree u * (G.degree u - 1) := by
      have hcard_erase : (Finset.univ.erase v).card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
      calc 42 = ∑ _u ∈ Finset.univ.erase v, 6 := by simp [hcard_erase]
        _ ≤ ∑ u ∈ Finset.univ.erase v, G.degree u * (G.degree u - 1) :=
            Finset.sum_le_sum fun u _ =>
              Nat.mul_le_mul (hdeg u) (show 2 ≤ G.degree u - 1 by have := hdeg u; omega)
    have hsplit : ∑ u : V, G.degree u * (G.degree u - 1) =
        G.degree v * (G.degree v - 1) + ∑ u ∈ Finset.univ.erase v, G.degree u * (G.degree u - 1) :=
      (Finset.add_sum_erase Finset.univ (fun u => G.degree u * (G.degree u - 1))
        (Finset.mem_univ v)).symm
    omega
  -- At most one vertex can have degree 4: 2*12 + 6*6 = 60 > 56
  let F4 : Finset V := Finset.univ.filter fun v : V => G.degree v = 4
  have h_atmost_one_4 : F4.card ≤ 1 := by
    by_contra h2
    have h2' : 1 < F4.card := by omega
    rw [Finset.one_lt_card] at h2'
    rcases h2' with ⟨v₁, hv₁, v₂, hv₂, hne⟩
    simp only [F4, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    let S2 : Finset V := {v₁, v₂}
    have hS2_card : S2.card = 2 := Finset.card_pair hne
    have hrest_card : (Finset.univ \ S2).card = 6 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hS2_card]
    have hsplit : ∑ u : V, G.degree u * (G.degree u - 1) =
        (∑ u ∈ S2, G.degree u * (G.degree u - 1)) +
        (∑ u ∈ Finset.univ \ S2, G.degree u * (G.degree u - 1)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S2)]
    have hS2_sum : ∑ u ∈ S2, G.degree u * (G.degree u - 1) = 24 := by
      simp [S2, Finset.sum_pair hne, hv₁, hv₂]
    have hrest_sum : 36 ≤ ∑ u ∈ Finset.univ \ S2, G.degree u * (G.degree u - 1) := by
      calc 36 = ∑ _u ∈ Finset.univ \ S2, 6 := by simp [hrest_card]
        _ ≤ ∑ u ∈ Finset.univ \ S2, G.degree u * (G.degree u - 1) :=
            Finset.sum_le_sum fun u _ =>
              Nat.mul_le_mul (hdeg u) (show 2 ≤ G.degree u - 1 by have := hdeg u; omega)
    omega
  -- By Handshaking Lemma, ∑ deg(v) = 24 + #{deg = 4} must be even, so #{deg = 4} = 0!
  have hsum_deg : ∑ v : V, G.degree v = 24 + F4.card := by
    have hsplit : ∑ v : V, G.degree v =
        (∑ v ∈ F4, G.degree v) + (∑ v ∈ Finset.univ \ F4, G.degree v) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ F4)]
    have hF4 : ∑ v ∈ F4, G.degree v = 4 * F4.card := by
      calc ∑ v ∈ F4, G.degree v = ∑ _v ∈ F4, 4 :=
            Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = 4 * F4.card := by simp [mul_comm]
    have hrest : ∑ v ∈ Finset.univ \ F4, G.degree v = 3 * (8 - F4.card) := by
      have hrc : (Finset.univ \ F4).card = 8 - F4.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
      calc ∑ v ∈ Finset.univ \ F4, G.degree v = ∑ _v ∈ Finset.univ \ F4, 3 := by
            refine Finset.sum_congr rfl fun v hv => ?_
            simp only [F4, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hv
            have h3 := hdeg v
            have h4 := hle4 v
            omega
        _ = 3 * (8 - F4.card) := by simp [hrc, mul_comm]
    have hF4_le : F4.card ≤ 8 := by
      calc F4.card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ F4
        _ = 8 := by simp [hcard]
    omega
  have hshake := G.sum_degrees_eq_twice_card_edges
  have hF4_zero : F4.card = 0 := by omega
  intro v
  have hv_not : v ∉ F4 := by
    rw [Finset.card_eq_zero.mp hF4_zero]
    simp
  simp only [F4, Finset.mem_filter, Finset.mem_univ, true_and] at hv_not
  have h3 := hdeg v
  have h4 := hle4 v
  omega

/-- In a 3-regular `C_4`-free graph on 8 vertices, every vertex's neighborhood
contains at least one edge (i.e. every vertex lies in a triangle). -/
theorem exists_triangle_of_regular3_c4_free_card_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hcard : Fintype.card V = 8)
    (hc4 : ¬ HasCycleOfLength G 4) (v : V) :
    ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
  by_contra hno
  push Not at hno
  let Nv : Finset V := G.neighborFinset v
  let R : Finset V := Finset.univ \ insert v Nv
  have hv_not_mem : v ∉ Nv := by simp [Nv]
  have hNv_card : Nv.card = 3 := by rw [card_neighborFinset_eq_degree, hreg v]
  have hR_card : R.card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
      Finset.card_insert_of_notMem hv_not_mem, hNv_card]
  -- For each u ∈ Nv, its neighbors in R have cardinality ≥ 2
  have hNR_card : ∀ u ∈ Nv, 2 ≤ (G.neighborFinset u ∩ R).card := by
    intro u hu
    have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu
    have hsub : G.neighborFinset u ⊆ insert v (G.neighborFinset u ∩ R) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      by_cases hwv : w = v
      · exact Finset.mem_insert.mpr (Or.inl hwv)
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_inter, mem_neighborFinset]
        refine ⟨hw, ?_⟩
        rw [Finset.mem_sdiff, Finset.mem_insert]
        refine ⟨Finset.mem_univ w, ?_⟩
        rintro (rfl | hwNv)
        · exact hwv rfl
        · exact hno u w hvu ((mem_neighborFinset G v w).mp hwNv) hw
    have hle := Finset.card_le_card hsub
    have hle2 : (insert v (G.neighborFinset u ∩ R)).card ≤ (G.neighborFinset u ∩ R).card + 1 :=
      Finset.card_insert_le _ _
    have hdu : (G.neighborFinset u).card = 3 := by rw [card_neighborFinset_eq_degree, hreg u]
    omega
  -- The sets (G.neighborFinset u ∩ R) for u ∈ Nv are pairwise disjoint
  have hdisj : Set.PairwiseDisjoint (Nv : Set V) (fun u => G.neighborFinset u ∩ R) := by
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    rw [Finset.mem_inter, mem_neighborFinset] at hw₁ hw₂
    have hv1 : G.Adj v u₁ := (mem_neighborFinset G v u₁).mp hu₁
    have hv2 : G.Adj v u₂ := (mem_neighborFinset G v u₂).mp hu₂
    have hwv : w ≠ v := by
      intro hEq
      have hmem := hw₁.2
      rw [hEq, Finset.mem_sdiff, Finset.mem_insert] at hmem
      exact hmem.2 (Or.inl rfl)
    exact hc4 (hasCycleOfLength_four_of_two_common_neighbors hne hwv hw₁.1 hw₂.1 hv1.symm hv2.symm)
  -- Counting: 6 ≤ |⋃_{u ∈ Nv} (N(u) ∩ R)| ≤ |R| = 4, contradiction!
  have hbi : (Nv.biUnion fun u => G.neighborFinset u ∩ R).card =
      ∑ u ∈ Nv, (G.neighborFinset u ∩ R).card := Finset.card_biUnion hdisj
  have h6 : 6 ≤ ∑ u ∈ Nv, (G.neighborFinset u ∩ R).card := by
    calc 6 = ∑ _u ∈ Nv, 2 := by simp [hNv_card]
      _ ≤ ∑ u ∈ Nv, (G.neighborFinset u ∩ R).card := Finset.sum_le_sum hNR_card
  have hleR : (Nv.biUnion fun u => G.neighborFinset u ∩ R).card ≤ R.card := by
    refine Finset.card_le_card ?_
    intro w hw
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨_, _, hwR⟩
    exact (Finset.mem_inter.mp hwR).2
  omega

/-- **Exact Proof for `|V| = 8` (Cherry Counting + Handshaking + Triangle Partition):**
Every graph on 8 vertices with `δ(G) ≥ 3` contains a 4-cycle.
In a 3-regular `C_4`-free graph on 8 vertices, every vertex lies in a unique triangle,
partitioning `V` into disjoint 3-sets — contradicting `3 ∤ 8`! -/
theorem has_c4_of_card_eq_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V = 8) :
    HasCycleOfLength G 4 := by
  by_contra hc4
  have hreg := regular3_of_c4_free_card_eight G hdeg hcard hc4
  -- Define the triangle relation: v and w are in the same triangle
  let R (x y : V) : Prop := x = y ∨ (G.Adj x y ∧ ∃ z : V, G.Adj x z ∧ G.Adj y z)
  -- Key helper: in a 3-regular C_4-free graph, if a, b, c are all adjacent to v and a ~ b,
  -- then c cannot be adjacent to a or b (else C_4!).
  have hno_path2 : ∀ {v a b c : V}, G.Adj v a → G.Adj v b → G.Adj v c →
      G.Adj a b → G.Adj b c → a = c := by
    intro v a b c hva hvb hvc hab hbc
    by_contra hac
    exact hc4 (hasCycleOfLength_four_of_two_common_neighbors hac hvb.ne hva.symm hvc.symm hab hbc.symm)
  -- Every vertex v has a triangle class T(v) of exact cardinality 3
  let T (v : V) : Finset V := Finset.univ.filter fun w => R v w
  have hT_card : ∀ v : V, (T v).card = 3 := by
    intro v
    obtain ⟨a, b, hva, hvb, hab⟩ := exists_triangle_of_regular3_c4_free_card_eight G hreg hcard hc4 v
    have hEq : T v = {v, a, b} := by
      ext w
      simp only [T, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hvw, z, hvz, hwz⟩)
        · exact Or.inl rfl
        · -- w and z are two adjacent neighbors of v; since deg(v) = 3 and a ~ b in N(v),
          -- we must have {w, z} = {a, b} (otherwise a 3rd neighbor forms a path of length 2 in N(v)!)
          by_cases hwa : w = a
          · exact Or.inr (Or.inl hwa)
          · by_cases hwb : w = b
            · exact Or.inr (Or.inr hwb)
            · -- Then {a, b, w} = N(v), so z ∈ {a, b, w}
              have hNv' : ({a, b, w} : Finset V) = G.neighborFinset v := by
                apply Finset.eq_of_subset_of_card_le
                · intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rw [mem_neighborFinset]
                  rcases hx with rfl | rfl | rfl <;> assumption
                · rw [card_neighborFinset_eq_degree, hreg v]
                  have hab' : a ≠ b := hab.ne
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                  · simp [Ne.symm hwb]
                  · simp [hab', Ne.symm hwa]
              have hz_mem : z ∈ ({a, b, w} : Finset V) := by
                rw [hNv', mem_neighborFinset]; exact hvz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
              rcases hz_mem with rfl | rfl | rfl
              · exact absurd (hno_path2 hvb hva hvw hab.symm hwz.symm) (Ne.symm hwb)
              · exact absurd (hno_path2 hva hvb hvw hab hwz.symm) (Ne.symm hwa)
              · exact absurd hwz (G.loopless.irrefl z)
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨hva, b, hvb, hab⟩
        · exact Or.inr ⟨hvb, a, hva, hab.symm⟩
    rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hab.ne]
    · simp [hva.ne, hvb.ne]
  -- If w ∈ T v, then T w = T v (so the distinct classes T v partition univ!)
  have hT_eq : ∀ {v w : V}, w ∈ T v → T w = T v := by
    intro v w hw
    obtain ⟨a, b, hva, hvb, hab⟩ := exists_triangle_of_regular3_c4_free_card_eight G hreg hcard hc4 v
    have hcard_vab : ({v, a, b} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hab.ne]
      · simp [hva.ne, hvb.ne]
    have hTv : ({v, a, b} : Finset V) = T v := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [T, R, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨hva, b, hvb, hab⟩
        · exact Or.inr ⟨hvb, a, hva, hab.symm⟩
      · rw [hT_card v, hcard_vab]
    rw [← hTv] at hw ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hTv.symm
    · symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [T, R, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl
        · exact Or.inr ⟨hva.symm, b, hab, hvb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hab, v, hva.symm, hvb.symm⟩
      · rw [hT_card w, hcard_vab]
    · symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [T, R, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl
        · exact Or.inr ⟨hvb.symm, a, hab.symm, hva⟩
        · exact Or.inr ⟨hab.symm, v, hvb.symm, hva.symm⟩
        · exact Or.inl rfl
      · rw [hT_card w, hcard_vab]
  -- Partition univ by the image of T: 8 = |univ| = ∑ C ∈ image T univ, |C| = 3 * |image T univ|
  let P : Finset (Finset V) := Finset.univ.image T
  have hpart : (Finset.univ : Finset V) = P.biUnion id := by
    ext v
    simp only [P, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, id_eq, true_iff]
    refine ⟨T v, ⟨v, trivial, rfl⟩, ?_⟩
    simp [T, R]
  have hP_disj : Set.PairwiseDisjoint (P : Set (Finset V)) id := by
    intro C₁ hC₁ C₂ hC₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    simp only [P, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hC₁ hC₂
    rcases hC₁ with ⟨v₁, rfl⟩
    rcases hC₂ with ⟨v₂, rfl⟩
    exact hne ((hT_eq hw₁).symm.trans (hT_eq hw₂))
  have h8_eq : 8 = 3 * P.card := by
    calc 8 = (Finset.univ : Finset V).card := by rw [Finset.card_univ, hcard]
      _ = (P.biUnion id).card := by rw [hpart]
      _ = ∑ C ∈ P, C.card := Finset.card_biUnion hP_disj
      _ = ∑ _C ∈ P, 3 := by
          refine Finset.sum_congr rfl fun C hC => ?_
          simp only [P, Finset.mem_image, Finset.mem_univ, true_and] at hC
          rcases hC with ⟨v, rfl⟩
          exact hT_card v
      _ = 3 * P.card := by simp [mul_comm]
  omega

/-- **Exact Proof for `|V| ≤ 8`:** Every finite nonempty graph with `δ(G) ≥ 3` and
`|V| ≤ 8` contains a 4-cycle (hence satisfies Erdős #64). -/
theorem erdos64_of_card_le_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V ≤ 8) :
    HasPowerOfTwoCycle G := by
  by_cases h8 : Fintype.card V = 8
  · exact hasPowerOfTwoCycle_of_c4 (has_c4_of_card_eq_eight G hdeg h8)
  · exact erdos64_of_card_le_seven G hne hdeg (by omega)

/-- Helper lemma: any 4-vertex subset `R` in which every vertex has at least 2
neighbors inside `R` contains a 4-cycle. -/
theorem has_c4_of_subset_card_four_minDegree_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Finset V} (hR : R.card = 4)
    (hdegR : ∀ r ∈ R, 2 ≤ (G.neighborFinset r ∩ R).card) :
    HasCycleOfLength G 4 := by
  -- Pick r₁ ∈ R
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r₁, hr₁⟩ := hR_ne
  -- r₁ has at least 2 distinct neighbors r₂, r₃ ∈ R
  have h1_gt : 1 < (G.neighborFinset r₁ ∩ R).card := by have := hdegR r₁ hr₁; omega
  rw [Finset.one_lt_card] at h1_gt
  rcases h1_gt with ⟨r₂, hr₂_mem, r₃, hr₃_mem, h23⟩
  rw [Finset.mem_inter, mem_neighborFinset] at hr₂_mem hr₃_mem
  have h12 : G.Adj r₁ r₂ := hr₂_mem.1
  have h13 : G.Adj r₁ r₃ := hr₃_mem.1
  have hr₂ : r₂ ∈ R := hr₂_mem.2
  have hr₃ : r₃ ∈ R := hr₃_mem.2
  -- There is a 4th vertex r₄ ∈ R \ {r₁, r₂, r₃}
  let S3 : Finset V := {r₁, r₂, r₃}
  have hS3_card : S3.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12.ne, h13.ne]
  have hS3_sub : S3 ⊆ R := by
    intro x hx
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hdiff_card : (R \ S3).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS3_sub, hR, hS3_card]
  obtain ⟨r₄, hr₄_mem⟩ := Finset.card_pos.mp (show 0 < (R \ S3).card by omega)
  rw [Finset.mem_sdiff] at hr₄_mem
  have hr₄ : r₄ ∈ R := hr₄_mem.1
  have hr₄_not : r₄ ∉ S3 := hr₄_mem.2
  simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hr₄_not
  rcases hr₄_not with ⟨h41, h42, h43⟩
  -- R = {r₁, r₂, r₃, r₄}
  have hR_eq : R = {r₁, r₂, r₃, r₄} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [hR, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm h43]
      · simp [h23, Ne.symm h42]
      · simp [h12.ne, h13.ne, Ne.symm h41]
  -- r₄ has ≥ 2 neighbors in R, hence in {r₁, r₂, r₃}
  by_cases h42_adj : G.Adj r₄ r₂
  · by_cases h43_adj : G.Adj r₄ r₃
    · -- r₁ - r₂ - r₄ - r₃ - r₁ is a 4-cycle!
      exact hasCycleOfLength_four_of_two_common_neighbors (Ne.symm h41) h23 h12 h42_adj h13 h43_adj
    · -- r₄ is not adjacent to r₃, so its ≥ 2 neighbors in R must be r₁ and r₂!
      have h41_adj : G.Adj r₄ r₁ := by
        by_contra hno
        have hsub : G.neighborFinset r₄ ∩ R ⊆ {r₂} := by
          intro x hx
          rw [Finset.mem_inter, mem_neighborFinset, hR_eq] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl | rfl | rfl
          · exact absurd hx.1 hno
          · rfl
          · exact absurd hx.1 h43_adj
          · exact absurd hx.1 (G.loopless.irrefl x)
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle
        have := hdegR r₄ hr₄; omega
      -- Now r₃ has ≥ 2 neighbors in R, and r₃ ≁ r₄, so r₃ must be adjacent to r₁ and r₂!
      have h32_adj : G.Adj r₃ r₂ := by
        by_contra hno
        have hsub : G.neighborFinset r₃ ∩ R ⊆ {r₁} := by
          intro x hx
          rw [Finset.mem_inter, mem_neighborFinset, hR_eq] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hx.1 hno
          · exact absurd hx.1 (G.loopless.irrefl x)
          · exact absurd hx.1.symm h43_adj
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle
        have := hdegR r₃ hr₃; omega
      -- r₁ and r₂ share two common neighbors r₃ and r₄!
      exact hasCycleOfLength_four_of_two_common_neighbors h12.ne (Ne.symm h43) h13 h32_adj.symm h41_adj.symm h42_adj.symm
  · -- r₄ is not adjacent to r₂, so its ≥ 2 neighbors in R must be r₁ and r₃!
    have h41_adj : G.Adj r₄ r₁ := by
      by_contra hno
      have hsub : G.neighborFinset r₄ ∩ R ⊆ {r₃} := by
        intro x hx
        rw [Finset.mem_inter, mem_neighborFinset, hR_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.2 with rfl | rfl | rfl | rfl
        · exact absurd hx.1 hno
        · exact absurd hx.1 h42_adj
        · rfl
        · exact absurd hx.1 (G.loopless.irrefl x)
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      have := hdegR r₄ hr₄; omega
    have h43_adj : G.Adj r₄ r₃ := by
      by_contra hno
      have hsub : G.neighborFinset r₄ ∩ R ⊆ {r₁} := by
        intro x hx
        rw [Finset.mem_inter, mem_neighborFinset, hR_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.2 with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hx.1 h42_adj
        · exact absurd hx.1 hno
        · exact absurd hx.1 (G.loopless.irrefl x)
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      have := hdegR r₄ hr₄; omega
    -- Now r₂ has ≥ 2 neighbors in R, and r₂ ≁ r₄, so r₂ must be adjacent to r₁ and r₃!
    have h23_adj : G.Adj r₂ r₃ := by
      by_contra hno
      have hsub : G.neighborFinset r₂ ∩ R ⊆ {r₁} := by
        intro x hx
        rw [Finset.mem_inter, mem_neighborFinset, hR_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.2 with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hx.1 (G.loopless.irrefl x)
        · exact absurd hx.1 hno
        · exact absurd hx.1.symm h42_adj
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      have := hdegR r₂ hr₂; omega
    -- r₁ and r₃ share two common neighbors r₂ and r₄!
    exact hasCycleOfLength_four_of_two_common_neighbors h13.ne (Ne.symm h42) h12 h23_adj.symm h41_adj.symm h43_adj.symm

/-- **Exact Proof for `|V| = 9` (Handshaking + Neighborhood Expansion):**
Every graph on 9 vertices with `δ(G) ≥ 3` contains a 4-cycle.
(This reaches the exact theoretical ceiling of `C_4`-only forcing, since the
Petersen graph on 10 vertices is `C_4`-free with `δ = 3`.) -/
theorem has_c4_of_card_eq_nine (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V = 9) :
    HasCycleOfLength G 4 := by
  by_contra hc4
  -- Step 1: By Handshaking Lemma, not all 9 vertices can have degree 3 (9 * 3 = 27 is odd),
  -- so there exists a vertex v₀ with G.degree v₀ ≥ 4.
  have hex4 : ∃ v₀ : V, 4 ≤ G.degree v₀ := by
    by_contra hall
    push Not at hall
    have hall3 : ∀ v : V, G.degree v = 3 := fun v => by have := hdeg v; have := hall v; omega
    have h27 : ∑ v : V, G.degree v = 27 := by
      calc ∑ v : V, G.degree v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hall3 v
        _ = 27 := by simp [hcard]
    have hshake := G.sum_degrees_eq_twice_card_edges
    omega
  obtain ⟨v₀, hv₀⟩ := hex4
  let N : Finset V := G.neighborFinset v₀
  let R : Finset V := Finset.univ \ insert v₀ N
  have hv₀_not : v₀ ∉ N := by simp [N]
  have hN_card : 4 ≤ N.card := by rw [card_neighborFinset_eq_degree]; exact hv₀
  have hR_card : R.card = 8 - N.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
      Finset.card_insert_of_notMem hv₀_not]
    omega
  -- Step 2: Every u ∈ N has at most 1 neighbor inside N (else u, v₀ share 2 common neighbors -> C_4!)
  have hN_int_le1 : ∀ u ∈ N, (G.neighborFinset u ∩ N).card ≤ 1 := by
    intro u hu
    have hvu : G.Adj v₀ u := (mem_neighborFinset G v₀ u).mp hu
    exact c4_free_common_neighbors_le_one G hc4 hvu.ne.symm
  -- Step 3: Every u ∈ N has at least 1 neighbor in R (since deg(u) ≥ 3, 1 edge to v₀, ≤ 1 in N)
  have hNR_ge1 : ∀ u ∈ N, 1 ≤ (G.neighborFinset u ∩ R).card := by
    intro u hu
    have hsub : G.neighborFinset u ⊆ insert v₀ ((G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ R)) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      by_cases hwv : w = v₀
      · exact Finset.mem_insert.mpr (Or.inl hwv)
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_union]
        by_cases hwN : w ∈ N
        · exact Or.inl (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w).mpr hw, hwN⟩)
        · refine Or.inr (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w).mpr hw, ?_⟩)
          rw [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨Finset.mem_univ w, by rintro (rfl | h); exact hwv rfl; exact hwN h⟩
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_insert_le v₀ ((G.neighborFinset u ∩ N) ∪ (G.neighborFinset u ∩ R))
    have hle3 := Finset.card_union_le (G.neighborFinset u ∩ N) (G.neighborFinset u ∩ R)
    have hdu : 3 ≤ (G.neighborFinset u).card := by rw [card_neighborFinset_eq_degree]; exact hdeg u
    have hint := hN_int_le1 u hu
    omega
  -- Step 4: The sets (G.neighborFinset u ∩ R) for u ∈ N are pairwise disjoint
  have hdisj : Set.PairwiseDisjoint (N : Set V) (fun u => G.neighborFinset u ∩ R) := by
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    rw [Finset.mem_inter, mem_neighborFinset] at hw₁ hw₂
    have hv1 : G.Adj v₀ u₁ := (mem_neighborFinset G v₀ u₁).mp hu₁
    have hv2 : G.Adj v₀ u₂ := (mem_neighborFinset G v₀ u₂).mp hu₂
    have hwv : w ≠ v₀ := by
      intro hEq
      have hmem := hw₁.2
      rw [hEq, Finset.mem_sdiff, Finset.mem_insert] at hmem
      exact hmem.2 (Or.inl rfl)
    exact hc4 (hasCycleOfLength_four_of_two_common_neighbors hne hwv hw₁.1 hw₂.1 hv1.symm hv2.symm)
  -- Step 5: |N| ≤ ∑_{u ∈ N} |N(u) ∩ R| = |⋃ (N(u) ∩ R)| ≤ |R| = 8 - |N|
  -- Therefore |N| = 4 and |R| = 4!
  have hbi : (N.biUnion fun u => G.neighborFinset u ∩ R).card =
      ∑ u ∈ N, (G.neighborFinset u ∩ R).card := Finset.card_biUnion hdisj
  have hgeN : N.card ≤ ∑ u ∈ N, (G.neighborFinset u ∩ R).card := by
    calc N.card = ∑ _u ∈ N, 1 := by simp
      _ ≤ ∑ u ∈ N, (G.neighborFinset u ∩ R).card := Finset.sum_le_sum hNR_ge1
  have hleR : (N.biUnion fun u => G.neighborFinset u ∩ R).card ≤ R.card := by
    refine Finset.card_le_card ?_
    intro w hw
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨_, _, hwR⟩
    exact (Finset.mem_inter.mp hwR).2
  have hR4 : R.card = 4 := by omega
  -- Step 6: Every r ∈ R has at most 1 neighbor in N (since the sets N(u) ∩ R are pairwise disjoint!)
  have hRN_le1 : ∀ r ∈ R, (G.neighborFinset r ∩ N).card ≤ 1 := by
    intro r hr
    by_contra hgt
    have h1 : 1 < (G.neighborFinset r ∩ N).card := by omega
    rw [Finset.one_lt_card] at h1
    rcases h1 with ⟨u₁, hu₁, u₂, hu₂, hne⟩
    rw [Finset.mem_inter, mem_neighborFinset] at hu₁ hu₂
    have hdis := hdisj hu₁.2 hu₂.2 hne
    exact Finset.disjoint_left.mp hdis
      (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₁ r).mpr hu₁.1.symm, hr⟩)
      (Finset.mem_inter.mpr ⟨(mem_neighborFinset G u₂ r).mpr hu₂.1.symm, hr⟩)
  -- Step 7: Therefore every r ∈ R has at least 2 neighbors inside R (since r ≁ v₀ and |N(r) ∩ N| ≤ 1)
  have hdegR : ∀ r ∈ R, 2 ≤ (G.neighborFinset r ∩ R).card := by
    intro r hr
    have hrv₀ : ¬ G.Adj r v₀ := by
      intro hadj
      have hmem : r ∈ N := (mem_neighborFinset G v₀ r).mpr hadj.symm
      rw [Finset.mem_sdiff, Finset.mem_insert] at hr
      exact hr.2 (Or.inr hmem)
    have hsub : G.neighborFinset r ⊆ (G.neighborFinset r ∩ N) ∪ (G.neighborFinset r ∩ R) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_union]
      by_cases hwN : w ∈ N
      · exact Or.inl (Finset.mem_inter.mpr ⟨(mem_neighborFinset G r w).mpr hw, hwN⟩)
      · refine Or.inr (Finset.mem_inter.mpr ⟨(mem_neighborFinset G r w).mpr hw, ?_⟩)
        rw [Finset.mem_sdiff, Finset.mem_insert]
        refine ⟨Finset.mem_univ w, ?_⟩
        rintro (rfl | h)
        · exact hrv₀ hw
        · exact hwN h
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_union_le (G.neighborFinset r ∩ N) (G.neighborFinset r ∩ R)
    have hdr : 3 ≤ (G.neighborFinset r).card := by rw [card_neighborFinset_eq_degree]; exact hdeg r
    have h1 := hRN_le1 r hr
    omega
  -- Step 8: Apply our 4-vertex lemma to R -> C_4!
  exact hc4 (has_c4_of_subset_card_four_minDegree_two G hR4 hdegR)

/-- **Exact Proof for `|V| ≤ 9`:** Every finite nonempty graph with `δ(G) ≥ 3` and
`|V| ≤ 9` contains a 4-cycle (hence satisfies Erdős #64). -/
theorem erdos64_of_card_le_nine (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V ≤ 9) :
    HasPowerOfTwoCycle G := by
  by_cases h9 : Fintype.card V = 9
  · exact hasPowerOfTwoCycle_of_c4 (has_c4_of_card_eq_nine G hdeg h9)
  · exact erdos64_of_card_le_eight G hne hdeg (by omega)

end Erdos64
