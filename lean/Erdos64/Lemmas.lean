import Erdos64.Defs
import Erdos64.SmallN
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Erdős Problem #64 — Phase 3: Structural Graph-Theoretic Lemmas (`Lemmas.lean`)

Zero-`sorry` Lean 4 formalizations of core structural reductions and cycle-forcing
lemmas toward Erdős Problem #64:

1. **Connected Component Reduction (`erdos64_of_connected`):**
   It suffices to prove Erdős #64 for connected graphs.
2. **Edge-Minimal Counterexample Theorem (`exists_edge_minimal_counterexample`):**
   Any counterexample contains an edge-minimal counterexample in which every edge
   has at least one endpoint of degree 3 (so vertices of degree ≥ 4 form an
   independent set).
3. **High Minimum-Degree `C_4` Forcing (`has_c4_of_high_minDegree`):**
   Any finite nonempty graph with `MinDegreeAtLeast G d` and `Fintype.card V ≤ d * (d - 1)`
   contains a `C_4` (and hence satisfies Erdős #64).
4. **Longest-Path Endpoint Lemma (`longest_path_neighbors_on_path`):**
   In any finite graph, every neighbor of an endpoint of a maximum-length simple
   path lies on that path.
5. **8-Cycle & Chordal-Cycle Forcing Lemmas:**
   - `hasCycleOfLength_eight_of_vertices`
   - `hasCycleOfLength_eight_of_two_paths_len4`
   - `has_c4_of_c6_with_antipodal_chord`
   - `has_c4_and_c8_of_c10_with_chord3`
-/

namespace Erdos64

open SimpleGraph Finset

section ConnectedReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Lifting a cycle from an induced subgraph `G.induce S` back to `G`. -/
theorem hasCycleOfLength_of_induce {G : SimpleGraph V} {S : Set V} {len : ℕ}
    (h : HasCycleOfLength (G.induce S) len) : HasCycleOfLength G len := by
  rcases h with ⟨v, p, hp_cyc, hp_len⟩
  let emb : G.induce S ↪g G := Embedding.induce S
  refine ⟨emb v, p.map emb.toHom, hp_cyc.map emb.injective, ?_⟩
  rw [Walk.length_map]
  exact hp_len

omit [Fintype V] [DecidableEq V] in
/-- Lifting a power-of-two cycle from an induced subgraph `G.induce S` back to `G`. -/
theorem hasPowerOfTwoCycle_of_induce {G : SimpleGraph V} {S : Set V}
    (h : HasPowerOfTwoCycle (G.induce S)) : HasPowerOfTwoCycle G := by
  rcases h with ⟨len, hpow, hcyc⟩
  exact ⟨len, hpow, hasCycleOfLength_of_induce hcyc⟩

omit [DecidableEq V] in
/-- **Connected Component Degree Preservation:**
In any finite graph `G` with `MinDegreeAtLeast G d`, restricting `G` to the
connected component of any vertex `v₀` preserves every vertex's degree. -/
theorem component_induce_degree_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (v₀ : V) (C : Set V) (hC : C = {u | G.Reachable v₀ u})
    [DecidablePred (· ∈ C)] (u : C) :
    (G.induce C).degree u = G.degree u.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : C) _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ hEq
    exact Subtype.ext hEq
  · intro x hx
    rw [mem_neighborFinset] at hx
    have hxC : x ∈ C := by
      rw [hC]
      have hu : G.Reachable v₀ u.1 := hC ▸ u.2
      exact hu.trans hx.reachable
    refine ⟨⟨x, hxC⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    exact hx

omit [Fintype V] in
/-- The induced subgraph on the connected component of `v₀` is connected. -/
theorem component_induce_connected (G : SimpleGraph V) (v₀ : V) :
    (G.induce {u | G.Reachable v₀ u}).Connected := by
  have : Nonempty {u | G.Reachable v₀ u} := ⟨⟨v₀, Reachable.refl v₀⟩⟩
  refine Connected.mk fun a b => ?_
  have hab : G.Reachable a.1 b.1 := a.2.symm.trans b.2
  obtain ⟨p⟩ := hab
  -- Every vertex on the walk `p` from `a.1` to `b.1` is reachable from `v₀`
  have hmem : ∀ x ∈ p.support, x ∈ {u | G.Reachable v₀ u} := by
    intro x hx
    exact a.2.trans (p.takeUntil x hx).reachable
  exact ⟨p.induce {u | G.Reachable v₀ u} hmem⟩

/-- **Connected Component Reduction:**
If Erdős #64 holds for all connected finite nonempty graphs with `δ(G) ≥ 3`,
then Erdős #64 holds for all finite nonempty graphs with `δ(G) ≥ 3`. -/
theorem erdos64_of_connected
    (hconn : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Nonempty W → H.Connected → MinDegreeAtLeast H 3 → HasPowerOfTwoCycle H) :
    Erdos64Conjecture := by
  intro V _ _ G _ hne hdeg
  classical
  obtain ⟨v₀⟩ := hne
  let C : Set V := {u | G.Reachable v₀ u}
  have hneC : Nonempty C := ⟨⟨v₀, Reachable.refl v₀⟩⟩
  have hconnC : (G.induce C).Connected := component_induce_connected G v₀
  have hdegC : MinDegreeAtLeast (G.induce C) 3 := by
    intro u
    rw [component_induce_degree_eq G v₀ C rfl u]
    exact hdeg u.1
  exact hasPowerOfTwoCycle_of_induce (hconn C (G.induce C) hneC hconnC hdegC)

end ConnectedReduction

section EdgeMinimalCounterexample

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting a single edge between two vertices of degree ≥ 4 preserves `MinDegreeAtLeast · 3`. -/
theorem minDegree_three_delete_edge_of_deg_ge_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) {u v : V} (hu : 4 ≤ G.degree u) (hv : 4 ≤ G.degree v) :
    let H := G.deleteEdges {s(u, v)}
    MinDegreeAtLeast H 3 := by
  intro H w
  have hcard : G.degree w ≤ H.degree w + 1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    by_cases hwu : w = u
    · subst hwu
      have hsub : G.neighborFinset w ⊆ insert v (H.neighborFinset w) := by
        intro x hx
        rw [mem_neighborFinset] at hx
        by_cases hxv : x = v
        · exact Finset.mem_insert.mpr (Or.inl hxv)
        · apply Finset.mem_insert_of_mem
          rw [mem_neighborFinset]
          refine ⟨hx, ?_⟩
          simp [hxv, hx.ne.symm]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · by_cases hwv : w = v
      · subst hwv
        have hsub : G.neighborFinset w ⊆ insert u (H.neighborFinset w) := by
          intro x hx
          rw [mem_neighborFinset] at hx
          by_cases hxu : x = u
          · exact Finset.mem_insert.mpr (Or.inl hxu)
          · apply Finset.mem_insert_of_mem
            rw [mem_neighborFinset]
            refine ⟨hx, ?_⟩
            simp [hxu, hx.ne.symm]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · have hsub : G.neighborFinset w ⊆ H.neighborFinset w := by
          intro x hx
          rw [mem_neighborFinset] at hx ⊢
          refine ⟨hx, ?_⟩
          simp [hwu, hwv]
        exact (Finset.card_le_card hsub).trans (Nat.le_succ _)
  by_cases hwu : w = u
  · subst hwu; omega
  · by_cases hwv : w = v
    · subst hwv; omega
    · have hsub : G.neighborFinset w ⊆ H.neighborFinset w := by
        intro x hx
        rw [mem_neighborFinset] at hx ⊢
        refine ⟨hx, ?_⟩
        simp [hwu, hwv]
      have hle : G.degree w ≤ H.degree w := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      exact (hdeg w).trans hle

/-- **Edge-Minimal Counterexample Lemma:**
If `G` is a counterexample to Erdős #64 (`MinDegreeAtLeast G 3` and `¬ HasPowerOfTwoCycle G`),
then there exists a spanning subgraph `H ≤ G` which is still a counterexample AND in which
every edge has at least one endpoint of degree exactly 3 (i.e., vertices of degree ≥ 4 form
an independent set in `H`). -/
theorem exists_edge_minimal_counterexample (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hno : ¬ HasPowerOfTwoCycle G) :
    ∃ (H : SimpleGraph V), ∃ (_ : DecidableRel H.Adj),
      H ≤ G ∧ MinDegreeAtLeast H 3 ∧ ¬ HasPowerOfTwoCycle H ∧
      ∀ u v : V, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3 := by
  classical
  -- Strong induction on the number of edges of H
  suffices h : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m → H ≤ G → MinDegreeAtLeast H 3 → ¬ HasPowerOfTwoCycle H →
      ∃ (H' : SimpleGraph V), ∃ (_ : DecidableRel H'.Adj),
        H' ≤ G ∧ MinDegreeAtLeast H' 3 ∧ ¬ HasPowerOfTwoCycle H' ∧
        ∀ u v : V, H'.Adj u v → H'.degree u = 3 ∨ H'.degree v = 3 by
    exact h G.edgeFinset.card G rfl le_rfl hdeg hno
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H _ hm hHG hHdeg hHno
    by_cases hcrit : ∀ u v : V, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3
    · exact ⟨H, inferInstance, hHG, hHdeg, hHno, hcrit⟩
    · push Not at hcrit
      rcases hcrit with ⟨u, v, huv, hu3, hv3⟩
      have hu4 : 4 ≤ H.degree u := by have := hHdeg u; omega
      have hv4 : 4 ≤ H.degree v := by have := hHdeg v; omega
      let H' := H.deleteEdges {s(u, v)}
      have hH'le : H' ≤ H := SimpleGraph.deleteEdges_le _
      have hH'deg : MinDegreeAtLeast H' 3 :=
        minDegree_three_delete_edge_of_deg_ge_four H hHdeg hu4 hv4
      have hH'no : ¬ HasPowerOfTwoCycle H' := fun hc => hHno (hasPowerOfTwoCycle_mono hH'le hc)
      have hlt : H'.edgeFinset.card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro e he
          rw [mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono hH'le he
        · intro hEq
          have hmem : s(u, v) ∈ H.edgeFinset := mem_edgeFinset.mpr huv
          rw [← hEq, mem_edgeFinset] at hmem
          exact hmem.2 ⟨Set.mem_singleton _, huv.ne⟩
      exact ih H'.edgeFinset.card hlt H' rfl (hH'le.trans hHG) hH'deg hH'no

end EdgeMinimalCounterexample

section HighMinDegreeForcing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **High Minimum-Degree `C_4` Forcing Theorem:**
Every finite nonempty graph with `MinDegreeAtLeast G d` and `Fintype.card V ≤ d * (d - 1)`
contains a 4-cycle (hence satisfies Erdős #64).
For example: `d = 3` proves `|V| ≤ 6`; `d = 4` proves `|V| ≤ 12`; `d = 5` proves `|V| ≤ 20`;
in general, `δ(G) > (1 + √(4n - 3)) / 2` forces `C_4`. -/
theorem has_c4_of_high_minDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) {d : ℕ} (hdeg : MinDegreeAtLeast G d)
    (hcard : Fintype.card V ≤ d * (d - 1)) :
    HasCycleOfLength G 4 := by
  by_contra hc4
  have hbound := c4_free_cherry_bound G hc4
  have hsum : d * (d - 1) * Fintype.card V ≤ ∑ v : V, G.degree v * (G.degree v - 1) := by
    calc d * (d - 1) * Fintype.card V
        = ∑ _v : V, d * (d - 1) := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v * (G.degree v - 1) := by
          refine Finset.sum_le_sum fun v _ => ?_
          exact Nat.mul_le_mul (hdeg v) (Nat.sub_le_sub_right (hdeg v) 1)
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hle : Fintype.card V * (d * (d - 1)) ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [mul_comm]
    exact hsum.trans hbound
  have hle' : d * (d - 1) ≤ Fintype.card V - 1 := Nat.le_of_mul_le_mul_left hle hpos
  omega

/-- Corollary: any finite nonempty graph with `MinDegreeAtLeast G d` and `|V| ≤ d * (d - 1)`
satisfies Erdős #64. -/
theorem erdos64_of_high_minDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) {d : ℕ} (hdeg : MinDegreeAtLeast G d)
    (hcard : Fintype.card V ≤ d * (d - 1)) :
    HasPowerOfTwoCycle G :=
  hasPowerOfTwoCycle_of_c4 (has_c4_of_high_minDegree G hne hdeg hcard)

end HighMinDegreeForcing

section LongestPathLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- **Longest-Path Endpoint Lemma:**
If `p : G.Walk u v` is a simple path whose length is maximal among all simple paths
in `G`, then EVERY neighbor `w` of `u` lies in `p.support`. -/
theorem longest_path_start_neighbors_on_path (G : SimpleGraph V)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hmax : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    {w : V} (hwu : G.Adj w u) :
    w ∈ p.support := by
  by_contra hnot
  have hq : (Walk.cons hwu p).IsPath := Walk.IsPath.cons hp hnot
  have hle := hmax w v (Walk.cons hwu p) hq
  simp only [Walk.length_cons] at hle
  omega

omit [Fintype V] [DecidableEq V] in
/-- Symmetric statement for the end vertex `v` of a maximum-length simple path. -/
theorem longest_path_end_neighbors_on_path (G : SimpleGraph V)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hmax : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length)
    {w : V} (hvw : G.Adj v w) :
    w ∈ p.support := by
  have hrev_max : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.reverse.length := by
    intro a b q hq
    rw [Walk.length_reverse]
    exact hmax a b q hq
  have hmem := longest_path_start_neighbors_on_path G p.reverse hp.reverse hrev_max hvw.symm
  rwa [Walk.support_reverse, List.mem_reverse] at hmem

omit [DecidableEq V] in
/-- Every finite nonempty graph contains a simple path of maximum length. -/
theorem exists_longest_path (G : SimpleGraph V) (hne : Nonempty V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
      ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
  -- The length of any simple path is strictly less than Fintype.card V
  let S : Set ℕ := {k | ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧ q.length = k}
  have hSne : S.Nonempty := by
    obtain ⟨v₀⟩ := hne
    exact ⟨0, v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨a, b, q, hq, rfl⟩
    have hlen : q.support.length ≤ Fintype.card V := hq.support_nodup.length_le_card
    have hsupp : q.support.length = q.length + 1 := Walk.length_support q
    omega
  have hmem_sup : sSup S ∈ S := Nat.sSup_mem hSne hSbdd
  rcases hmem_sup with ⟨u, v, p, hp, hplen⟩
  refine ⟨u, v, p, hp, fun a b q hq => ?_⟩
  rw [hplen]
  exact le_csSup hSbdd ⟨a, b, q, hq, rfl⟩

end LongestPathLemma

section CycleAndChordLemmas

/-- **Explicit 8-Cycle Constructor:**
Eight pairwise distinct vertices `v₀, ..., v₇` connected in a ring form a
`Walk.IsCycle` of length 8. -/
theorem hasCycleOfLength_eight_of_vertices {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h45 : G.Adj v₄ v₅) (h56 : G.Adj v₅ v₆) (h67 : G.Adj v₆ v₇) (h70 : G.Adj v₇ v₀)
    (hnodup : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] : List V).Nodup) :
    HasCycleOfLength G 8 := by
  let q : G.Walk v₁ v₀ :=
    .cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.cons h67 (.cons h70 .nil))))))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    have hperm : q.support.Perm [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] := by
      change [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₀].Perm [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
      exact List.perm_append_singleton v₀ [v₁, v₂, v₃, v₄, v₅, v₆, v₇]
    exact hperm.nodup_iff.mpr hnodup
  have hnotmem : s(v₀, v₁) ∉ q.edges := by
    have h0 : v₀ ∉ ([v₁, v₂, v₃, v₄, v₅, v₆, v₇] : List V) := (List.nodup_cons.mp hnodup).1
    have h1 : v₁ ∉ ([v₂, v₃, v₄, v₅, v₆, v₇] : List V) :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
    intro hmem
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0 h1
    rcases hmem with (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩) |
      (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩) |
      (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩) |
      (⟨ha, hb⟩ | ⟨ha, hb⟩)
    all_goals simp_all
  refine ⟨v₀, .cons h01 q, ⟨⟨⟨?_⟩, ?_⟩, ?_⟩, rfl⟩
  · exact List.nodup_cons.mpr ⟨hnotmem, hq_path.edges_nodup⟩
  · intro h; cases h
  · exact hq_path.support_nodup

/-- **Theta-Graph Length-4 Lemma:**
Two internally disjoint paths of length 4 between `u` and `v` force an 8-cycle
(hence satisfy Erdős #64). -/
theorem hasPowerOfTwoCycle_of_two_paths_len4 {V : Type*} {G : SimpleGraph V}
    {u v a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (ha0 : G.Adj u a₁) (ha1 : G.Adj a₁ a₂) (ha2 : G.Adj a₂ a₃) (ha3 : G.Adj a₃ v)
    (hb0 : G.Adj u b₁) (hb1 : G.Adj b₁ b₂) (hb2 : G.Adj b₂ b₃) (hb3 : G.Adj b₃ v)
    (hnodup : ([u, a₁, a₂, a₃, v, b₃, b₂, b₁] : List V).Nodup) :
    HasPowerOfTwoCycle G :=
  hasPowerOfTwoCycle_of_c8
    (hasCycleOfLength_eight_of_vertices ha0 ha1 ha2 ha3 hb3.symm hb2.symm hb1.symm hb0.symm hnodup)

/-- **Chordal `C_6` Lemma:**
A 6-cycle `v₀ - v₁ - v₂ - v₃ - v₄ - v₅ - v₀` with an antipodal chord `v₀ ~ v₃`
forces a 4-cycle (hence satisfies Erdős #64). -/
theorem has_c4_of_c6_with_antipodal_chord {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ _v₄ _v₅ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h03 : G.Adj v₀ v₃)
    (h02 : v₀ ≠ v₂) (h13 : v₁ ≠ v₃) :
    HasCycleOfLength G 4 :=
  hasCycleOfLength_four_of_vertices h01 h12 h23 h03.symm h02 h13

/-- **Chordal `C_10` Lemma:**
A 10-cycle `v₀ - v₁ - ... - v₉ - v₀` with a distance-3 chord `v₀ ~ v₃` forces
BOTH a 4-cycle (`v₀ - v₁ - v₂ - v₃ - v₀`) AND an 8-cycle (`v₀ - v₃ - v₄ - ... - v₉ - v₀`). -/
theorem has_c4_and_c8_of_c10_with_chord3 {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h56 : G.Adj v₅ v₆)
    (h67 : G.Adj v₆ v₇) (h78 : G.Adj v₇ v₈) (h89 : G.Adj v₈ v₉) (h90 : G.Adj v₉ v₀)
    (hchord : G.Adj v₀ v₃)
    (hnodup : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List V).Nodup) :
    HasCycleOfLength G 4 ∧ HasCycleOfLength G 8 := by
  have hsub8 : ([v₀, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List V).Nodup := by
    have hsub : ([v₀, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List V).Sublist
        [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] :=
      .cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))
    exact hnodup.sublist hsub
  have h02 : v₀ ≠ v₂ := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    exact hnodup.1.2.1
  have h13 : v₁ ≠ v₃ := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    exact hnodup.2.1.2.1
  exact ⟨hasCycleOfLength_four_of_vertices h01 h12 h23 hchord.symm h02 h13,
         hasCycleOfLength_eight_of_vertices hchord h34 h45 h56 h67 h78 h89 h90 hsub8⟩

end CycleAndChordLemmas

section MooreAndCutVertex

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Explicit `min (H.degree u) (H.degree v) = 3` corollary of edge-minimality. -/
theorem edge_minimal_min_deg_eq_three (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3)
    (hcrit : ∀ u v : V, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3)
    {u v : V} (huv : H.Adj u v) :
    min (H.degree u) (H.degree v) = 3 := by
  have hu := hdeg u
  have hv := hdeg v
  rcases hcrit u v huv with h | h <;> omega

/-- **Moore Bound for Girth ≥ 5:**
Every nonempty finite graph with `MinDegreeAtLeast G d` that is both triangle-free
(`∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c`) and `C_4`-free satisfies
`d * d + 1 ≤ Fintype.card V`. (For `d = 3`, this gives `10 ≤ |V|`.) -/
theorem moore_bound_girth5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) {d : ℕ} (hdeg : MinDegreeAtLeast G d)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hc4 : ¬ HasCycleOfLength G 4) :
    d * d + 1 ≤ Fintype.card V := by
  obtain ⟨v₀⟩ := hne
  let N : Finset V := G.neighborFinset v₀
  let R : Finset V := Finset.univ \ insert v₀ N
  have hv₀_not : v₀ ∉ N := by simp [N]
  have hN_ge : d ≤ N.card := by rw [card_neighborFinset_eq_degree]; exact hdeg v₀
  -- Every u ∈ N has no neighbors inside N (triangle-free!), so ≥ d - 1 neighbors in R
  have hNR_ge : ∀ u ∈ N, d - 1 ≤ (G.neighborFinset u ∩ R).card := by
    intro u hu
    have hvu : G.Adj v₀ u := (mem_neighborFinset G v₀ u).mp hu
    have hsub : G.neighborFinset u ⊆ insert v₀ (G.neighborFinset u ∩ R) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      by_cases hwv : w = v₀
      · exact Finset.mem_insert.mpr (Or.inl hwv)
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_inter, mem_neighborFinset]
        refine ⟨hw, ?_⟩
        rw [Finset.mem_sdiff, Finset.mem_insert]
        refine ⟨Finset.mem_univ w, ?_⟩
        rintro (rfl | hwN)
        · exact hwv rfl
        · exact htri v₀ u w hvu hw ((mem_neighborFinset G v₀ w).mp hwN)
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_insert_le v₀ (G.neighborFinset u ∩ R)
    have hdu : d ≤ (G.neighborFinset u).card := by rw [card_neighborFinset_eq_degree]; exact hdeg u
    omega
  -- The sets (G.neighborFinset u ∩ R) for u ∈ N are pairwise disjoint (C_4-free!)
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
  -- Count: N.card * (d - 1) ≤ |⋃ (N(u) ∩ R)| ≤ |R|
  have hbi : (N.biUnion fun u => G.neighborFinset u ∩ R).card =
      ∑ u ∈ N, (G.neighborFinset u ∩ R).card := Finset.card_biUnion hdisj
  have hR_ge : N.card * (d - 1) ≤ R.card := by
    have hsum : N.card * (d - 1) ≤ ∑ u ∈ N, (G.neighborFinset u ∩ R).card := by
      calc N.card * (d - 1) = ∑ _u ∈ N, (d - 1) := by simp
        _ ≤ ∑ u ∈ N, (G.neighborFinset u ∩ R).card := Finset.sum_le_sum hNR_ge
    have hleR : (N.biUnion fun u => G.neighborFinset u ∩ R).card ≤ R.card := by
      refine Finset.card_le_card ?_
      intro w hw
      rw [Finset.mem_biUnion] at hw
      rcases hw with ⟨_, _, hwR⟩
      exact (Finset.mem_inter.mp hwR).2
    omega
  -- |V| = 1 + |N| + |R| ≥ 1 + d + d * (d - 1) = d * d + 1
  have hV_eq : Fintype.card V = 1 + N.card + R.card := by
    have hsub : insert v₀ N ⊆ Finset.univ := Finset.subset_univ _
    have hcard_sdiff : R.card = Fintype.card V - (insert v₀ N).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hins : (insert v₀ N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀_not
    have hle : (insert v₀ N).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_le_card hsub
    omega
  have hmul : d * (d - 1) ≤ N.card * (d - 1) := Nat.mul_le_mul_right (d - 1) hN_ge
  cases d with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel] at hmul hR_ge
    have hsq : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by rw [Nat.mul_succ]
    omega

/-- **Exact Girth-≥ 5 Theorem on `|V| = 10` (Petersen 8-Cycle Theorem, Zero `sorry`s):**
Every triangle-free, `C_4`-free graph on 10 vertices with `δ(G) ≥ 3` contains an 8-cycle
`v₀ - a - a₁ - b₁ - c₁ - a₂ - b₂ - b - v₀`. -/
theorem has_c8_of_girth5_card_eq_ten (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V = 10)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hc4 : ¬ HasCycleOfLength G 4) :
    HasCycleOfLength G 8 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  let N : Finset V := G.neighborFinset v₀
  let R : Finset V := Finset.univ \ insert v₀ N
  have hv₀_not : v₀ ∉ N := by simp [N]
  have hN_ge : 3 ≤ N.card := by rw [card_neighborFinset_eq_degree]; exact hdeg v₀
  -- Every u ∈ N has ≥ 2 neighbors in R, and these sets are pairwise disjoint
  have hNR_ge : ∀ u ∈ N, 2 ≤ (G.neighborFinset u ∩ R).card := by
    intro u hu
    have hvu : G.Adj v₀ u := (mem_neighborFinset G v₀ u).mp hu
    have hsub : G.neighborFinset u ⊆ insert v₀ (G.neighborFinset u ∩ R) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      by_cases hwv : w = v₀
      · exact Finset.mem_insert.mpr (Or.inl hwv)
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_inter, mem_neighborFinset]
        refine ⟨hw, ?_⟩
        rw [Finset.mem_sdiff, Finset.mem_insert]
        refine ⟨Finset.mem_univ w, ?_⟩
        rintro (rfl | hwN)
        · exact hwv rfl
        · exact htri v₀ u w hvu hw ((mem_neighborFinset G v₀ w).mp hwN)
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_insert_le v₀ (G.neighborFinset u ∩ R)
    have hdu : 3 ≤ (G.neighborFinset u).card := by rw [card_neighborFinset_eq_degree]; exact hdeg u
    omega
  have hdisj : Set.PairwiseDisjoint (N : Set V) (fun u => G.neighborFinset u ∩ R) := by
    intro u₁ hu₁ u₂ hu₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    rw [Finset.mem_inter, mem_neighborFinset] at hw₁ hw₂
    have hv1 : G.Adj v₀ u₁ := (mem_neighborFinset G v₀ u₁).mp hu₁
    have hv2 : G.Adj v₀ u₂ := (mem_neighborFinset G v₀ u₂).mp hu₂
    have hwv : w ≠ v₀ := by
      intro hEq; have hmem := hw₁.2
      rw [hEq, Finset.mem_sdiff, Finset.mem_insert] at hmem; exact hmem.2 (Or.inl rfl)
    exact hc4 (hasCycleOfLength_four_of_two_common_neighbors hne hwv hw₁.1 hw₂.1 hv1.symm hv2.symm)
  have hbi : (N.biUnion fun u => G.neighborFinset u ∩ R).card =
      ∑ u ∈ N, (G.neighborFinset u ∩ R).card := Finset.card_biUnion hdisj
  have hR_card : R.card = 9 - N.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
      Finset.card_insert_of_notMem hv₀_not]
    omega
  have hleR : (N.biUnion fun u => G.neighborFinset u ∩ R).card ≤ R.card := by
    refine Finset.card_le_card ?_
    intro w hw; rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨_, _, hwR⟩; exact (Finset.mem_inter.mp hwR).2
  have hsum_ge : 2 * N.card ≤ ∑ u ∈ N, (G.neighborFinset u ∩ R).card := by
    calc 2 * N.card = ∑ _u ∈ N, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ N, (G.neighborFinset u ∩ R).card := Finset.sum_le_sum hNR_ge
  -- Therefore |N| = 3, |R| = 6, and every u ∈ N has |N(u) ∩ R| = 2!
  have hN3 : N.card = 3 := by omega
  have hR6 : R.card = 6 := by omega
  have hNR_eq2 : ∀ u ∈ N, (G.neighborFinset u ∩ R).card = 2 := by
    have hsum6 : ∑ u ∈ N, (G.neighborFinset u ∩ R).card = ∑ _u ∈ N, 2 := by
      have : ∑ _u ∈ N, 2 = 6 := by simp [hN3]
      omega
    intro u hu
    exact ((Finset.sum_eq_sum_iff_of_le hNR_ge).mp hsum6.symm u hu).symm
  -- Extract the 3 distinct vertices a, b, c of N
  obtain ⟨a, b, c, hab, hac, hbc, hN_eq⟩ := Finset.card_eq_three.mp hN3
  have haN : a ∈ N := by rw [hN_eq]; simp
  have hbN : b ∈ N := by rw [hN_eq]; simp
  have hcN : c ∈ N := by rw [hN_eq]; simp
  have hva : G.Adj v₀ a := (mem_neighborFinset G v₀ a).mp haN
  have hvb : G.Adj v₀ b := (mem_neighborFinset G v₀ b).mp hbN
  have hvc : G.Adj v₀ c := (mem_neighborFinset G v₀ c).mp hcN
  -- Extract the 3 disjoint pairs Ra = {a₁, a₂}, Rb = {b₁, b₂}, Rc = {c₁, c₂}
  let Ra := G.neighborFinset a ∩ R
  let Rb := G.neighborFinset b ∩ R
  let Rc := G.neighborFinset c ∩ R
  have hR_eq : R = Ra ∪ Rb ∪ Rc := by
    have hbi_eq : (N.biUnion fun u => G.neighborFinset u ∩ R) = R :=
      Finset.eq_of_subset_of_card_le
        (fun w hw => by rw [Finset.mem_biUnion] at hw; rcases hw with ⟨_, _, hwR⟩; exact (Finset.mem_inter.mp hwR).2)
        (by omega)
    rw [← hbi_eq, hN_eq]
    ext x; simp [Ra, Rb, Rc]
  -- Key helper: for any x ∈ R_u (u ∈ {a, b, c}), x has at most 1 neighbor in each R_w (w ≠ u)
  -- and NO neighbors in {v₀, w (w ≠ u)} or R_u itself! So x has EXACTLY 1 neighbor in each other R_w!
  have h_adj_other : ∀ {u w₁ w₂ : V}, u ∈ N → w₁ ∈ N → w₂ ∈ N →
      u ≠ w₁ → u ≠ w₂ → w₁ ≠ w₂ →
      ∀ x ∈ G.neighborFinset u ∩ R,
      ∃ y ∈ G.neighborFinset w₁ ∩ R, G.Adj x y := by
    intro u w₁ w₂ hu hw₁ hw₂ hu1 hu2 h12 x hx
    have hux : G.Adj u x := ((mem_neighborFinset G u x).mp (Finset.mem_inter.mp hx).1)
    have hxR : x ∈ R := (Finset.mem_inter.mp hx).2
    have hN_uw : N = {u, w₁, w₂} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [hN3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h12]
        · simp [hu1, hu2]
    -- x cannot be adjacent to v₀, w₁, w₂, or any z ∈ R_u
    have hsub : G.neighborFinset x ⊆ insert u ((G.neighborFinset x ∩ (G.neighborFinset w₁ ∩ R)) ∪
        (G.neighborFinset x ∩ (G.neighborFinset w₂ ∩ R))) := by
      intro z hz
      rw [mem_neighborFinset] at hz
      by_cases hzu : z = u
      · exact Finset.mem_insert.mpr (Or.inl hzu)
      · apply Finset.mem_insert_of_mem
        -- z cannot be v₀ (since x ∈ R)
        have hzv₀ : z ≠ v₀ := by
          intro hEq; subst hEq
          have : x ∈ N := (mem_neighborFinset G z x).mpr hz.symm
          rw [Finset.mem_sdiff, Finset.mem_insert] at hxR; exact hxR.2 (Or.inr this)
        -- z cannot be in N (since z ≠ u and x ∉ R_z by disjointness!)
        have hzN : z ∉ N := by
          intro hzN
          have hdis := hdisj hu hzN (Ne.symm hzu)
          exact Finset.disjoint_left.mp hdis hx (Finset.mem_inter.mpr ⟨(mem_neighborFinset G z x).mpr hz.symm, hxR⟩)
        -- Therefore z ∈ R = R_u ∪ R_{w₁} ∪ R_{w₂}
        have hzR : z ∈ R := by
          rw [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨Finset.mem_univ z, by rintro (rfl | h); exact hzv₀ rfl; exact hzN h⟩
        -- z cannot be in R_u (else triangle u - x - z!)
        have hz_not_Ru : z ∉ G.neighborFinset u ∩ R := by
          intro hmem
          have huz : G.Adj u z := (mem_neighborFinset G u z).mp (Finset.mem_inter.mp hmem).1
          exact htri u x z hux hz huz
        -- Since R = biUnion over N = {u, w₁, w₂}, z must lie in R_{w₁} or R_{w₂}
        have hbi_eq : (N.biUnion fun t => G.neighborFinset t ∩ R) = R :=
          Finset.eq_of_subset_of_card_le
            (fun y hy => by rw [Finset.mem_biUnion] at hy; rcases hy with ⟨_, _, hyR⟩; exact (Finset.mem_inter.mp hyR).2)
            (by omega)
        rw [← hbi_eq, hN_uw, Finset.mem_biUnion] at hzR
        rcases hzR with ⟨t, ht, hzt⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact absurd hzt hz_not_Ru
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x z).mpr hz, hzt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(mem_neighborFinset G x z).mpr hz, hzt⟩)
    -- Also |N(x) ∩ R_{w₂}| ≤ 1 (else x and w₂ share 2 common neighbors -> C_4!)
    have hxw₂_ne : x ≠ w₂ := by
      intro hEq; subst hEq; rw [Finset.mem_sdiff, Finset.mem_insert] at hxR; exact hxR.2 (Or.inr hw₂)
    have hle_w2 : (G.neighborFinset x ∩ (G.neighborFinset w₂ ∩ R)).card ≤ 1 := by
      calc (G.neighborFinset x ∩ (G.neighborFinset w₂ ∩ R)).card
          ≤ (G.neighborFinset x ∩ G.neighborFinset w₂).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_left)
        _ ≤ 1 := c4_free_common_neighbors_le_one G hc4 hxw₂_ne
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_insert_le u
      ((G.neighborFinset x ∩ (G.neighborFinset w₁ ∩ R)) ∪
        (G.neighborFinset x ∩ (G.neighborFinset w₂ ∩ R)))
    have hle3 := Finset.card_union_le (G.neighborFinset x ∩ (G.neighborFinset w₁ ∩ R))
        (G.neighborFinset x ∩ (G.neighborFinset w₂ ∩ R))
    have hdx : 3 ≤ (G.neighborFinset x).card := by rw [card_neighborFinset_eq_degree]; exact hdeg x
    have hpos : 0 < (G.neighborFinset x ∩ (G.neighborFinset w₁ ∩ R)).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_inter, mem_neighborFinset] at hy
    exact ⟨y, hy.2, hy.1⟩
  -- Now construct the explicit 8-cycle v₀ - a - a₁ - b₁ - c₁ - a₂ - b₂ - b - v₀!
  obtain ⟨a₁, ha₁_mem⟩ := Finset.card_pos.mp (show 0 < Ra.card by rw [hNR_eq2 a haN]; omega)
  obtain ⟨b₁, hb₁_mem, ha₁b₁⟩ := h_adj_other haN hbN hcN hab hac hbc a₁ ha₁_mem
  obtain ⟨c₁, hc₁_mem, hb₁c₁⟩ := h_adj_other hbN hcN haN hbc hab.symm hac.symm b₁ hb₁_mem
  obtain ⟨a₂, ha₂_mem, hc₁a₂⟩ := h_adj_other hcN haN hbN hac.symm hbc.symm hab c₁ hc₁_mem
  obtain ⟨b₂, hb₂_mem, ha₂b₂⟩ := h_adj_other haN hbN hcN hab hac hbc a₂ ha₂_mem
  -- Check pairwise distinctness of [v₀, a, a₁, b₁, c₁, a₂, b₂, b]:
  have ha₁a₂ : a₁ ≠ a₂ := by
    intro hEq; subst hEq; exact htri a₁ b₁ c₁ ha₁b₁ hb₁c₁ hc₁a₂.symm
  have hb₁b₂ : b₁ ≠ b₂ := by
    intro hEq; subst hEq; exact htri b₁ c₁ a₂ hb₁c₁ hc₁a₂ ha₂b₂.symm
  have hmem_ne_v₀ : ∀ {x : V}, x ∈ R → v₀ ≠ x := by
    intro x hx hEq; subst hEq; rw [Finset.mem_sdiff, Finset.mem_insert] at hx; exact hx.2 (Or.inl rfl)
  have hmem_ne_N : ∀ {u x : V}, u ∈ N → x ∈ R → u ≠ x := by
    intro u x hu hx hEq; subst hEq; rw [Finset.mem_sdiff, Finset.mem_insert] at hx; exact hx.2 (Or.inr hu)
  have hdisj_ne : ∀ {u w x y : V}, u ∈ N → w ∈ N → u ≠ w →
      x ∈ G.neighborFinset u ∩ R → y ∈ G.neighborFinset w ∩ R → x ≠ y := by
    intro u w x y hu hw huw hx hy hEq; subst hEq
    exact Finset.disjoint_left.mp (hdisj hu hw huw) hx hy
  have ha₁R : a₁ ∈ R := (Finset.mem_inter.mp ha₁_mem).2
  have hb₁R : b₁ ∈ R := (Finset.mem_inter.mp hb₁_mem).2
  have hc₁R : c₁ ∈ R := (Finset.mem_inter.mp hc₁_mem).2
  have ha₂R : a₂ ∈ R := (Finset.mem_inter.mp ha₂_mem).2
  have hb₂R : b₂ ∈ R := (Finset.mem_inter.mp hb₂_mem).2
  have hnodup : ([v₀, a, a₁, b₁, c₁, a₂, b₂, b] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨hva.ne, hmem_ne_v₀ ha₁R, hmem_ne_v₀ hb₁R, hmem_ne_v₀ hc₁R,
              hmem_ne_v₀ ha₂R, hmem_ne_v₀ hb₂R, hvb.ne⟩,
            ⟨hmem_ne_N haN ha₁R, hmem_ne_N haN hb₁R, hmem_ne_N haN hc₁R,
              hmem_ne_N haN ha₂R, hmem_ne_N haN hb₂R, hab⟩,
            ⟨hdisj_ne haN hbN hab ha₁_mem hb₁_mem, hdisj_ne haN hcN hac ha₁_mem hc₁_mem,
              ha₁a₂, hdisj_ne haN hbN hab ha₁_mem hb₂_mem, (hmem_ne_N hbN ha₁R).symm⟩,
            ⟨hdisj_ne hbN hcN hbc hb₁_mem hc₁_mem, hdisj_ne hbN haN hab.symm hb₁_mem ha₂_mem,
              hb₁b₂, (hmem_ne_N hbN hb₁R).symm⟩,
            ⟨hdisj_ne hcN haN hac.symm hc₁_mem ha₂_mem, hdisj_ne hcN hbN hbc.symm hc₁_mem hb₂_mem,
              (hmem_ne_N hbN hc₁R).symm⟩,
            ⟨hdisj_ne haN hbN hab ha₂_mem hb₂_mem, (hmem_ne_N hbN ha₂R).symm⟩,
            (hmem_ne_N hbN hb₂R).symm⟩
  have haa₁ : G.Adj a a₁ := (mem_neighborFinset G a a₁).mp (Finset.mem_inter.mp ha₁_mem).1
  have hb₂b : G.Adj b₂ b := ((mem_neighborFinset G b b₂).mp (Finset.mem_inter.mp hb₂_mem).1).symm
  exact hasCycleOfLength_eight_of_vertices hva haa₁ ha₁b₁ hb₁c₁ hc₁a₂ ha₂b₂ hb₂b hvb.symm hnodup

/-- **Girth-≥ 5 Erdős #64 Theorem for `|V| ≤ 10`:**
Every triangle-free finite nonempty graph on `|V| ≤ 10` vertices with `δ(G) ≥ 3`
contains a `C_4` or a `C_8` (hence satisfies Erdős #64). -/
theorem erdos64_triangleFree_of_card_le_ten (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V ≤ 10)
    (htri : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    HasPowerOfTwoCycle G := by
  by_cases h10 : Fintype.card V = 10
  · by_cases hc4 : HasCycleOfLength G 4
    · exact hasPowerOfTwoCycle_of_c4 hc4
    · exact hasPowerOfTwoCycle_of_c8 (has_c8_of_girth5_card_eq_ten G hdeg h10 htri hc4)
  · exact erdos64_of_card_le_nine G hne hdeg (by omega)

/-- **Cut-Vertex Degree-Split Bound for Vertex-Minimal Counterexamples:**
Suppose `G` is a vertex-minimal counterexample to Erdős #64 (no strictly smaller
nonempty graph with `δ ≥ 3` avoids power-of-two cycles). If a cut-vertex `c`
separates `V \ {c}` into two nonempty non-adjacent parts `A` and `B`, then `c`
has at most 2 neighbors in `A` (and symmetrically at most 2 neighbors in `B`). -/
theorem cut_vertex_side_degree_le_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hno : ¬ HasPowerOfTwoCycle G)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Nonempty W → Fintype.card W < Fintype.card V → MinDegreeAtLeast H 3 → HasPowerOfTwoCycle H)
    {c : V} {A B : Finset V}
    (hcB : c ∉ B) (hBne : B.Nonempty)
    (hpart : ∀ v : V, v = c ∨ v ∈ A ∨ v ∈ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    (G.neighborFinset c ∩ A).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (G.neighborFinset c ∩ A).card := by omega
  let S : Finset V := insert c A
  let K : SimpleGraph (S : Set V) := G.induce (S : Set V)
  have hneS : Nonempty (S : Set V) := ⟨⟨c, Finset.mem_insert_self c A⟩⟩
  have hcard_lt : Fintype.card (S : Set V) < Fintype.card V := by
    have hcardS : Fintype.card (S : Set V) = S.card := by
      simp [Fintype.card_subtype]
    rw [hcardS]
    obtain ⟨b, hb⟩ := hBne
    by_cases hbA : b ∈ A
    · have hsub : G.neighborFinset b ⊆ {c} := by
        intro w hw
        rw [mem_neighborFinset] at hw
        rw [Finset.mem_singleton]
        rcases hpart w with rfl | hwA | hwB
        · rfl
        · exact absurd hw.symm (hsep w hwA b hb)
        · exact absurd hw (hsep b hbA w hwB)
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton, card_neighborFinset_eq_degree] at hle
      have := hdeg b; omega
    · have hbS : b ∉ S := by
        simp only [S, Finset.mem_insert, not_or]
        exact ⟨fun h => hcB (h ▸ hb), hbA⟩
      have hlt : S.card < (Finset.univ : Finset V).card :=
        Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hEq => hbS (hEq ▸ Finset.mem_univ b))
      simpa using hlt
  -- Every vertex in S has degree ≥ 3 in K
  have hKdeg : MinDegreeAtLeast K 3 := by
    intro u
    by_cases huc : u.1 = c
    · -- u = c: K.neighborFinset u maps via Subtype.val onto G.neighborFinset c ∩ A
      have hle : (G.neighborFinset c ∩ A).card ≤ K.degree u := by
        rw [← card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_surjOn Subtype.val ?_
        intro x hx
        rw [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hx
        have hxS : x ∈ (S : Set V) := by
          simp only [S, Finset.mem_coe, Finset.mem_insert]
          exact Or.inr hx.2
        refine ⟨⟨x, hxS⟩, ?_, rfl⟩
        rw [Finset.mem_coe, mem_neighborFinset]
        change G.Adj u.1 x
        rw [huc]
        exact hx.1
      exact h3.trans hle
    · -- u ∈ A: all neighbors of u in G lie in insert c A = S (since hsep forbids edges to B!)
      have huA : u.1 ∈ A := by
        have huS := u.2
        simp only [S, Finset.mem_coe, Finset.mem_insert] at huS
        rcases huS with h | h
        · exact absurd h huc
        · exact h
      have heq : K.degree u = G.degree u.1 := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun (w : (S : Set V)) _ => w.1) ?_ ?_ ?_
        · intro w hw; rw [mem_neighborFinset] at hw ⊢; exact hw
        · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
        · intro x hx
          rw [mem_neighborFinset] at hx
          have hxS : x ∈ (S : Set V) := by
            simp only [S, Finset.mem_coe, Finset.mem_insert]
            rcases hpart x with rfl | hxA | hxB
            · exact Or.inl rfl
            · exact Or.inr hxA
            · exact absurd hx (hsep u.1 huA x hxB)
          refine ⟨⟨x, hxS⟩, ?_, rfl⟩
          rw [mem_neighborFinset]; exact hx
      rw [heq]; exact hdeg u.1
  exact hno (hasPowerOfTwoCycle_of_induce (hmin (S : Set V) K hneS hcard_lt hKdeg))

/-- **Cut-Vertex Degree Ceiling:**
In any vertex-minimal counterexample to Erdős #64, every cut-vertex `c` separating
`V \ {c}` into two nonempty non-adjacent parts `A` and `B` has `G.degree c ≤ 4`. -/
theorem cut_vertex_degree_le_four_of_vertex_minimal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hno : ¬ HasPowerOfTwoCycle G)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Nonempty W → Fintype.card W < Fintype.card V → MinDegreeAtLeast H 3 → HasPowerOfTwoCycle H)
    {c : V} {A B : Finset V}
    (hcA : c ∉ A) (hcB : c ∉ B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hpart : ∀ v : V, v = c ∨ v ∈ A ∨ v ∈ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.degree c ≤ 4 := by
  have hA : (G.neighborFinset c ∩ A).card ≤ 2 :=
    cut_vertex_side_degree_le_two G hdeg hno hmin hcB hBne hpart hsep
  have hB : (G.neighborFinset c ∩ B).card ≤ 2 := by
    have hpart' : ∀ v : V, v = c ∨ v ∈ B ∨ v ∈ A := fun v => by
      rcases hpart v with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hsep' : ∀ b ∈ B, ∀ a ∈ A, ¬ G.Adj b a := fun b hb a ha hadj => hsep a ha b hb hadj.symm
    exact cut_vertex_side_degree_le_two G hdeg hno hmin hcA hAne hpart' hsep'
  have hsub : G.neighborFinset c ⊆ (G.neighborFinset c ∩ A) ∪ (G.neighborFinset c ∩ B) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    rw [Finset.mem_union]
    rcases hpart w with rfl | hwA | hwB
    · exact absurd hw (G.loopless.irrefl w)
    · exact Or.inl (Finset.mem_inter.mpr ⟨(mem_neighborFinset G c w).mpr hw, hwA⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨(mem_neighborFinset G c w).mpr hw, hwB⟩)
  have hle1 := Finset.card_le_card hsub
  have hle2 := Finset.card_union_le (G.neighborFinset c ∩ A) (G.neighborFinset c ∩ B)
  rw [card_neighborFinset_eq_degree] at hle1
  omega

end MooreAndCutVertex

section BouquetGluing

/-- Vertex type of the `k`-fold bouquet (wedge sum) of `W` glued at a port vertex `c : W`:
`none` represents the shared port `c`, and `some (i, ⟨w, hw⟩)` represents copy `i : Fin k`
of vertex `w ≠ c`. -/
abbrev BouquetVert (W : Type*) (c : W) (k : ℕ) :=
  Option (Fin k × {w : W // w ≠ c})

/-- Projection from `BouquetVert W c k` back to `W`. -/
def bouquetProj {W : Type*} {c : W} {k : ℕ} : BouquetVert W c k → W
  | none => c
  | some (_, w) => w.1

/-- Adjacency relation of the `k`-fold bouquet of `B` glued at `c`:
copies only meet at `none`, and each copy is isomorphic to `B`. -/
def bouquetAdj {W : Type*} (B : SimpleGraph W) (c : W) (k : ℕ) :
    BouquetVert W c k → BouquetVert W c k → Prop
  | none, none => False
  | none, some (_, w) => B.Adj c w.1
  | some (_, w), none => B.Adj w.1 c
  | some (i, w₁), some (j, w₂) => i = j ∧ B.Adj w₁.1 w₂.1

instance instDecidableRelBouquetAdj {W : Type*} [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (c : W) (k : ℕ) :
    DecidableRel (bouquetAdj B c k) := fun x y => by
  cases x with
  | none => cases y with
    | none => exact isFalse id
    | some p => exact inferInstanceAs (Decidable (B.Adj c p.2.1))
  | some p => cases y with
    | none => exact inferInstanceAs (Decidable (B.Adj p.2.1 c))
    | some q => exact inferInstanceAs (Decidable (p.1 = q.1 ∧ B.Adj p.2.1 q.2.1))

/-- The `k`-fold bouquet graph `bouquetGraph B c k` obtained by gluing `k` disjoint
copies of `B` at the single port vertex `c`. -/
def bouquetGraph {W : Type*} (B : SimpleGraph W) (c : W) (k : ℕ) :
    SimpleGraph (BouquetVert W c k) where
  Adj := bouquetAdj B c k
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x with
    | none => exact h
    | some p => exact B.loopless.irrefl p.2.1 h.2⟩

instance instDecidableRelBouquetGraph {W : Type*} [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (c : W) (k : ℕ) :
    DecidableRel (bouquetGraph B c k).Adj :=
  instDecidableRelBouquetAdj B c k

/-- The projection `bouquetProj` is a graph homomorphism from `bouquetGraph B c k` to `B`. -/
def bouquetHom {W : Type*} (B : SimpleGraph W) (c : W) (k : ℕ) :
    bouquetGraph B c k →g B where
  toFun := bouquetProj
  map_rel' := by
    intro x y h
    cases x <;> cases y
    · exact False.elim h
    · exact h
    · exact h
    · exact h.2

/-- Degree of the shared port vertex `none` in `bouquetGraph B c k` is `k * B.degree c`. -/
theorem bouquetGraph_degree_none {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (c : W) (k : ℕ) :
    (bouquetGraph B c k).degree none = k * B.degree c := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hbij : ((bouquetGraph B c k).neighborFinset none).card =
      ((Finset.univ : Finset (Fin k)) ×ˢ B.neighborFinset c).card := by
    refine Finset.card_bij
      (fun x hx => match x with
        | none => by
            exfalso
            rw [mem_neighborFinset] at hx
            exact hx
        | some (i, w) => (i, w.1))
      ?_ ?_ ?_
    · intro x hx
      cases x with
      | none =>
        rw [mem_neighborFinset] at hx
        exact False.elim hx
      | some p =>
        rw [mem_neighborFinset] at hx
        simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_neighborFinset]
        exact hx
    · intro x₁ hx₁ x₂ hx₂ hEq
      cases x₁ with
      | none => rw [mem_neighborFinset] at hx₁; exact False.elim hx₁
      | some p₁ =>
        cases x₂ with
        | none => rw [mem_neighborFinset] at hx₂; exact False.elim hx₂
        | some p₂ =>
          simp only [Prod.mk.injEq] at hEq
          congr 1
          exact Prod.ext hEq.1 (Subtype.ext hEq.2)
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_neighborFinset] at hq
      have hne : q.2 ≠ c := hq.ne.symm
      refine ⟨some (q.1, ⟨q.2, hne⟩), ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hq
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Degree of any non-port vertex `some (i, w)` in `bouquetGraph B c k` equals `B.degree w.1`. -/
theorem bouquetGraph_degree_some {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (c : W) (k : ℕ) (i : Fin k) (w : {w : W // w ≠ c}) :
    (bouquetGraph B c k).degree (some (i, w)) = B.degree w.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => bouquetProj x) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    cases x with
    | none => exact hx
    | some p => exact hx.2
  · intro x₁ hx₁ x₂ hx₂ hEq
    rw [mem_neighborFinset] at hx₁ hx₂
    cases x₁ with
    | none =>
      cases x₂ with
      | none => rfl
      | some p₂ => exact absurd hEq.symm p₂.2.2
    | some p₁ =>
      cases x₂ with
      | none => exact absurd hEq p₁.2.2
      | some p₂ =>
        congr 1
        exact Prod.ext (hx₁.1.symm.trans hx₂.1) (Subtype.ext hEq)
  · intro y hy
    rw [mem_neighborFinset] at hy
    by_cases hyc : y = c
    · subst hyc
      refine ⟨none, ?_, rfl⟩
      rw [mem_neighborFinset]
      exact hy
    · refine ⟨some (i, ⟨y, hyc⟩), ?_, rfl⟩
      rw [mem_neighborFinset]
      exact ⟨rfl, hy⟩

/-- Any walk in `bouquetGraph B c k` that does not visit `none` stays entirely inside
a single copy `i : Fin k`. -/
theorem bouquet_walk_same_copy {W : Type*} {B : SimpleGraph W} {c : W} {k : ℕ}
    {i : Fin k} {u : {w : W // w ≠ c}} {y : BouquetVert W c k}
    (p : (bouquetGraph B c k).Walk (some (i, u)) y)
    (hnone : none ∉ p.support) :
    ∀ x ∈ p.support, ∃ w : {w : W // w ≠ c}, x = some (i, w) := by
  suffices h : ∀ {a b : BouquetVert W c k} (r : (bouquetGraph B c k).Walk a b),
      none ∉ r.support → ∀ {i : Fin k} {u : {w : W // w ≠ c}}, a = some (i, u) →
      ∀ x ∈ r.support, ∃ w : {w : W // w ≠ c}, x = some (i, w) from
    h p hnone rfl
  intro a b r
  induction r with
  | nil =>
    intro _ i u ha x hx
    subst ha
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact ⟨u, hx⟩
  | @cons a b d hab r' ih =>
    intro hnone i u ha x hx
    subst ha
    cases b with
    | none =>
      exfalso
      apply hnone
      simp [Walk.support_cons]
    | some q =>
      have hiq : i = q.1 := hab.1
      subst hiq
      have hnone' : none ∉ r'.support := fun h => hnone (List.mem_cons_of_mem _ h)
      simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨u, rfl⟩
      · exact ih hnone' rfl x hx'

/-- **No-New-Cycles Theorem for `bouquetGraph B c k` (Zero `sorry`s):**
Every cycle of length `len` in `bouquetGraph B c k` yields a cycle of the
EXACT same length `len` in `B`! -/
theorem hasCycleOfLength_of_bouquetGraph {W : Type*} [DecidableEq W]
    {B : SimpleGraph W} {c : W} {k len : ℕ}
    (h : HasCycleOfLength (bouquetGraph B c k) len) :
    HasCycleOfLength B len := by
  rcases h with ⟨v, p, hp_cyc, hp_len⟩
  -- Helper: if all vertices in `q.support.tail` lie in `none ∪ copy i`, then `bouquetProj`
  -- is injective on `q.support.tail` and maps `q` to a cycle in `B` of the same length!
  have hlift : ∀ {u : BouquetVert W c k} (q : (bouquetGraph B c k).Walk u u),
      q.IsCycle → q.length = len →
      (∃ i : Fin k, ∀ x ∈ q.support.tail, x = none ∨ ∃ w, x = some (i, w)) →
      HasCycleOfLength B len := by
    intro u q hq_cyc hq_len ⟨i, hcopy⟩
    refine ⟨(bouquetHom B c k) u, q.map (bouquetHom B c k), ?_, by rw [Walk.length_map]; exact hq_len⟩
    have hinj_tail : Set.InjOn (bouquetHom B c k) {x | x ∈ q.support.tail} := by
      intro x₁ hx₁ x₂ hx₂ hEq
      change bouquetProj x₁ = bouquetProj x₂ at hEq
      rcases hcopy x₁ hx₁ with rfl | ⟨w₁, rfl⟩ <;> rcases hcopy x₂ hx₂ with rfl | ⟨w₂, rfl⟩
      · rfl
      · exact absurd hEq.symm w₂.2
      · exact absurd hEq w₁.2
      · congr 1; exact Prod.ext rfl (Subtype.ext hEq)
    have hsupp_nodup : (q.map (bouquetHom B c k)).support.tail.Nodup := by
      rw [Walk.support_map, ← List.map_tail]
      exact hq_cyc.support_nodup.map_on hinj_tail
    have hne_nil : q.map (bouquetHom B c k) ≠ .nil := by
      cases q with
      | nil => exact absurd rfl hq_cyc.ne_nil
      | cons _ _ => simp
    have hedges_nodup : (q.map (bouquetHom B c k)).edges.Nodup := by
      rw [Walk.edges_map]
      refine hq_cyc.edges_nodup.map_on ?_
      intro e₁ he₁ e₂ he₂ hEq
      have hmem_tail : ∀ {a b : BouquetVert W c k}, s(a, b) ∈ q.edges →
          a ∈ q.support.tail ∧ b ∈ q.support.tail := by
        intro a b hab
        have ha : a ∈ q.support := Walk.fst_mem_support_of_mem_edges q hab
        have hb : b ∈ q.support := Walk.snd_mem_support_of_mem_edges q hab
        cases q with
        | nil => simp at hab
        | @cons x y _ hxy q' =>
          simp only [Walk.support_cons, List.tail_cons]
          simp only [Walk.support_cons, List.mem_cons] at ha hb
          exact ⟨ha.elim (fun h => h ▸ Walk.end_mem_support q') id,
                 hb.elim (fun h => h ▸ Walk.end_mem_support q') id⟩
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hEq' : s((bouquetHom B c k) a₁, (bouquetHom B c k) b₁) =
              s((bouquetHom B c k) a₂, (bouquetHom B c k) b₂) := hEq
          rw [Sym2.eq_iff] at hEq' ⊢
          have ⟨ha₁, hb₁⟩ := hmem_tail he₁
          have ⟨ha₂, hb₂⟩ := hmem_tail he₂
          rcases hEq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hinj_tail ha₁ ha₂ h1, hinj_tail hb₁ hb₂ h2⟩
          · exact Or.inr ⟨hinj_tail ha₁ hb₂ h1, hinj_tail hb₁ ha₂ h2⟩
    exact ⟨⟨⟨hedges_nodup⟩, hne_nil⟩, hsupp_nodup⟩
  -- Now split on whether `none ∈ p.support`:
  by_cases hnone : none ∈ p.support
  · -- Rotate `p` to start and end at `none`:
    let q : (bouquetGraph B c k).Walk none none := p.rotate none hnone
    have hq_cyc : q.IsCycle := hp_cyc.rotate hnone
    have hq_len : q.length = len := by rw [Walk.length_rotate]; exact hp_len
    cases hq_def : q with
    | nil => exact absurd hq_def hq_cyc.ne_nil
    | @cons _ b _ hnb q' =>
      cases b with
      | none => exact False.elim hnb
      | some p₁ =>
        have hq'_nodup : q'.support.Nodup := by
          have := hq_cyc.support_nodup
          rw [hq_def, Walk.support_cons, List.tail_cons] at this
          exact this
        have hcopy : ∀ x ∈ q.support.tail, x = none ∨ ∃ w, x = some (p₁.1, w) := by
          rw [hq_def, Walk.support_cons, List.tail_cons]
          have hgen : ∀ {a d : BouquetVert W c k} (r : (bouquetGraph B c k).Walk a d),
              r.support.Nodup → d = none →
              ∀ {i : Fin k} {u : {w : W // w ≠ c}}, a = some (i, u) →
              ∀ x ∈ r.support, x = none ∨ ∃ w, x = some (i, w) := by
            intro a d r
            induction r with
            | nil =>
              intro _ hd i u ha
              exact absurd (ha.symm.trans hd) (by simp)
            | @cons a b d hab r' ih =>
              intro hr_nd hd i u ha x hx
              subst ha; subst hd
              cases b with
              | none =>
                have hr'_nil : r' = .nil := by
                  cases r' with
                  | nil => rfl
                  | cons _ r'' =>
                    exfalso
                    simp only [Walk.support_cons, List.nodup_cons] at hr_nd
                    exact hr_nd.2.1 (Walk.end_mem_support r'')
                subst hr'_nil
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact Or.inr ⟨u, rfl⟩
                · exact Or.inl rfl
              | some qv =>
                have hiq : i = qv.1 := hab.1
                subst hiq
                simp only [Walk.support_cons, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact Or.inr ⟨u, rfl⟩
                · exact ih (List.nodup_cons.mp hr_nd).2 rfl rfl x hx'
          exact hgen q' hq'_nodup rfl rfl
        exact hlift q hq_cyc hq_len ⟨p₁.1, hcopy⟩
  · -- `none ∉ p.support`, so `v = some (i, u)` and EVERY vertex on `p` is in copy `i`!
    cases v with
    | none => exact absurd (Walk.start_mem_support p) hnone
    | some p₀ =>
      refine hlift p hp_cyc hp_len ⟨p₀.1, fun x hx => ?_⟩
      exact Or.inr (bouquet_walk_same_copy p hnone x (List.mem_of_mem_tail hx))

/-- Power-of-two cycle transfer for `bouquetGraph B c k`:
if `B` has no power-of-two cycle, then `bouquetGraph B c k` also has no power-of-two cycle! -/
theorem bouquetGraph_no_pow2_cycle {W : Type*} [DecidableEq W]
    {B : SimpleGraph W} {c : W} {k : ℕ}
    (hno : ¬ HasPowerOfTwoCycle B) :
    ¬ HasPowerOfTwoCycle (bouquetGraph B c k) := by
  rintro ⟨len, hpow, hcyc⟩
  exact hno ⟨len, hpow, hasCycleOfLength_of_bouquetGraph hcyc⟩

/-- **1-Port Leaf-Block Reduction (`Bouquet3`, Zero `sorry`s):**
`Erdos64Conjecture` implies that EVERY finite graph `B` having a port vertex `c`
with `1 ≤ B.degree c` and `∀ w ≠ c, 3 ≤ B.degree w` contains a cycle of length `2^k` (`k ≥ 2`). -/
theorem one_port_block_has_pow2_cycle_of_erdos64
    (hconj : Erdos64Conjecture)
    {W : Type} [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj]
    (c : W) (hc : 1 ≤ B.degree c) (hrest : ∀ w : W, w ≠ c → 3 ≤ B.degree w) :
    HasPowerOfTwoCycle B := by
  by_contra hno
  let G3 := bouquetGraph B c 3
  have hne3 : Nonempty (BouquetVert W c 3) := ⟨none⟩
  have hdeg3 : MinDegreeAtLeast G3 3 := by
    intro x
    cases x with
    | none =>
      rw [bouquetGraph_degree_none]
      omega
    | some p =>
      rw [bouquetGraph_degree_some]
      exact hrest p.2.1 p.2.2
  exact bouquetGraph_no_pow2_cycle hno (hconj (BouquetVert W c 3) G3 hne3 hdeg3)

/-- **Asymmetric 2-Edge Cut Elimination (`Wedge2`, Zero `sorry`s):**
In any vertex-minimal counterexample `G` to Erdős #64, if a cut-vertex `c` separates
`V \ {c}` into two nonempty non-adjacent parts `A` and `B` with `A.card < B.card`,
then `c` has **at most 1 neighbor in `A`** (eliminating all asymmetric 2-edge cuts!). -/
theorem cut_vertex_smaller_side_degree_le_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hno : ¬ HasPowerOfTwoCycle G)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Nonempty W → Fintype.card W < Fintype.card V → MinDegreeAtLeast H 3 → HasPowerOfTwoCycle H)
    {c : V} {A B : Finset V}
    (hcA : c ∉ A) (hcB : c ∉ B) (hdisjAB : Disjoint A B)
    (hAB_lt : A.card < B.card)
    (hpart : ∀ v : V, v = c ∨ v ∈ A ∨ v ∈ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    (G.neighborFinset c ∩ A).card ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ (G.neighborFinset c ∩ A).card := by omega
  let S : Finset V := insert c A
  let Bsub : SimpleGraph (S : Set V) := G.induce (S : Set V)
  let cS : (S : Set V) := ⟨c, Finset.mem_insert_self c A⟩
  -- Build the 2-fold wedge sum of Bsub at cS:
  let G2 := bouquetGraph Bsub cS 2
  have hne2 : Nonempty (BouquetVert (S : Set V) cS 2) := ⟨none⟩
  -- Check |V(G2)| = 1 + 2 * |A| < 1 + |A| + |B| = |V|!
  have hcardV : Fintype.card V = 1 + A.card + B.card := by
    have huniv : (Finset.univ : Finset V) = insert c (A ∪ B) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
      exact hpart v
    have hcAB : c ∉ A ∪ B := by simp [hcA, hcB]
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem hcAB,
      Finset.card_union_of_disjoint hdisjAB]
    omega
  have hcard_ne_c : Fintype.card {w : (S : Set V) // w ≠ cS} = A.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun (x : {w : (S : Set V) // w ≠ cS}) =>
      (⟨x.1.1, by
        have hx := x.1.2
        simp only [S, Finset.mem_coe, Finset.mem_insert] at hx
        rcases hx with h | h
        · exact absurd (Subtype.ext h) x.2
        · exact h⟩ : A)) ?_
    constructor
    · intro x₁ x₂ hEq
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : A => z.1) hEq
    · intro a
      refine ⟨⟨⟨a.1, Finset.mem_insert_of_mem a.2⟩,
        fun h => hcA (by have h' : a.1 = c := congrArg Subtype.val h; exact h' ▸ a.2)⟩, rfl⟩
  have hcard2 : Fintype.card (BouquetVert (S : Set V) cS 2) < Fintype.card V := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, hcard_ne_c]
    omega
  -- Check degrees in Bsub: deg_Bsub(cS) ≥ 2, and deg_Bsub(a) = deg_G(a) ≥ 3 for a ≠ cS
  have hdeg_cS : 2 ≤ Bsub.degree cS := by
    have hle : (G.neighborFinset c ∩ A).card ≤ Bsub.degree cS := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_surjOn Subtype.val ?_
      intro x hx
      rw [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hx
      refine ⟨⟨x, Finset.mem_insert_of_mem hx.2⟩, ?_, rfl⟩
      rw [Finset.mem_coe, mem_neighborFinset]
      exact hx.1
    exact h2.trans hle
  have hdeg_rest : ∀ w : (S : Set V), w ≠ cS → 3 ≤ Bsub.degree w := by
    intro w hw
    have hwA : w.1 ∈ A := by
      have hwS := w.2
      simp only [S, Finset.mem_coe, Finset.mem_insert] at hwS
      rcases hwS with h | h
      · exact absurd (Subtype.ext h) hw
      · exact h
    have heq : Bsub.degree w = G.degree w.1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (u : (S : Set V)) _ => u.1) ?_ ?_ ?_
      · intro u hu; rw [mem_neighborFinset] at hu ⊢; exact hu
      · intro u₁ _ u₂ _ hEq; exact Subtype.ext hEq
      · intro x hx
        rw [mem_neighborFinset] at hx
        have hxS : x ∈ (S : Set V) := by
          simp only [S, Finset.mem_coe, Finset.mem_insert]
          rcases hpart x with rfl | hxA | hxB
          · exact Or.inl rfl
          · exact Or.inr hxA
          · exact absurd hx (hsep w.1 hwA x hxB)
        refine ⟨⟨x, hxS⟩, ?_, rfl⟩
        rw [mem_neighborFinset]; exact hx
    rw [heq]; exact hdeg w.1
  -- Therefore G2 has MinDegreeAtLeast G2 3, fewer vertices than V, and no power-of-two cycle!
  have hdeg2 : MinDegreeAtLeast G2 3 := by
    intro x
    cases x with
    | none => rw [bouquetGraph_degree_none]; omega
    | some p => rw [bouquetGraph_degree_some]; exact hdeg_rest p.2.1 p.2.2
  have hno_Bsub : ¬ HasPowerOfTwoCycle Bsub := fun hc => hno (hasPowerOfTwoCycle_of_induce hc)
  exact bouquetGraph_no_pow2_cycle hno_Bsub (hmin (BouquetVert (S : Set V) cS 2) G2 hne2 hcard2 hdeg2)

end BouquetGluing

section BridgeElimination

/-- Adjacency of `bridgeDoubleGraph A u`: two disjoint copies `Fin 2 × W` of `A`
joined by a single bridge edge between `(0, u)` and `(1, u)`. -/
def bridgeDoubleAdj {W : Type*} (A : SimpleGraph W) (u : W) :
    (Fin 2 × W) → (Fin 2 × W) → Prop
  | (i, x), (j, y) => (i = j ∧ A.Adj x y) ∨ (i ≠ j ∧ x = u ∧ y = u)

instance instDecidableRelBridgeDoubleAdj {W : Type*} [DecidableEq W]
    (A : SimpleGraph W) [DecidableRel A.Adj] (u : W) :
    DecidableRel (bridgeDoubleAdj A u) := fun p q =>
  inferInstanceAs (Decidable ((p.1 = q.1 ∧ A.Adj p.2 q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = u ∧ q.2 = u)))

/-- The bridge-doubled graph on `Fin 2 × W`: two disjoint copies of `A` joined by
a single bridge edge `(0, u) ~ (1, u)`. -/
def bridgeDoubleGraph {W : Type*} (A : SimpleGraph W) (u : W) : SimpleGraph (Fin 2 × W) where
  Adj := bridgeDoubleAdj A u
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ (⟨rfl, hxy⟩ | ⟨hij, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hxy.symm⟩
    · exact Or.inr ⟨hij.symm, rfl, rfl⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ (⟨_, hxx⟩ | ⟨hii, _, _⟩)
    · exact A.loopless.irrefl x hxx
    · exact hii rfl⟩

instance instDecidableRelBridgeDoubleGraph {W : Type*} [DecidableEq W]
    (A : SimpleGraph W) [DecidableRel A.Adj] (u : W) :
    DecidableRel (bridgeDoubleGraph A u).Adj :=
  instDecidableRelBridgeDoubleAdj A u

/-- Degree of `(i, u)` in `bridgeDoubleGraph A u` is `A.degree u + 1`. -/
theorem bridgeDoubleGraph_degree_port {W : Type*} [Fintype W] [DecidableEq W]
    (A : SimpleGraph W) [DecidableRel A.Adj] (u : W) (i : Fin 2) :
    (bridgeDoubleGraph A u).degree (i, u) = A.degree u + 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> simp [j]
  have hother : ∀ k : Fin 2, k ≠ i → k = j := by
    intro k hk; fin_cases i <;> fin_cases k <;> simp_all [j]
  have hEq : (bridgeDoubleGraph A u).neighborFinset (i, u) =
      insert (j, u) ((A.neighborFinset u).image fun w => (i, w)) := by
    ext ⟨k, w⟩
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, huw⟩ | ⟨hik, _, rfl⟩)
      · exact Or.inr ⟨w, huw, rfl, rfl⟩
      · exact Or.inl ⟨hother k hik.symm, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨w', huw', rfl, rfl⟩)
      · exact Or.inr ⟨hij, rfl, rfl⟩
      · exact Or.inl ⟨rfl, huw'⟩
  have hnotmem : (j, u) ∉ (A.neighborFinset u).image (fun w => (i, w)) := by
    simp only [Finset.mem_image, Prod.mk.injEq, not_exists, not_and]
    intro _ _ hEq _; exact hij hEq
  rw [hEq, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective]
  intro w₁ w₂ h; exact (Prod.mk.inj h).2

/-- Degree of `(i, w)` for `w ≠ u` in `bridgeDoubleGraph A u` equals `A.degree w`. -/
theorem bridgeDoubleGraph_degree_nonport {W : Type*} [Fintype W] [DecidableEq W]
    (A : SimpleGraph W) [DecidableRel A.Adj] {u w : W} (hwu : w ≠ u) (i : Fin 2) :
    (bridgeDoubleGraph A u).degree (i, w) = A.degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hEq : (bridgeDoubleGraph A u).neighborFinset (i, w) =
      (A.neighborFinset w).image (fun x => (i, x)) := by
    ext ⟨k, x⟩
    simp only [mem_neighborFinset, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, hwx⟩ | ⟨_, hwu', _⟩)
      · exact ⟨x, hwx, rfl, rfl⟩
      · exact absurd hwu' hwu
    · rintro ⟨x', hwx', rfl, rfl⟩
      exact Or.inl ⟨rfl, hwx'⟩
  rw [hEq, Finset.card_image_of_injective]
  intro x₁ x₂ h; exact (Prod.mk.inj h).2

/-- **No-New-Cycles Theorem for `bridgeDoubleGraph A u` (Zero `sorry`s):**
No simple cycle can cross the single bridge edge `(0, u) ~ (1, u)`, so every cycle
in `bridgeDoubleGraph A u` lies entirely inside one copy and yields a cycle of the
EXACT same length in `A`! -/
theorem hasCycleOfLength_of_bridgeDoubleGraph {W : Type*} [DecidableEq W]
    {A : SimpleGraph W} {u : W} {len : ℕ}
    (h : HasCycleOfLength (bridgeDoubleGraph A u) len) :
    HasCycleOfLength A len := by
  rcases h with ⟨v, p, hp_cyc, hp_len⟩
  -- Key observation: a cycle in `bridgeDoubleGraph A u` CANNOT use the bridge edge `s((0, u), (1, u))`!
  -- Because if it crossed from copy `i` to copy `j ≠ i`, the walk would have to cross back
  -- via the EXACT SAME bridge edge `s((0, u), (1, u))`, contradicting `edges_nodup`!
  have hno_cross : ∀ {a b : Fin 2 × W}, s(a, b) ∈ p.edges → a.1 = b.1 := by
    intro a b hab
    by_contra hne
    -- Rotate `p` so it starts with the bridge edge `a ~ b` (i.e. starts at `a`? Even simpler:
    -- count how many edges in `p.edges` have different first coordinates — wait: a closed walk
    -- must have an EVEN number of crossing edges, and there is ONLY ONE crossing edge in the graph,
    -- so `edges_nodup` implies AT MOST ONE crossing edge, hence ZERO crossing edges!)
    -- Let's prove directly: any walk from `(i, x)` to `(j, y)` with `i ≠ j` contains `s((0, u), (1, u))`!
    have hcross_mem : ∀ {x y : Fin 2 × W} (r : (bridgeDoubleGraph A u).Walk x y),
        x.1 ≠ y.1 → s((0, u), (1, u)) ∈ r.edges := by
      intro x y r
      induction r with
      | nil => intro h; exact absurd rfl h
      | @cons x₁ x₂ x₃ h12 r' ih =>
        intro h13
        by_cases h12' : x₁.1 = x₂.1
        · exact List.mem_cons_of_mem _ (ih (h12' ▸ h13))
        · rw [Walk.edges_cons]
          rcases h12 with ⟨hEq, _⟩ | ⟨hne12, hx1, hx2⟩
          · exact absurd hEq h12'
          · have hpair : s(x₁, x₂) = s((0, u), (1, u)) := by
              rcases x₁ with ⟨i₁, w₁⟩; rcases x₂ with ⟨i₂, w₂⟩
              simp only at hx1 hx2 hne12
              rw [hx1, hx2]
              fin_cases i₁ <;> fin_cases i₂ <;> simp_all [Sym2.eq_swap]
            rw [hpair]
            exact List.mem_cons_self
    -- Since `s(a, b) ∈ p.edges` and `a.1 ≠ b.1`, `s(a, b) = s((0, u), (1, u))`
    have hbridge_in : s((0, u), (1, u)) ∈ p.edges := by
      have hadj : (bridgeDoubleGraph A u).Adj a b := Walk.adj_of_mem_edges p hab
      rcases hadj with ⟨hEq, _⟩ | ⟨_, ha, hb⟩
      · exact absurd hEq hne
      · rcases a with ⟨ia, wa⟩; rcases b with ⟨ib, wb⟩
        simp only at ha hb hne
        rw [ha, hb] at hab
        have hpair : s((ia, u), (ib, u)) = s((0, u), (1, u)) := by
          fin_cases ia <;> fin_cases ib <;> simp_all [Sym2.eq_swap]
        rwa [← hpair]
    -- Induction on any trail `r : Walk x y`: if `s((0, u), (1, u)) ∈ r.edges`, then `x.1 ≠ y.1`!
    have hodd : ∀ {x y : Fin 2 × W} (r : (bridgeDoubleGraph A u).Walk x y),
        r.edges.Nodup → s((0, u), (1, u)) ∈ r.edges → x.1 ≠ y.1 := by
      intro x y r
      induction r with
      | nil => simp
      | @cons x₁ x₂ x₃ h12 r' ih =>
        intro hnd hmem
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with hhead | htail
        · have h12_ne : x₁.1 ≠ x₂.1 := by
            intro hEq
            rw [Sym2.eq_iff] at hhead
            rcases hhead with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h1, ← h2] at hEq; simp at hEq
            · rw [← h1, ← h2] at hEq; simp at hEq
          have h23_eq : x₂.1 = x₃.1 := by
            by_contra h23_ne
            exact hnd.1 (hhead.symm ▸ hcross_mem r' h23_ne)
          exact h23_eq ▸ h12_ne
        · have h23_ne : x₂.1 ≠ x₃.1 := ih hnd.2 htail
          have h12_eq : x₁.1 = x₂.1 := by
            by_contra h12_ne
            rcases h12 with ⟨hEq, _⟩ | ⟨_, hx1, hx2⟩
            · exact h12_ne hEq
            · rcases x₁ with ⟨i₁, w₁⟩; rcases x₂ with ⟨i₂, w₂⟩
              simp only at hx1 hx2 h12_ne
              have hpair : s((i₁, w₁), (i₂, w₂)) = s((0, u), (1, u)) := by
                rw [hx1, hx2]
                fin_cases i₁ <;> fin_cases i₂ <;> simp_all [Sym2.eq_swap]
              exact hnd.1 (hpair.symm ▸ htail)
          exact h12_eq.symm ▸ h23_ne
    exact hodd p hp_cyc.edges_nodup hbridge_in rfl
  -- Now every vertex on `p` has the EXACT SAME first coordinate `v.1`!
  have hsame : ∀ x ∈ p.support, x.1 = v.1 := by
    have hgen : ∀ {a b : Fin 2 × W} (r : (bridgeDoubleGraph A u).Walk a b),
        (∀ {x y : Fin 2 × W}, s(x, y) ∈ r.edges → x.1 = y.1) →
        ∀ z ∈ r.support, z.1 = a.1 := by
      intro a b r
      induction r with
      | nil =>
        intro _ z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        rw [hz]
      | @cons x y d hxy r' ih =>
        intro hnc z hz
        have hxy_eq : x.1 = y.1 := hnc (by simp [Walk.edges_cons])
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · rfl
        · exact (ih (fun h => hnc (List.mem_cons_of_mem _ h)) z hz').trans hxy_eq.symm
    exact hgen p hno_cross
  -- Project `p` to copy `v.1` in `A`!
  -- Build a walk in `A` directly via `Walk.map`? Wait: `Prod.snd` is NOT a global hom because `(0,u)~(1,u)` maps to `u~u`!
  -- Instead, map the induced walk on `{x | x.1 = v.1}` via the embedding `⟨(v.1, ·)⟩` (or direct walk recursion)!
  have hmap_walk : ∀ {a b : Fin 2 × W} (r : (bridgeDoubleGraph A u).Walk a b),
      (∀ z ∈ r.support, z.1 = v.1) →
      ∃ q : A.Walk a.2 b.2, q.length = r.length ∧
        q.support = r.support.map Prod.snd ∧
        q.edges = r.edges.map (Sym2.map Prod.snd) := by
    intro a b r
    induction r with
    | nil =>
      intro _
      exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons x y d hxy r' ih =>
      intro hs
      have hx : x.1 = v.1 := hs x (by simp [Walk.support_cons])
      have hy : y.1 = v.1 := hs y (List.mem_cons_of_mem _ (Walk.start_mem_support r'))
      have hadj : A.Adj x.2 y.2 := by
        rcases hxy with ⟨_, hA⟩ | ⟨hne, _, _⟩
        · exact hA
        · exact absurd (hx.trans hy.symm) hne
      obtain ⟨q', hlen', hsupp', hedges'⟩ := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      refine ⟨.cons hadj q', ?_, ?_, ?_⟩
      · simp [hlen']
      · simp [Walk.support_cons, hsupp']
      · simp [Walk.edges_cons, hedges']
  obtain ⟨q, hq_len, hq_supp, hq_edges⟩ := hmap_walk p hsame
  refine ⟨v.2, q, ?_, hq_len.trans hp_len⟩
  -- `Prod.snd` is injective on `p.support` (since all elements have first coordinate `v.1`!)
  have hinj : Set.InjOn Prod.snd {x | x ∈ p.support} := by
    intro x₁ hx₁ x₂ hx₂ hEq
    exact Prod.ext ((hsame x₁ hx₁).trans (hsame x₂ hx₂).symm) hEq
  have hsupp_nd : q.support.tail.Nodup := by
    rw [hq_supp, ← List.map_tail]
    exact hp_cyc.support_nodup.map_on (fun x₁ hx₁ x₂ hx₂ =>
      hinj (List.mem_of_mem_tail hx₁) (List.mem_of_mem_tail hx₂))
  have hne_nil : q ≠ .nil := by
    intro hnil
    have h0 : p.length = 0 := by rw [← hq_len, hnil]; rfl
    cases p with
    | nil => exact hp_cyc.ne_nil rfl
    | cons _ _ => simp at h0
  have hedges_nd : q.edges.Nodup := by
    rw [hq_edges]
    refine hp_cyc.edges_nodup.map_on ?_
    intro e₁ he₁ e₂ he₂ hEq
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hEq' : s(a₁.2, b₁.2) = s(a₂.2, b₂.2) := hEq
        rw [Sym2.eq_iff] at hEq' ⊢
        have ha₁ := Walk.fst_mem_support_of_mem_edges p he₁
        have hb₁ := Walk.snd_mem_support_of_mem_edges p he₁
        have ha₂ := Walk.fst_mem_support_of_mem_edges p he₂
        have hb₂ := Walk.snd_mem_support_of_mem_edges p he₂
        rcases hEq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hinj ha₁ ha₂ h1, hinj hb₁ hb₂ h2⟩
        · exact Or.inr ⟨hinj ha₁ hb₂ h1, hinj hb₁ ha₂ h2⟩
  exact ⟨⟨⟨hedges_nd⟩, hne_nil⟩, hsupp_nd⟩

/-- Power-of-two cycle transfer for `bridgeDoubleGraph A u`. -/
theorem bridgeDoubleGraph_no_pow2_cycle {W : Type*} [DecidableEq W]
    {A : SimpleGraph W} {u : W} (hno : ¬ HasPowerOfTwoCycle A) :
    ¬ HasPowerOfTwoCycle (bridgeDoubleGraph A u) := by
  rintro ⟨len, hpow, hcyc⟩
  exact hno ⟨len, hpow, hasCycleOfLength_of_bridgeDoubleGraph hcyc⟩

/-- **No Asymmetric Cut-Vertex Theorem (Zero `sorry`s):**
In any vertex-minimal counterexample `G` to Erdős #64, NO cut-vertex `c` can separate
`V \ {c}` into two disjoint nonempty non-adjacent parts `A` and `B` with `A.card < B.card`!
(Every cut-vertex in a vertex-minimal counterexample MUST bisect `V \ {c}` into two
EXACTLY EQUAL halves `A.card = B.card`, each attaching to `c` by 2 edges.) -/
theorem no_asymmetric_cut_vertex_of_vertex_minimal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hno : ¬ HasPowerOfTwoCycle G)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Nonempty W → Fintype.card W < Fintype.card V → MinDegreeAtLeast H 3 → HasPowerOfTwoCycle H)
    {c : V} {A B : Finset V}
    (hcA : c ∉ A) (hcB : c ∉ B) (hdisjAB : Disjoint A B)
    (hAne : A.Nonempty) (hAB_lt : A.card < B.card)
    (hpart : ∀ v : V, v = c ∨ v ∈ A ∨ v ∈ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : False := by
  have hle1 : (G.neighborFinset c ∩ A).card ≤ 1 :=
    cut_vertex_smaller_side_degree_le_one G hdeg hno hmin hcA hcB hdisjAB hAB_lt hpart hsep
  let Asub : SimpleGraph (A : Set V) := G.induce (A : Set V)
  have hno_A : ¬ HasPowerOfTwoCycle Asub := fun hc => hno (hasPowerOfTwoCycle_of_induce hc)
  have hcardV : Fintype.card V = 1 + A.card + B.card := by
    have huniv : (Finset.univ : Finset V) = insert c (A ∪ B) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]; exact hpart v
    have hcAB : c ∉ A ∪ B := by simp [hcA, hcB]
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem hcAB,
      Finset.card_union_of_disjoint hdisjAB]
    omega
  have hcardA : Fintype.card (A : Set V) = A.card := by simp [Fintype.card_subtype]
  by_cases h0 : (G.neighborFinset c ∩ A).card = 0
  · -- Case 0: `c` has NO neighbors in `A` -> `Asub` itself has `δ ≥ 3` and `|A| < |V|`!
    obtain ⟨a₀, ha₀⟩ := hAne
    have hneA : Nonempty (A : Set V) := ⟨⟨a₀, ha₀⟩⟩
    have hdegA : MinDegreeAtLeast Asub 3 := by
      intro w
      have heq : Asub.degree w = G.degree w.1 := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun (u : (A : Set V)) _ => u.1) ?_ ?_ ?_
        · intro u hu; rw [mem_neighborFinset] at hu ⊢; exact hu
        · intro u₁ _ u₂ _ hEq; exact Subtype.ext hEq
        · intro x hx
          rw [mem_neighborFinset] at hx
          have hxA : x ∈ (A : Set V) := by
            rcases hpart x with rfl | hxA | hxB
            · exfalso
              have hmem : w.1 ∈ G.neighborFinset x ∩ A :=
                Finset.mem_inter.mpr ⟨(mem_neighborFinset G x w.1).mpr hx.symm, w.2⟩
              rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
            · exact hxA
            · exact absurd hx (hsep w.1 w.2 x hxB)
          refine ⟨⟨x, hxA⟩, ?_, rfl⟩
          rw [mem_neighborFinset]; exact hx
      rw [heq]; exact hdeg w.1
    exact hno_A (hmin (A : Set V) Asub hneA (by omega) hdegA)
  · -- Case 1: `c` has a UNIQUE neighbor `u` in `A` -> `bridgeDoubleGraph Asub u` has `2|A| < |V|` and `δ ≥ 3`!
    have h1 : (G.neighborFinset c ∩ A).card = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
    have hu_mem : u ∈ G.neighborFinset c ∩ A := by rw [hu_eq]; exact Finset.mem_singleton_self u
    have huA : u ∈ A := (Finset.mem_inter.mp hu_mem).2
    let uA : (A : Set V) := ⟨u, huA⟩
    let G2 := bridgeDoubleGraph Asub uA
    have hne2 : Nonempty (Fin 2 × (A : Set V)) := ⟨(0, uA)⟩
    have hcard2 : Fintype.card (Fin 2 × (A : Set V)) < Fintype.card V := by
      rw [Fintype.card_prod, Fintype.card_fin, hcardA]; omega
    have hdeg2 : MinDegreeAtLeast G2 3 := by
      rintro ⟨i, w⟩
      by_cases hwu : w = uA
      · subst hwu
        rw [bridgeDoubleGraph_degree_port]
        -- `Asub.degree uA ≥ G.degree u - 1 ≥ 2` (since `u` only loses at most its edge to `c`!)
        have hle : G.degree u ≤ Asub.degree uA + 1 := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          have hsub : G.neighborFinset u ⊆ insert c ((Asub.neighborFinset uA).image Subtype.val) := by
            intro x hx
            rw [mem_neighborFinset] at hx
            rcases hpart x with rfl | hxA | hxB
            · exact Finset.mem_insert_self x _
            · apply Finset.mem_insert_of_mem
              rw [Finset.mem_image]
              refine ⟨⟨x, hxA⟩, ?_, rfl⟩
              rw [mem_neighborFinset]; exact hx
            · exact absurd hx (hsep u huA x hxB)
          have h1' := Finset.card_le_card hsub
          have h2' := Finset.card_insert_le c ((Asub.neighborFinset uA).image Subtype.val)
          have h3' : ((Asub.neighborFinset uA).image Subtype.val).card ≤ (Asub.neighborFinset uA).card :=
            Finset.card_image_le
          omega
        have := hdeg u; omega
      · rw [bridgeDoubleGraph_degree_nonport Asub hwu]
        -- `w ≠ uA` has NO edge to `c` (since `u` is the unique neighbor of `c` in `A`) and NO edge to `B`!
        have heq : Asub.degree w = G.degree w.1 := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun (z : (A : Set V)) _ => z.1) ?_ ?_ ?_
          · intro z hz; rw [mem_neighborFinset] at hz ⊢; exact hz
          · intro z₁ _ z₂ _ hEq; exact Subtype.ext hEq
          · intro x hx
            rw [mem_neighborFinset] at hx
            have hxA : x ∈ (A : Set V) := by
              rcases hpart x with rfl | hxA | hxB
              · exfalso
                have hmem : w.1 ∈ G.neighborFinset x ∩ A :=
                  Finset.mem_inter.mpr ⟨(mem_neighborFinset G x w.1).mpr hx.symm, w.2⟩
                rw [hu_eq, Finset.mem_singleton] at hmem
                exact hwu (Subtype.ext hmem)
              · exact hxA
              · exact absurd hx (hsep w.1 w.2 x hxB)
            refine ⟨⟨x, hxA⟩, ?_, rfl⟩
            rw [mem_neighborFinset]; exact hx
        rw [heq]; exact hdeg w.1
    exact bridgeDoubleGraph_no_pow2_cycle hno_A (hmin (Fin 2 × (A : Set V)) G2 hne2 hcard2 hdeg2)

/-- **Bridgelessness Theorem (Zero `sorry`s):**
Every vertex-minimal counterexample `G` to Erdős #64 is **100% BRIDGELESS** —
no edge `u ~ v` can separate `V` into two disjoint nonempty parts `A` (`u ∈ A`) and `B` (`v ∈ B`)
with `u ~ v` as the unique edge between `A` and `B`! -/
theorem no_bridge_of_vertex_minimal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hno : ¬ HasPowerOfTwoCycle G)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Nonempty W → Fintype.card W < Fintype.card V → MinDegreeAtLeast H 3 → HasPowerOfTwoCycle H)
    {u v : V} {A B : Finset V}
    (huA : u ∈ A) (hvB : v ∈ B) (hdisjAB : Disjoint A B)
    (hpart : ∀ x : V, x ∈ A ∨ x ∈ B)
    (hbridge : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = u ∧ b = v) : False := by
  -- Look at vertex `v` as a cut-vertex separating `V \ {v}` into `A` and `B' = B.erase v`!
  -- Wait: WLOG pick the smaller of `A` and `B` (so `|B'| = |B| - 1 < |A|` when `|B| ≤ |A|`,
  -- or `|A'| = |A| - 1 < |B|` when `|A| ≤ |B|`)!
  suffices hsym : ∀ {u₀ v₀ : V} {A₀ B₀ : Finset V},
      u₀ ∈ A₀ → v₀ ∈ B₀ → Disjoint A₀ B₀ → B₀.card ≤ A₀.card →
      (∀ x : V, x ∈ A₀ ∨ x ∈ B₀) →
      (∀ a ∈ A₀, ∀ b ∈ B₀, G.Adj a b → a = u₀ ∧ b = v₀) → False by
    by_cases hle : B.card ≤ A.card
    · exact hsym huA hvB hdisjAB hle hpart hbridge
    · exact hsym hvB huA hdisjAB.symm (by omega)
        (fun x => (hpart x).symm)
        (fun b hb a ha hadj => (hbridge a ha b hb hadj.symm).symm)
  intro u₀ v₀ A₀ B₀ hu₀ hv₀ hdisj hBA hpart₀ hbr
  let B' : Finset V := B₀.erase v₀
  have hv₀_not_B' : v₀ ∉ B' := Finset.notMem_erase v₀ B₀
  have hv₀_not_A₀ : v₀ ∉ A₀ := Finset.disjoint_right.mp hdisj hv₀
  have hdisj' : Disjoint B' A₀ := Disjoint.mono_left (Finset.erase_subset v₀ B₀) hdisj.symm
  -- `B'` is nonempty because `deg(v₀) ≥ 3` and `v₀` has at most 1 neighbor (`u₀`) in `A₀`!
  have hB'_ne : B'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : G.neighborFinset v₀ ⊆ {u₀} := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_singleton]
      rcases hpart₀ w with hwA | hwB
      · exact (hbr w hwA v₀ hv₀ hw.symm).1
      · by_cases hwv : w = v₀
        · exact absurd (hwv ▸ hw) (G.loopless.irrefl v₀)
        · have : w ∈ B' := Finset.mem_erase.mpr ⟨hwv, hwB⟩
          rw [hempty] at this; simp at this
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton, card_neighborFinset_eq_degree] at hle
    have := hdeg v₀; omega
  have hB'_lt : B'.card < A₀.card := by
    have hcardB' : B'.card = B₀.card - 1 := Finset.card_erase_of_mem hv₀
    have hB0_pos : 0 < B₀.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    omega
  have hpart' : ∀ x : V, x = v₀ ∨ x ∈ B' ∨ x ∈ A₀ := by
    intro x
    by_cases hxv : x = v₀
    · exact Or.inl hxv
    · rcases hpart₀ x with hxA | hxB
      · exact Or.inr (Or.inr hxA)
      · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hxv, hxB⟩))
  have hsep' : ∀ b ∈ B', ∀ a ∈ A₀, ¬ G.Adj b a := by
    intro b hb a ha hadj
    have hbv : b ≠ v₀ := (Finset.mem_erase.mp hb).1
    have hbB : b ∈ B₀ := (Finset.mem_erase.mp hb).2
    exact hbv (hbr a ha b hbB hadj.symm).2
  exact no_asymmetric_cut_vertex_of_vertex_minimal G hdeg hno hmin
    hv₀_not_B' hv₀_not_A₀ hdisj' hB'_ne hB'_lt hpart' hsep'

/-- **Exact Structure of Any Cut-Vertex in a Vertex- & Edge-Minimal Counterexample (Zero `sorry`s):**
If a vertex-minimal & edge-minimal counterexample `H` has a cut-vertex `c` separating
`V \ {c}` into disjoint nonempty non-adjacent parts `A` and `B`, then:
1. `A.card = B.card` and `Fintype.card V = 2 * A.card + 1` (hence `Odd (Fintype.card V)`),
2. `(H.neighborFinset c ∩ A).card = 2` and `(H.neighborFinset c ∩ B).card = 2`,
3. `H.degree c = 4`,
4. Every neighbor `w` of `c` has degree EXACTLY `3`! -/
theorem symmetric_cut_vertex_exact_structure {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3) (hno : ¬ HasPowerOfTwoCycle H)
    (hcrit : ∀ u v : V, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Nonempty W → Fintype.card W < Fintype.card V → MinDegreeAtLeast K 3 → HasPowerOfTwoCycle K)
    {c : V} {A B : Finset V}
    (hcA : c ∉ A) (hcB : c ∉ B) (hdisjAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hpart : ∀ v : V, v = c ∨ v ∈ A ∨ v ∈ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) :
    A.card = B.card ∧
    Fintype.card V = 2 * A.card + 1 ∧
    (H.neighborFinset c ∩ A).card = 2 ∧
    (H.neighborFinset c ∩ B).card = 2 ∧
    H.degree c = 4 ∧
    (∀ w : V, H.Adj c w → H.degree w = 3) := by
  have hpart' : ∀ v : V, v = c ∨ v ∈ B ∨ v ∈ A := fun v => by
    rcases hpart v with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hsep' : ∀ b ∈ B, ∀ a ∈ A, ¬ H.Adj b a := fun b hb a ha hadj => hsep a ha b hb hadj.symm
  -- 1. `A.card = B.card` (by `no_asymmetric_cut_vertex_of_vertex_minimal` on both sides)
  have hAB : A.card = B.card := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact no_asymmetric_cut_vertex_of_vertex_minimal H hdeg hno hmin
        hcA hcB hdisjAB hAne hlt hpart hsep
    · exact no_asymmetric_cut_vertex_of_vertex_minimal H hdeg hno hmin
        hcB hcA hdisjAB.symm hBne hgt hpart' hsep'
  -- 2. `Fintype.card V = 2 * A.card + 1`
  have hcardV : Fintype.card V = 2 * A.card + 1 := by
    have huniv : (Finset.univ : Finset V) = insert c (A ∪ B) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]; exact hpart v
    have hcAB : c ∉ A ∪ B := by simp [hcA, hcB]
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem hcAB,
      Finset.card_union_of_disjoint hdisjAB]
    omega
  -- 3. Neither side can have ≤ 1 neighbor of `c` (else `c` has a bridge or disconnects `A`!)
  have hA_le2 : (H.neighborFinset c ∩ A).card ≤ 2 :=
    cut_vertex_side_degree_le_two H hdeg hno hmin hcB hBne hpart hsep
  have hB_le2 : (H.neighborFinset c ∩ B).card ≤ 2 :=
    cut_vertex_side_degree_le_two H hdeg hno hmin hcA hAne hpart' hsep'
  have hA_ge2 : 2 ≤ (H.neighborFinset c ∩ A).card := by
    by_contra hlt
    have hle1 : (H.neighborFinset c ∩ A).card ≤ 1 := by omega
    by_cases h0 : (H.neighborFinset c ∩ A).card = 0
    · -- `c` has no neighbor in `A`, so `H.induce A` has `δ ≥ 3` and `|A| < |V|`!
      let Asub : SimpleGraph (A : Set V) := H.induce (A : Set V)
      obtain ⟨a₀, ha₀⟩ := hAne
      have hcardA : Fintype.card (A : Set V) = A.card := by simp [Fintype.card_subtype]
      have hdegA : MinDegreeAtLeast Asub 3 := by
        intro w
        have heq : Asub.degree w = H.degree w.1 := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun (z : (A : Set V)) _ => z.1) ?_ ?_ ?_
          · intro z hz; rw [mem_neighborFinset] at hz ⊢; exact hz
          · intro z₁ _ z₂ _ hEq; exact Subtype.ext hEq
          · intro x hx
            rw [mem_neighborFinset] at hx
            have hxA : x ∈ (A : Set V) := by
              rcases hpart x with rfl | hxA | hxB
              · exfalso
                have hmem : w.1 ∈ H.neighborFinset x ∩ A :=
                  Finset.mem_inter.mpr ⟨(mem_neighborFinset H x w.1).mpr hx.symm, w.2⟩
                rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
              · exact hxA
              · exact absurd hx (hsep w.1 w.2 x hxB)
            refine ⟨⟨x, hxA⟩, ?_, rfl⟩; rw [mem_neighborFinset]; exact hx
        rw [heq]; exact hdeg w.1
      exact hno (hasPowerOfTwoCycle_of_induce (hmin (A : Set V) Asub ⟨⟨a₀, ha₀⟩⟩ (by omega) hdegA))
    · -- `(H.neighborFinset c ∩ A).card = 1`: unique edge `u ~ c` is a bridge separating `A` and `insert c B`!
      have h1 : (H.neighborFinset c ∩ A).card = 1 := by omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
      have hu_mem : u ∈ H.neighborFinset c ∩ A := by rw [hu_eq]; exact Finset.mem_singleton_self u
      have huA : u ∈ A := (Finset.mem_inter.mp hu_mem).2
      have hdisj' : Disjoint A (insert c B) :=
        Finset.disjoint_insert_right.mpr ⟨hcA, hdisjAB⟩
      have hpart_br : ∀ x : V, x ∈ A ∨ x ∈ insert c B := fun x => by
        rcases hpart x with rfl | hxA | hxB
        · exact Or.inr (Finset.mem_insert_self x B)
        · exact Or.inl hxA
        · exact Or.inr (Finset.mem_insert_of_mem hxB)
      have hbr : ∀ a ∈ A, ∀ b ∈ insert c B, H.Adj a b → a = u ∧ b = c := by
        intro a ha b hb hadj
        rw [Finset.mem_insert] at hb
        rcases hb with rfl | hbB
        · have hamem : a ∈ H.neighborFinset b ∩ A :=
            Finset.mem_inter.mpr ⟨(mem_neighborFinset H b a).mpr hadj.symm, ha⟩
          rw [hu_eq, Finset.mem_singleton] at hamem
          exact ⟨hamem, rfl⟩
        · exact absurd hadj (hsep a ha b hbB)
      exact no_bridge_of_vertex_minimal H hdeg hno hmin huA (Finset.mem_insert_self c B) hdisj' hpart_br hbr
  have hB_ge2 : 2 ≤ (H.neighborFinset c ∩ B).card := by
    by_contra hlt
    have hle1 : (H.neighborFinset c ∩ B).card ≤ 1 := by omega
    by_cases h0 : (H.neighborFinset c ∩ B).card = 0
    · let Bsub : SimpleGraph (B : Set V) := H.induce (B : Set V)
      obtain ⟨b₀, hb₀⟩ := hBne
      have hcardB : Fintype.card (B : Set V) = B.card := by simp [Fintype.card_subtype]
      have hdegB : MinDegreeAtLeast Bsub 3 := by
        intro w
        have heq : Bsub.degree w = H.degree w.1 := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun (z : (B : Set V)) _ => z.1) ?_ ?_ ?_
          · intro z hz; rw [mem_neighborFinset] at hz ⊢; exact hz
          · intro z₁ _ z₂ _ hEq; exact Subtype.ext hEq
          · intro x hx
            rw [mem_neighborFinset] at hx
            have hxB : x ∈ (B : Set V) := by
              rcases hpart x with rfl | hxA | hxB
              · exfalso
                have hmem : w.1 ∈ H.neighborFinset x ∩ B :=
                  Finset.mem_inter.mpr ⟨(mem_neighborFinset H x w.1).mpr hx.symm, w.2⟩
                rw [Finset.card_eq_zero.mp h0] at hmem; simp at hmem
              · exact absurd hx (hsep' w.1 w.2 x hxA)
              · exact hxB
            refine ⟨⟨x, hxB⟩, ?_, rfl⟩; rw [mem_neighborFinset]; exact hx
        rw [heq]; exact hdeg w.1
      exact hno (hasPowerOfTwoCycle_of_induce (hmin (B : Set V) Bsub ⟨⟨b₀, hb₀⟩⟩ (by omega) hdegB))
    · have h1 : (H.neighborFinset c ∩ B).card = 1 := by omega
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
      have hu_mem : u ∈ H.neighborFinset c ∩ B := by rw [hu_eq]; exact Finset.mem_singleton_self u
      have huB : u ∈ B := (Finset.mem_inter.mp hu_mem).2
      have hdisj' : Disjoint B (insert c A) :=
        Finset.disjoint_insert_right.mpr ⟨hcB, hdisjAB.symm⟩
      have hpart_br : ∀ x : V, x ∈ B ∨ x ∈ insert c A := fun x => by
        rcases hpart x with rfl | hxA | hxB
        · exact Or.inr (Finset.mem_insert_self x A)
        · exact Or.inr (Finset.mem_insert_of_mem hxA)
        · exact Or.inl hxB
      have hbr : ∀ b ∈ B, ∀ a ∈ insert c A, H.Adj b a → b = u ∧ a = c := by
        intro b hb a ha hadj
        rw [Finset.mem_insert] at ha
        rcases ha with rfl | haA
        · have hbmem : b ∈ H.neighborFinset a ∩ B :=
            Finset.mem_inter.mpr ⟨(mem_neighborFinset H a b).mpr hadj.symm, hb⟩
          rw [hu_eq, Finset.mem_singleton] at hbmem
          exact ⟨hbmem, rfl⟩
        · exact absurd hadj (hsep' b hb a haA)
      exact no_bridge_of_vertex_minimal H hdeg hno hmin huB (Finset.mem_insert_self c A) hdisj' hpart_br hbr
  have hA2 : (H.neighborFinset c ∩ A).card = 2 := by omega
  have hB2 : (H.neighborFinset c ∩ B).card = 2 := by omega
  -- 4. `H.degree c = 4`
  have hdegc : H.degree c = 4 := by
    rw [← card_neighborFinset_eq_degree]
    have hEq : H.neighborFinset c = (H.neighborFinset c ∩ A) ∪ (H.neighborFinset c ∩ B) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
      constructor
      · intro hw
        rcases hpart w with rfl | hwA | hwB
        · exact absurd hw (H.loopless.irrefl w)
        · exact Or.inl ⟨hw, hwA⟩
        · exact Or.inr ⟨hw, hwB⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hdisjN : Disjoint (H.neighborFinset c ∩ A) (H.neighborFinset c ∩ B) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisjAB
    rw [hEq, Finset.card_union_of_disjoint hdisjN, hA2, hB2]
  -- 5. Every neighbor `w` of `c` has degree 3 (by edge-minimality since `H.degree c = 4`!)
  have hnbr3 : ∀ w : V, H.Adj c w → H.degree w = 3 := by
    intro w hcw
    rcases hcrit c w hcw with hc3 | hw3
    · omega
    · exact hw3
  exact ⟨hAB, hcardV, hA2, hB2, hdegc, hnbr3⟩

/-- **Full 2-Connectedness for Even-Order Vertex-Minimal Counterexamples (Zero `sorry`s):**
Any vertex-minimal counterexample of even order `Even (Fintype.card V)` has NO cut-vertex! -/
theorem no_cut_vertex_of_even_card_vertex_minimal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : MinDegreeAtLeast G 3) (hno : ¬ HasPowerOfTwoCycle G)
    (heven : Even (Fintype.card V))
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Nonempty W → Fintype.card W < Fintype.card V → MinDegreeAtLeast K 3 → HasPowerOfTwoCycle K)
    {c : V} {A B : Finset V}
    (hcA : c ∉ A) (hcB : c ∉ B) (hdisjAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hpart : ∀ v : V, v = c ∨ v ∈ A ∨ v ∈ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : False := by
  have hpart' : ∀ v : V, v = c ∨ v ∈ B ∨ v ∈ A := fun v => by
    rcases hpart v with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hsep' : ∀ b ∈ B, ∀ a ∈ A, ¬ G.Adj b a := fun b hb a ha hadj => hsep a ha b hb hadj.symm
  have hAB : A.card = B.card := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact no_asymmetric_cut_vertex_of_vertex_minimal G hdeg hno hmin
        hcA hcB hdisjAB hAne hlt hpart hsep
    · exact no_asymmetric_cut_vertex_of_vertex_minimal G hdeg hno hmin
        hcB hcA hdisjAB.symm hBne hgt hpart' hsep'
  have hcardV : Fintype.card V = 2 * A.card + 1 := by
    have huniv : (Finset.univ : Finset V) = insert c (A ∪ B) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]; exact hpart v
    have hcAB : c ∉ A ∪ B := by simp [hcA, hcB]
    rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem hcAB,
      Finset.card_union_of_disjoint hdisjAB]
    omega
  rcases heven with ⟨k, hk⟩
  omega

/-- **Full 2-Connectedness for Cubic (3-Regular) Vertex-Minimal Counterexamples (Zero `sorry`s):**
Any 3-regular vertex-minimal counterexample has NO cut-vertex (since Handshaking forces `|V|` even)! -/
theorem no_cut_vertex_of_cubic_vertex_minimal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hno : ¬ HasPowerOfTwoCycle G)
    (hmin : ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Nonempty W → Fintype.card W < Fintype.card V → MinDegreeAtLeast K 3 → HasPowerOfTwoCycle K)
    {c : V} {A B : Finset V}
    (hcA : c ∉ A) (hcB : c ∉ B) (hdisjAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hpart : ∀ v : V, v = c ∨ v ∈ A ∨ v ∈ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : False := by
  have heven : Even (Fintype.card V) := by
    have hshake := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, G.degree v = 3 * Fintype.card V := by
      calc ∑ v : V, G.degree v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hreg v
        _ = 3 * Fintype.card V := by simp [mul_comm]
    exact ⟨Fintype.card V / 2, by omega⟩
  exact no_cut_vertex_of_even_card_vertex_minimal G (fun v => by rw [hreg v]) hno heven hmin
    hcA hcB hdisjAB hAne hBne hpart hsep

end BridgeElimination

section CardEqTen

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2400000 in
/-- Helper for `card = 10` triangle reduction: given a `C_4`-free graph `H` on 10 vertices
with `MinDegreeAtLeast H 3`, edge-minimality `hcrit`, and a triangle `x - y - z - x` with
`H.degree y = 3` and `H.degree z = 3`, `H` contains an 8-cycle! -/
private theorem has_c8_of_triangle_deg3_yz (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : Fintype.card V = 10)
    (hdeg : MinDegreeAtLeast H 3)
    (hcrit : ∀ u v : V, H.Adj u v → H.degree u = 3 ∨ H.degree v = 3)
    (hc4 : ¬ HasCycleOfLength H 4)
    {x y z : V} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (hdy : H.degree y = 3) (hdz : H.degree z = 3) :
    HasCycleOfLength H 8 := by
  have hxy_ne : x ≠ y := hxy.ne
  have hyz_ne : y ≠ z := hyz.ne
  have hxz_ne : x ≠ z := hzx.ne.symm
  let T : Finset V := {x, y, z}
  have hT_card : T.card = 3 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz_ne]
    simp [hxy_ne, hxz_ne]
  let A : Finset V := H.neighborFinset x \ T
  let B : Finset V := H.neighborFinset y \ T
  let C : Finset V := H.neighborFinset z \ T
  let R : Finset V := (Finset.univ \ T) \ (A ∪ B ∪ C)
  -- Membership helpers for A, B, C, R
  have hmemA : ∀ w, w ∈ A ↔ H.Adj x w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    intro w; simp only [A, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or]
  have hmemB : ∀ w, w ∈ B ↔ H.Adj y w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    intro w; simp only [B, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or]
  have hmemC : ∀ w, w ∈ C ↔ H.Adj z w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    intro w; simp only [C, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or]
  -- Pairwise disjointness of A, B, C (C_4-free prevents any w ∉ T from having 2 neighbors in T)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rcases (hmemA w).mp hwA with ⟨hxw, hwx, hwy, hwz⟩
    rcases (hmemB w).mp hwB with ⟨hyw, _, _, _⟩
    exact hc4 (hasCycleOfLength_four_of_vertices hxw.symm hzx.symm hyz.symm hyw hwz hxy_ne)
  have hdisjBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro w hwB hwC
    rcases (hmemB w).mp hwB with ⟨hyw, hwx, hwy, hwz⟩
    rcases (hmemC w).mp hwC with ⟨hzw, _, _, _⟩
    exact hc4 (hasCycleOfLength_four_of_vertices hyw.symm hxy.symm hzx.symm hzw hwx hyz_ne)
  have hdisjAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro w hwA hwC
    rcases (hmemA w).mp hwA with ⟨hxw, hwx, hwy, hwz⟩
    rcases (hmemC w).mp hwC with ⟨hzw, _, _, _⟩
    exact hc4 (hasCycleOfLength_four_of_vertices hxw.symm hxy hyz hzw hwy hxz_ne)
  -- Zero edges between A, B, C
  have hnoAB : ∀ u ∈ A, ∀ v ∈ B, ¬ H.Adj u v := by
    intro u hu v hv huv
    rcases (hmemA u).mp hu with ⟨hxu, hux, huy, _⟩
    rcases (hmemB v).mp hv with ⟨hyv, hvx, hvy, _⟩
    exact hc4 (hasCycleOfLength_four_of_vertices hxu huv hyv.symm hxy.symm hvx.symm huy)
  have hnoBC : ∀ u ∈ B, ∀ v ∈ C, ¬ H.Adj u v := by
    intro u hu v hv huv
    rcases (hmemB u).mp hu with ⟨hyu, _, huy, huz⟩
    rcases (hmemC v).mp hv with ⟨hzv, _, hvy, _⟩
    exact hc4 (hasCycleOfLength_four_of_vertices hyu huv hzv.symm hyz.symm hvy.symm huz)
  have hnoAC : ∀ u ∈ A, ∀ v ∈ C, ¬ H.Adj u v := by
    intro u hu v hv huv
    rcases (hmemA u).mp hu with ⟨hxu, _, _, huz⟩
    rcases (hmemC v).mp hv with ⟨hzv, hvx, _, _⟩
    exact hc4 (hasCycleOfLength_four_of_vertices hxu huv hzv.symm hzx hvx.symm huz)
  -- Cardinalities of A, B, C, R
  have hA_card : A.card = H.degree x - 2 := by
    have hsub : ({y, z} : Finset V) ⊆ H.neighborFinset x := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl; exact hxy; exact hzx.symm
    have heq : A = H.neighborFinset x \ {y, z} := by
      ext w; simp only [A, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨h1, _, h2, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h1.ne.symm, h2, h3⟩
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
      Finset.card_pair hyz_ne]
  have hB_card : B.card = 1 := by
    have hsub : ({x, z} : Finset V) ⊆ H.neighborFinset y := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl; exact hxy.symm; exact hyz
    have heq : B = H.neighborFinset y \ {x, z} := by
      ext w; simp only [B, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨h1, h2, _, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h1.ne.symm, h3⟩
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
      Finset.card_pair hxz_ne, hdy]
  have hC_card : C.card = 1 := by
    have hsub : ({x, y} : Finset V) ⊆ H.neighborFinset z := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl; exact hzx; exact hyz.symm
    have heq : C = H.neighborFinset z \ {x, y} := by
      ext w; simp only [C, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, h1.ne.symm⟩
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
      Finset.card_pair hxy_ne, hdz]
  have hA_ge1 : 1 ≤ A.card := by have := hdeg x; omega
  have hABC_sub : A ∪ B ∪ C ⊆ Finset.univ \ T := by
    intro w hw
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    simp only [Finset.mem_union] at hw
    rcases hw with (h | h) | h
    · exact (Finset.mem_sdiff.mp h).2
    · exact (Finset.mem_sdiff.mp h).2
    · exact (Finset.mem_sdiff.mp h).2
  have hABC_card : (A ∪ B ∪ C).card = A.card + 2 := by
    have hd1 : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hdisjAB, hB_card, hC_card]
  have hR_card : A.card + R.card = 5 := by
    have huT : (Finset.univ \ T).card = 7 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hT_card]
    have hRc : R.card = (Finset.univ \ T).card - (A ∪ B ∪ C).card := by
      simp only [R]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hABC_sub]
    have hle : (A ∪ B ∪ C).card ≤ (Finset.univ \ T).card := Finset.card_le_card hABC_sub
    omega
  -- Extract unique elements b ∈ B and c ∈ C
  obtain ⟨b, hBeq⟩ := Finset.card_eq_one.mp hB_card
  obtain ⟨c, hCeq⟩ := Finset.card_eq_one.mp hC_card
  have hbB : b ∈ B := hBeq ▸ Finset.mem_singleton_self b
  have hcC : c ∈ C := hCeq ▸ Finset.mem_singleton_self c
  rcases (hmemB b).mp hbB with ⟨hyb, hbx, hby, hbz⟩
  rcases (hmemC c).mp hcC with ⟨hzc, hcx, hcy, hcz⟩
  have hbc_ne : b ≠ c := fun h => Finset.disjoint_left.mp hdisjBC hbB (h ▸ hcC)
  -- Membership characterization of R
  have hmemR : ∀ w, w ∈ R ↔ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ w ∉ A ∧ w ≠ b ∧ w ≠ c := by
    intro w
    simp only [R, T, hBeq, hCeq, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    tauto
  -- b and c each have ≥ 2 neighbors in R (and no neighbors in A, B, C, or T\{y}, T\{z})
  have hb_nbr_R : H.neighborFinset b ⊆ insert y R := by
    intro w hw
    rw [mem_neighborFinset] at hw
    rw [Finset.mem_insert]
    by_cases hwy : w = y
    · exact Or.inl hwy
    · right
      rw [hmemR]
      refine ⟨?_, hwy, ?_, ?_, hw.ne.symm, ?_⟩
      · rintro rfl; exact Finset.disjoint_left.mp hdisjAB ((hmemA b).mpr ⟨hw.symm, hbx, hby, hbz⟩) hbB
      · rintro rfl; exact Finset.disjoint_left.mp hdisjBC hbB ((hmemC b).mpr ⟨hw.symm, hbx, hby, hbz⟩)
      · intro hwA; exact hnoAB w hwA b hbB hw.symm
      · intro hwc; exact hnoBC b hbB c hcC (hwc ▸ hw)
  have hc_nbr_R : H.neighborFinset c ⊆ insert z R := by
    intro w hw
    rw [mem_neighborFinset] at hw
    rw [Finset.mem_insert]
    by_cases hwz : w = z
    · exact Or.inl hwz
    · right
      rw [hmemR]
      refine ⟨?_, ?_, hwz, ?_, ?_, hw.ne.symm⟩
      · rintro rfl; exact Finset.disjoint_left.mp hdisjAC ((hmemA c).mpr ⟨hw.symm, hcx, hcy, hcz⟩) hcC
      · rintro rfl; exact Finset.disjoint_left.mp hdisjBC ((hmemB c).mpr ⟨hw.symm, hcx, hcy, hcz⟩) hcC
      · intro hwA; exact hnoAC w hwA c hcC hw.symm
      · intro hwb; exact hnoBC b hbB c hcC (hwb ▸ hw).symm
  have hnb_R_ge2 : 2 ≤ (H.neighborFinset b ∩ R).card := by
    have h1 : H.neighborFinset b \ {y} ⊆ H.neighborFinset b ∩ R := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
      rw [Finset.mem_inter]
      exact ⟨hw.1, (Finset.mem_insert.mp (hb_nbr_R hw.1)).resolve_left hw.2⟩
    have hy_in : y ∈ H.neighborFinset b := (mem_neighborFinset H b y).mpr hyb.symm
    have h2 : (H.neighborFinset b \ {y}).card = H.degree b - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hy_in),
        card_neighborFinset_eq_degree, Finset.card_singleton]
    have hle := Finset.card_le_card h1
    have hdb := hdeg b
    omega
  have hnc_R_ge2 : 2 ≤ (H.neighborFinset c ∩ R).card := by
    have h1 : H.neighborFinset c \ {z} ⊆ H.neighborFinset c ∩ R := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
      rw [Finset.mem_inter]
      exact ⟨hw.1, (Finset.mem_insert.mp (hc_nbr_R hw.1)).resolve_left hw.2⟩
    have hz_in : z ∈ H.neighborFinset c := (mem_neighborFinset H c z).mpr hzc.symm
    have h2 : (H.neighborFinset c \ {z}).card = H.degree c - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hz_in),
        card_neighborFinset_eq_degree, Finset.card_singleton]
    have hle := Finset.card_le_card h1
    have hdc := hdeg c
    omega
  have hbc_inter_le1 : ((H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R)).card ≤ 1 := by
    calc ((H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R)).card
        ≤ (H.neighborFinset b ∩ H.neighborFinset c).card :=
          Finset.card_le_card (fun w hw => by
            simp only [Finset.mem_inter] at hw ⊢; exact ⟨hw.1.1, hw.2.1⟩)
      _ ≤ 1 := c4_free_common_neighbors_le_one H hc4 hbc_ne
  have hR_ge3 : 3 ≤ R.card := by
    have hu := Finset.card_union_add_card_inter (H.neighborFinset b ∩ R) (H.neighborFinset c ∩ R)
    have hsub : (H.neighborFinset b ∩ R) ∪ (H.neighborFinset c ∩ R) ⊆ R :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hle := Finset.card_le_card hsub
    omega
  -- Therefore EITHER (A.card = 2 ∧ R.card = 3) OR (A.card = 1 ∧ R.card = 4)!
  have hAR_cases : (A.card = 2 ∧ R.card = 3) ∨ (A.card = 1 ∧ R.card = 4) := by omega
  rcases hAR_cases with ⟨hA2, hR3⟩ | ⟨hA1, hR4⟩
  · -- ========================================================================
    -- CASE 1: |A| = 2, |R| = 3
    -- ========================================================================
    obtain ⟨a₁, a₂, ha12_ne, hAeq⟩ := Finset.card_eq_two.mp hA2
    have ha₁A : a₁ ∈ A := hAeq ▸ by simp
    have ha₂A : a₂ ∈ A := hAeq ▸ by simp
    rcases (hmemA a₁).mp ha₁A with ⟨hxa₁, ha₁x, ha₁y, ha₁z⟩
    rcases (hmemA a₂).mp ha₂A with ⟨hxa₂, ha₂x, ha₂y, ha₂z⟩
    have hdx4 : H.degree x = 4 := by have := hdeg x; omega
    have hda₁3 : H.degree a₁ = 3 := (hcrit x a₁ hxa₁).resolve_left (by omega)
    have hda₂3 : H.degree a₂ = 3 := (hcrit x a₂ hxa₂).resolve_left (by omega)
    -- Structure of R = {r₀, r_b, r_c} from b and c
    have hbc_inter1 : ((H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R)).card = 1 := by
      have hu := Finset.card_union_add_card_inter (H.neighborFinset b ∩ R) (H.neighborFinset c ∩ R)
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (H.neighborFinset b ∩ R) ∪ (H.neighborFinset c ∩ R) ⊆ R)
      omega
    have hnb_R2 : (H.neighborFinset b ∩ R).card = 2 := by
      have hu := Finset.card_union_add_card_inter (H.neighborFinset b ∩ R) (H.neighborFinset c ∩ R)
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (H.neighborFinset b ∩ R) ∪ (H.neighborFinset c ∩ R) ⊆ R)
      omega
    have hnc_R2 : (H.neighborFinset c ∩ R).card = 2 := by
      have hu := Finset.card_union_add_card_inter (H.neighborFinset b ∩ R) (H.neighborFinset c ∩ R)
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (H.neighborFinset b ∩ R) ∪ (H.neighborFinset c ∩ R) ⊆ R)
      omega
    obtain ⟨r₀, hr0_eq⟩ := Finset.card_eq_one.mp hbc_inter1
    have hr0_mem : r₀ ∈ (H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R) :=
      hr0_eq ▸ Finset.mem_singleton_self r₀
    have hr0R : r₀ ∈ R := (Finset.mem_inter.mp (Finset.mem_inter.mp hr0_mem).1).2
    have hbr0 : H.Adj b r₀ := (mem_neighborFinset H b r₀).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hr0_mem).1).1
    have hcr0 : H.Adj c r₀ := (mem_neighborFinset H c r₀).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hr0_mem).2).1
    have hrb_card : ((H.neighborFinset b ∩ R).erase r₀).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hr0_mem).1, hnb_R2]
    have hrc_card : ((H.neighborFinset c ∩ R).erase r₀).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hr0_mem).2, hnc_R2]
    obtain ⟨r_b, hrb_eq⟩ := Finset.card_eq_one.mp hrb_card
    obtain ⟨r_c, hrc_eq⟩ := Finset.card_eq_one.mp hrc_card
    have hrb_in : r_b ∈ (H.neighborFinset b ∩ R).erase r₀ := hrb_eq ▸ Finset.mem_singleton_self r_b
    have hrc_in : r_c ∈ (H.neighborFinset c ∩ R).erase r₀ := hrc_eq ▸ Finset.mem_singleton_self r_c
    have hrb_ne0 : r_b ≠ r₀ := (Finset.mem_erase.mp hrb_in).1
    have hrc_ne0 : r_c ≠ r₀ := (Finset.mem_erase.mp hrc_in).1
    have hrbR : r_b ∈ R := (Finset.mem_inter.mp (Finset.mem_erase.mp hrb_in).2).2
    have hrcR : r_c ∈ R := (Finset.mem_inter.mp (Finset.mem_erase.mp hrc_in).2).2
    have hbrb : H.Adj b r_b := (mem_neighborFinset H b r_b).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hrb_in).2).1
    have hcrc : H.Adj c r_c := (mem_neighborFinset H c r_c).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hrc_in).2).1
    have hrb_not_c : ¬ H.Adj c r_b := by
      intro h
      have hin : r_b ∈ (H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R) :=
        Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hrb_in).2, Finset.mem_inter.mpr ⟨(mem_neighborFinset H c r_b).mpr h, hrbR⟩⟩
      rw [hr0_eq, Finset.mem_singleton] at hin
      exact hrb_ne0 hin
    have hrc_not_b : ¬ H.Adj b r_c := by
      intro h
      have hin : r_c ∈ (H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R) :=
        Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(mem_neighborFinset H b r_c).mpr h, hrcR⟩, (Finset.mem_erase.mp hrc_in).2⟩
      rw [hr0_eq, Finset.mem_singleton] at hin
      exact hrc_ne0 hin
    have hrb_rc_ne : r_b ≠ r_c := fun h => hrb_not_c (h ▸ hcrc)
    have hReq : R = {r₀, r_b, r_c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl; exact hr0R; exact hrbR; exact hrcR
      · rw [hR3, Finset.card_insert_of_notMem, Finset.card_pair hrb_rc_ne]
        simp [hrb_ne0.symm, hrc_ne0.symm]
    -- Neighbors of a₁, a₂ outside {x, a₂}/{x, a₁} lie in R and are disjoint
    have ha_nbr_sub : ∀ u ∈ A, H.neighborFinset u ⊆ {x, a₁, a₂} ∪ R := by
      intro u hu w hw
      rw [mem_neighborFinset] at hw
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      by_cases hwx : w = x; · exact Or.inl (Or.inl hwx)
      by_cases hwa1 : w = a₁; · exact Or.inl (Or.inr (Or.inl hwa1))
      by_cases hwa2 : w = a₂; · exact Or.inl (Or.inr (Or.inr hwa2))
      right
      rw [hmemR]
      refine ⟨hwx, ?_, ?_, ?_, ?_, ?_⟩
      · rintro rfl
        have huB : u ∈ B := (hmemB u).mpr ⟨hw.symm, ((hmemA u).mp hu).2⟩
        exact Finset.disjoint_left.mp hdisjAB hu huB
      · rintro rfl
        have huC : u ∈ C := (hmemC u).mpr ⟨hw.symm, ((hmemA u).mp hu).2⟩
        exact Finset.disjoint_left.mp hdisjAC hu huC
      · rw [hAeq]; simp [hwa1, hwa2]
      · intro hwb; exact hnoAB u hu b hbB (hwb ▸ hw)
      · intro hwc; exact hnoAC u hu c hcC (hwc ▸ hw)
    have ha12_R_disj : Disjoint (H.neighborFinset a₁ ∩ R) (H.neighborFinset a₂ ∩ R) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 : H.Adj a₁ r := (mem_neighborFinset H a₁ r).mp (Finset.mem_inter.mp hr1).1
      have h2 : H.Adj a₂ r := (mem_neighborFinset H a₂ r).mp (Finset.mem_inter.mp hr2).1
      have hrx : x ≠ r := ((hmemR r).mp (Finset.mem_inter.mp hr1).2).1.symm
      exact hc4 (hasCycleOfLength_four_of_vertices hxa₁ h1 h2.symm hxa₂.symm hrx ha12_ne)
    -- Force a₁ ~ a₂ (else both have ≥ 2 neighbors in R, contradicting |R| = 3)
    have ha12_adj : H.Adj a₁ a₂ := by
      by_contra hna
      have h1 : 2 ≤ (H.neighborFinset a₁ ∩ R).card := by
        have hsub : H.neighborFinset a₁ \ {x} ⊆ H.neighborFinset a₁ ∩ R := by
          intro w hw
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
          rw [Finset.mem_inter]
          refine ⟨hw.1, ?_⟩
          have hm := ha_nbr_sub a₁ ha₁A hw.1
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with (hwx | hwa1 | hwa2) | hR
          · exact absurd hwx hw.2
          · exact absurd ((mem_neighborFinset H a₁ w).mp hw.1) (hwa1 ▸ H.loopless.irrefl a₁)
          · exact absurd ((mem_neighborFinset H a₁ w).mp hw.1) (hwa2 ▸ hna)
          · exact hR
        have hle := Finset.card_le_card hsub
        have hxin : x ∈ H.neighborFinset a₁ := (mem_neighborFinset H a₁ x).mpr hxa₁.symm
        have hc : (H.neighborFinset a₁ \ {x}).card = H.degree a₁ - 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hxin),
            card_neighborFinset_eq_degree, Finset.card_singleton]
        omega
      have h2 : 2 ≤ (H.neighborFinset a₂ ∩ R).card := by
        have hsub : H.neighborFinset a₂ \ {x} ⊆ H.neighborFinset a₂ ∩ R := by
          intro w hw
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
          rw [Finset.mem_inter]
          refine ⟨hw.1, ?_⟩
          have hm := ha_nbr_sub a₂ ha₂A hw.1
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with (hwx | hwa1 | hwa2) | hR
          · exact absurd hwx hw.2
          · exact absurd ((mem_neighborFinset H a₂ w).mp hw.1).symm (hwa1 ▸ hna)
          · exact absurd ((mem_neighborFinset H a₂ w).mp hw.1) (hwa2 ▸ H.loopless.irrefl a₂)
          · exact hR
        have hle := Finset.card_le_card hsub
        have hxin : x ∈ H.neighborFinset a₂ := (mem_neighborFinset H a₂ x).mpr hxa₂.symm
        have hc : (H.neighborFinset a₂ \ {x}).card = H.degree a₂ - 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hxin),
            card_neighborFinset_eq_degree, Finset.card_singleton]
        omega
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (H.neighborFinset a₁ ∩ R) ∪ (H.neighborFinset a₂ ∩ R) ⊆ R)
      rw [Finset.card_union_of_disjoint ha12_R_disj] at hle
      omega
    -- Since deg(a₁) = deg(a₂) = 3 and both hit {x, other}, each has exactly 1 neighbor in R
    have ha1_R_card : (H.neighborFinset a₁ ∩ R).card = 1 := by
      have heq : H.neighborFinset a₁ ∩ R = H.neighborFinset a₁ \ {x, a₂} := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨hw, hwR⟩
          have h := (hmemR w).mp hwR
          exact ⟨hw, h.1, fun hwa2 => h.2.2.2.1 (hwa2 ▸ ha₂A)⟩
        · rintro ⟨hw, hwx, hwa2⟩
          refine ⟨hw, ?_⟩
          have hm := ha_nbr_sub a₁ ha₁A hw
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with (hwx' | hwa1' | hwa2') | hR
          · exact absurd hwx' hwx
          · exact absurd ((mem_neighborFinset H a₁ w).mp hw) (hwa1' ▸ H.loopless.irrefl a₁)
          · exact absurd hwa2' hwa2
          · exact hR
      have hsub : ({x, a₂} : Finset V) ⊆ H.neighborFinset a₁ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [mem_neighborFinset]; rcases hw with rfl | rfl; exact hxa₁.symm; exact ha12_adj
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
        Finset.card_pair ha₂x.symm, hda₁3]
    have ha2_R_card : (H.neighborFinset a₂ ∩ R).card = 1 := by
      have heq : H.neighborFinset a₂ ∩ R = H.neighborFinset a₂ \ {x, a₁} := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨hw, hwR⟩
          have h := (hmemR w).mp hwR
          exact ⟨hw, h.1, fun hwa1 => h.2.2.2.1 (hwa1 ▸ ha₁A)⟩
        · rintro ⟨hw, hwx, hwa1⟩
          refine ⟨hw, ?_⟩
          have hm := ha_nbr_sub a₂ ha₂A hw
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with (hwx' | hwa1' | hwa2') | hR
          · exact absurd hwx' hwx
          · exact absurd hwa1' hwa1
          · exact absurd ((mem_neighborFinset H a₂ w).mp hw) (hwa2' ▸ H.loopless.irrefl a₂)
          · exact hR
      have hsub : ({x, a₁} : Finset V) ⊆ H.neighborFinset a₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [mem_neighborFinset]; rcases hw with rfl | rfl; exact hxa₂.symm; exact ha12_adj.symm
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
        Finset.card_pair ha₁x.symm, hda₂3]
    obtain ⟨ra1, hra1_eq⟩ := Finset.card_eq_one.mp ha1_R_card
    obtain ⟨ra2, hra2_eq⟩ := Finset.card_eq_one.mp ha2_R_card
    have hra1_in : ra1 ∈ H.neighborFinset a₁ ∩ R := hra1_eq ▸ Finset.mem_singleton_self ra1
    have hra2_in : ra2 ∈ H.neighborFinset a₂ ∩ R := hra2_eq ▸ Finset.mem_singleton_self ra2
    have hra1_R : ra1 ∈ R := (Finset.mem_inter.mp hra1_in).2
    have hra2_R : ra2 ∈ R := (Finset.mem_inter.mp hra2_in).2
    have ha1_ra1 : H.Adj a₁ ra1 := (mem_neighborFinset H a₁ ra1).mp (Finset.mem_inter.mp hra1_in).1
    have ha2_ra2 : H.Adj a₂ ra2 := (mem_neighborFinset H a₂ ra2).mp (Finset.mem_inter.mp hra2_in).1
    have hra12_ne : ra1 ≠ ra2 := fun h => Finset.disjoint_left.mp ha12_R_disj hra1_in (h ▸ hra2_in)
    -- Neither r_b nor r_c can be unhit by {a₁, a₂}
    have hrb_hit : r_b = ra1 ∨ r_b = ra2 := by
      by_contra hno
      push Not at hno
      have hsub : H.neighborFinset r_b ⊆ {b, r₀, r_c} := by
        intro w hw
        rw [mem_neighborFinset] at hw
        have hrb_info := (hmemR r_b).mp hrbR
        by_cases hwR : w ∈ R
        · rw [hReq] at hwR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
          rcases hwR with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact absurd (h2 ▸ hw) (H.loopless.irrefl r_b)
          · exact Or.inr (Or.inr h3)
        · -- w ∉ R, so w ∈ T ∪ A ∪ {b, c}
          by_cases hwb : w = b
          · simp [hwb]
          exfalso
          have hmem_other : w = x ∨ w = y ∨ w = z ∨ w ∈ A ∨ w = c := by
            by_contra hall
            push Not at hall
            exact hwR ((hmemR w).mpr ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hwb, hall.2.2.2.2⟩)
          rcases hmem_other with rfl | rfl | rfl | hwA | rfl
          · exact hrb_info.2.2.2.1 ((hmemA r_b).mpr ⟨hw.symm, hrb_info.1, hrb_info.2.1, hrb_info.2.2.1⟩)
          · exact hrb_info.2.2.2.2.1 (Finset.mem_singleton.mp (hBeq ▸ (hmemB r_b).mpr ⟨hw.symm, hrb_info.1, hrb_info.2.1, hrb_info.2.2.1⟩))
          · exact hrb_info.2.2.2.2.2 (Finset.mem_singleton.mp (hCeq ▸ (hmemC r_b).mpr ⟨hw.symm, hrb_info.1, hrb_info.2.1, hrb_info.2.2.1⟩))
          · rw [hAeq] at hwA; simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
            rcases hwA with hwa1 | hwa2
            · have hin : r_b ∈ H.neighborFinset a₁ ∩ R := Finset.mem_inter.mpr ⟨(mem_neighborFinset H a₁ r_b).mpr (hwa1 ▸ hw).symm, hrbR⟩
              rw [hra1_eq, Finset.mem_singleton] at hin; exact hno.1 hin
            · have hin : r_b ∈ H.neighborFinset a₂ ∩ R := Finset.mem_inter.mpr ⟨(mem_neighborFinset H a₂ r_b).mpr (hwa2 ▸ hw).symm, hrbR⟩
              rw [hra2_eq, Finset.mem_singleton] at hin; exact hno.2 hin
          · exact hrb_not_c hw.symm
      have heq : H.neighborFinset r_b = {b, r₀, r_c} := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [card_neighborFinset_eq_degree]
        have hle3 : ({b, r₀, r_c} : Finset V).card ≤ 3 := by
          calc ({b, r₀, r_c} : Finset V).card ≤ ({r₀, r_c} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ 3 := by rw [Finset.card_pair hrc_ne0.symm]
        have := hdeg r_b; omega
      have hrb_r0 : H.Adj r_b r₀ := (mem_neighborFinset H r_b r₀).mp (heq ▸ by simp)
      have hrb_rc : H.Adj r_b r_c := (mem_neighborFinset H r_b r_c).mp (heq ▸ by simp)
      have hc_ne_rb : c ≠ r_b := ((hmemR r_b).mp hrbR).2.2.2.2.2.symm
      exact hc4 (hasCycleOfLength_four_of_vertices hcr0 hrb_r0.symm hrb_rc hcrc.symm hc_ne_rb hrc_ne0.symm)
    have hrc_hit : r_c = ra1 ∨ r_c = ra2 := by
      by_contra hno
      push Not at hno
      have hsub : H.neighborFinset r_c ⊆ {c, r₀, r_b} := by
        intro w hw
        rw [mem_neighborFinset] at hw
        have hrc_info := (hmemR r_c).mp hrcR
        by_cases hwR : w ∈ R
        · rw [hReq] at hwR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
          rcases hwR with h1 | h2 | h3
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
          · exact absurd (h3 ▸ hw) (H.loopless.irrefl r_c)
        · by_cases hwc : w = c
          · simp [hwc]
          exfalso
          have hmem_other : w = x ∨ w = y ∨ w = z ∨ w ∈ A ∨ w = b := by
            by_contra hall
            push Not at hall
            exact hwR ((hmemR w).mpr ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2, hwc⟩)
          rcases hmem_other with rfl | rfl | rfl | hwA | rfl
          · exact hrc_info.2.2.2.1 ((hmemA r_c).mpr ⟨hw.symm, hrc_info.1, hrc_info.2.1, hrc_info.2.2.1⟩)
          · exact hrc_info.2.2.2.2.1 (Finset.mem_singleton.mp (hBeq ▸ (hmemB r_c).mpr ⟨hw.symm, hrc_info.1, hrc_info.2.1, hrc_info.2.2.1⟩))
          · exact hrc_info.2.2.2.2.2 (Finset.mem_singleton.mp (hCeq ▸ (hmemC r_c).mpr ⟨hw.symm, hrc_info.1, hrc_info.2.1, hrc_info.2.2.1⟩))
          · rw [hAeq] at hwA; simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
            rcases hwA with hwa1 | hwa2
            · have hin : r_c ∈ H.neighborFinset a₁ ∩ R := Finset.mem_inter.mpr ⟨(mem_neighborFinset H a₁ r_c).mpr (hwa1 ▸ hw).symm, hrcR⟩
              rw [hra1_eq, Finset.mem_singleton] at hin; exact hno.1 hin
            · have hin : r_c ∈ H.neighborFinset a₂ ∩ R := Finset.mem_inter.mpr ⟨(mem_neighborFinset H a₂ r_c).mpr (hwa2 ▸ hw).symm, hrcR⟩
              rw [hra2_eq, Finset.mem_singleton] at hin; exact hno.2 hin
          · exact hrc_not_b hw.symm
      have heq : H.neighborFinset r_c = {c, r₀, r_b} := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [card_neighborFinset_eq_degree]
        have hle3 : ({c, r₀, r_b} : Finset V).card ≤ 3 := by
          calc ({c, r₀, r_b} : Finset V).card ≤ ({r₀, r_b} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ 3 := by rw [Finset.card_pair hrb_ne0.symm]
        have := hdeg r_c; omega
      have hrc_r0 : H.Adj r_c r₀ := (mem_neighborFinset H r_c r₀).mp (heq ▸ by simp)
      have hrc_rb : H.Adj r_c r_b := (mem_neighborFinset H r_c r_b).mp (heq ▸ by simp)
      have hb_ne_rc : b ≠ r_c := ((hmemR r_c).mp hrcR).2.2.2.2.1.symm
      exact hc4 (hasCycleOfLength_four_of_vertices hbr0 hrc_r0.symm hrc_rb hbrb.symm hb_ne_rc hrb_ne0.symm)
    -- Construct the explicit 8-cycle x - a₁ - r_b - b - r₀ - c - r_c - a₂ - x (up to swapping a₁, a₂)
    have hdistinct8 : ∀ (p q : V), p ∈ A → q ∈ A → p ≠ q →
        ([x, p, r_b, b, r₀, c, r_c, q] : List V).Nodup := by
      intro p q hp hq hpq
      have hpx := ((hmemA p).mp hp).2.1
      have hqx := ((hmemA q).mp hq).2.1
      have hpb : p ≠ b := fun h => Finset.disjoint_left.mp hdisjAB hp (h ▸ hbB)
      have hpc : p ≠ c := fun h => Finset.disjoint_left.mp hdisjAC hp (h ▸ hcC)
      have hqb : q ≠ b := fun h => Finset.disjoint_left.mp hdisjAB hq (h ▸ hbB)
      have hqc : q ≠ c := fun h => Finset.disjoint_left.mp hdisjAC hq (h ▸ hcC)
      have hr0_i := (hmemR r₀).mp hr0R
      have hrb_i := (hmemR r_b).mp hrbR
      have hrc_i := (hmemR r_c).mp hrcR
      have hp_rb : p ≠ r_b := fun h => hrb_i.2.2.2.1 (h ▸ hp)
      have hp_r0 : p ≠ r₀ := fun h => hr0_i.2.2.2.1 (h ▸ hp)
      have hp_rc : p ≠ r_c := fun h => hrc_i.2.2.2.1 (h ▸ hp)
      have hq_rb : q ≠ r_b := fun h => hrb_i.2.2.2.1 (h ▸ hq)
      have hq_r0 : q ≠ r₀ := fun h => hr0_i.2.2.2.1 (h ▸ hq)
      have hq_rc : q ≠ r_c := fun h => hrc_i.2.2.2.1 (h ▸ hq)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      exact ⟨⟨hpx.symm, hrb_i.1.symm, hbx.symm, hr0_i.1.symm, hcx.symm, hrc_i.1.symm, hqx.symm⟩,
        ⟨hp_rb, hpb, hp_r0, hpc, hp_rc, hpq⟩,
        ⟨hrb_i.2.2.2.2.1, hrb_ne0, hrb_i.2.2.2.2.2, hrb_rc_ne, hq_rb.symm⟩,
        ⟨hr0_i.2.2.2.2.1.symm, hbc_ne, hrc_i.2.2.2.2.1.symm, hqb.symm⟩,
        ⟨hr0_i.2.2.2.2.2, hrc_ne0.symm, hq_r0.symm⟩,
        ⟨hrc_i.2.2.2.2.2.symm, hqc.symm⟩,
        hq_rc.symm⟩
    rcases hrb_hit with hrb1 | hrb2
    · rcases hrc_hit with hrc1 | hrc2
      · exact absurd (hrb1.trans hrc1.symm) hrb_rc_ne
      · exact hasCycleOfLength_eight_of_vertices
          hxa₁ (hrb1 ▸ ha1_ra1) hbrb.symm hbr0 hcr0.symm hcrc (hrc2 ▸ ha2_ra2).symm hxa₂.symm
          (hdistinct8 a₁ a₂ ha₁A ha₂A ha12_ne)
    · rcases hrc_hit with hrc1 | hrc2
      · exact hasCycleOfLength_eight_of_vertices
          hxa₂ (hrb2 ▸ ha2_ra2) hbrb.symm hbr0 hcr0.symm hcrc (hrc1 ▸ ha1_ra1).symm hxa₁.symm
          (hdistinct8 a₂ a₁ ha₂A ha₁A ha12_ne.symm)
      · exact absurd (hrb2.trans hrc2.symm) hrb_rc_ne
  · -- ========================================================================
    -- CASE 2: |A| = 1, |R| = 4
    -- ========================================================================
    obtain ⟨a, hAeq⟩ := Finset.card_eq_one.mp hA1
    have haA : a ∈ A := hAeq ▸ Finset.mem_singleton_self a
    rcases (hmemA a).mp haA with ⟨hxa, hax, hay, haz⟩
    have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hdisjAB haA (h ▸ hbB)
    have hac_ne : a ≠ c := fun h => Finset.disjoint_left.mp hdisjAC haA (h ▸ hcC)
    have ha_nbr_R : H.neighborFinset a ⊆ insert x R := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.mem_insert]
      by_cases hwx : w = x
      · exact Or.inl hwx
      · right
        rw [hmemR]
        refine ⟨hwx, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl; exact Finset.disjoint_left.mp hdisjAB haA ((hmemB a).mpr ⟨hw.symm, hax, hay, haz⟩)
        · rintro rfl; exact Finset.disjoint_left.mp hdisjAC haA ((hmemC a).mpr ⟨hw.symm, hax, hay, haz⟩)
        · rw [hAeq, Finset.mem_singleton]; exact hw.ne.symm
        · intro hwb; exact hnoAB a haA b hbB (hwb ▸ hw)
        · intro hwc; exact hnoAC a haA c hcC (hwc ▸ hw)
    have hna_R_ge2 : 2 ≤ (H.neighborFinset a ∩ R).card := by
      have h1 : H.neighborFinset a \ {x} ⊆ H.neighborFinset a ∩ R := by
        intro w hw
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
        rw [Finset.mem_inter]
        exact ⟨hw.1, (Finset.mem_insert.mp (ha_nbr_R hw.1)).resolve_left hw.2⟩
      have hx_in : x ∈ H.neighborFinset a := (mem_neighborFinset H a x).mpr hxa.symm
      have h2 : (H.neighborFinset a \ {x}).card = H.degree a - 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hx_in),
          card_neighborFinset_eq_degree, Finset.card_singleton]
      have hle := Finset.card_le_card h1
      have hda := hdeg a
      omega
    -- Every r ∈ R has all its neighbors inside {a, b, c} ∪ R
    have hR_nbr_sub : ∀ r ∈ R, H.neighborFinset r ⊆ ({a, b, c} : Finset V) ∪ R := by
      intro r hr w hw
      rw [mem_neighborFinset] at hw
      have hr_i := (hmemR r).mp hr
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      by_cases hwa : w = a; · exact Or.inl (Or.inl hwa)
      by_cases hwb : w = b; · exact Or.inl (Or.inr (Or.inl hwb))
      by_cases hwc : w = c; · exact Or.inl (Or.inr (Or.inr hwc))
      right
      rw [hmemR]
      refine ⟨?_, ?_, ?_, ?_, hwb, hwc⟩
      · rintro rfl; exact hr_i.2.2.2.1 ((hmemA r).mpr ⟨hw.symm, hr_i.1, hr_i.2.1, hr_i.2.2.1⟩)
      · rintro rfl; exact hr_i.2.2.2.2.1 (Finset.mem_singleton.mp (hBeq ▸ (hmemB r).mpr ⟨hw.symm, hr_i.1, hr_i.2.1, hr_i.2.2.1⟩))
      · rintro rfl; exact hr_i.2.2.2.2.2 (Finset.mem_singleton.mp (hCeq ▸ (hmemC r).mpr ⟨hw.symm, hr_i.1, hr_i.2.1, hr_i.2.2.1⟩))
      · rw [hAeq, Finset.mem_singleton]; exact hwa
    -- Split on whether some r₀ ∈ R is adjacent to all three of a, b, c
    by_cases htriple : ∃ r₀ ∈ R, H.Adj a r₀ ∧ H.Adj b r₀ ∧ H.Adj c r₀
    · -- SUBCASE 2a: Some r₀ ∈ R hits all three of a, b, c!
      rcases htriple with ⟨r₀, hr0R, har0, hbr0, hcr0⟩
      have ha_other : ((H.neighborFinset a ∩ R).erase r₀).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset H a r₀).mpr har0, hr0R⟩)]
        omega
      have hb_other : ((H.neighborFinset b ∩ R).erase r₀).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset H b r₀).mpr hbr0, hr0R⟩)]
        omega
      have hc_other : ((H.neighborFinset c ∩ R).erase r₀).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset H c r₀).mpr hcr0, hr0R⟩)]
        omega
      rcases ha_other with ⟨r_a, hra_in⟩
      rcases hb_other with ⟨r_b, hrb_in⟩
      rcases hc_other with ⟨r_c, hrc_in⟩
      have hra_ne0 : r_a ≠ r₀ := (Finset.mem_erase.mp hra_in).1
      have hrb_ne0 : r_b ≠ r₀ := (Finset.mem_erase.mp hrb_in).1
      have hrc_ne0 : r_c ≠ r₀ := (Finset.mem_erase.mp hrc_in).1
      have hraR : r_a ∈ R := (Finset.mem_inter.mp (Finset.mem_erase.mp hra_in).2).2
      have hrbR : r_b ∈ R := (Finset.mem_inter.mp (Finset.mem_erase.mp hrb_in).2).2
      have hrcR : r_c ∈ R := (Finset.mem_inter.mp (Finset.mem_erase.mp hrc_in).2).2
      have hara : H.Adj a r_a := (mem_neighborFinset H a r_a).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hra_in).2).1
      have hbrb : H.Adj b r_b := (mem_neighborFinset H b r_b).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hrb_in).2).1
      have hcrc : H.Adj c r_c := (mem_neighborFinset H c r_c).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hrc_in).2).1
      have hra_rb_ne : r_a ≠ r_b := by
        rintro rfl
        exact hc4 (hasCycleOfLength_four_of_vertices har0 hbr0.symm hbrb hara.symm hab_ne hra_ne0.symm)
      have hra_rc_ne : r_a ≠ r_c := by
        rintro rfl
        exact hc4 (hasCycleOfLength_four_of_vertices har0 hcr0.symm hcrc hara.symm hac_ne hra_ne0.symm)
      have hrb_rc_ne : r_b ≠ r_c := by
        rintro rfl
        exact hc4 (hasCycleOfLength_four_of_vertices hbr0 hcr0.symm hcrc hbrb.symm hbc_ne hrb_ne0.symm)
      have hReq : R = {r₀, r_a, r_b, r_c} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl; exact hr0R; exact hraR; exact hrbR; exact hrcR
        · rw [hR4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_pair hrb_rc_ne]
          · simp [hra_rb_ne, hra_rc_ne]
          · simp [hra_ne0.symm, hrb_ne0.symm, hrc_ne0.symm]
      -- r_a cannot hit b or c (else C_4 with r₀), and cannot hit r₀ (else it can't hit r_b or r_c, deg ≤ 2)
      have hra_not_b : ¬ H.Adj b r_a := fun h =>
        hc4 (hasCycleOfLength_four_of_vertices har0 hbr0.symm h hara.symm hab_ne hra_ne0.symm)
      have hra_not_c : ¬ H.Adj c r_a := fun h =>
        hc4 (hasCycleOfLength_four_of_vertices har0 hcr0.symm h hara.symm hac_ne hra_ne0.symm)
      have hra_not_r0 : ¬ H.Adj r_a r₀ := by
        intro hr0a
        have hsub : H.neighborFinset r_a ⊆ {a, r₀} := by
          intro w hw
          have hmem := hR_nbr_sub r_a hraR hw
          rw [mem_neighborFinset] at hw
          rw [hReq] at hmem
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with (h1 | h2 | h3) | (h4 | h5 | h6 | h7)
          · exact Or.inl h1
          · exact absurd (h2 ▸ hw).symm hra_not_b
          · exact absurd (h3 ▸ hw).symm hra_not_c
          · exact Or.inr h4
          · exact absurd (h5 ▸ hw) (H.loopless.irrefl r_a)
          · exfalso
            have hb_ne_ra : b ≠ r_a := ((hmemR r_a).mp hraR).2.2.2.2.1.symm
            exact hc4 (hasCycleOfLength_four_of_vertices hbr0 hr0a.symm (h6 ▸ hw) hbrb.symm hb_ne_ra hrb_ne0.symm)
          · exfalso
            have hc_ne_ra : c ≠ r_a := ((hmemR r_a).mp hraR).2.2.2.2.2.symm
            exact hc4 (hasCycleOfLength_four_of_vertices hcr0 hr0a.symm (h7 ▸ hw) hcrc.symm hc_ne_ra hrc_ne0.symm)
        have hle := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree] at hle
        have h2 : ({a, r₀} : Finset V).card ≤ 2 := Finset.card_le_two
        have := hdeg r_a
        omega
      -- Therefore H.neighborFinset r_a ⊆ {a, r_b, r_c}, forcing H.Adj r_a r_c!
      have hra_sub : H.neighborFinset r_a ⊆ {a, r_b, r_c} := by
        intro w hw
        have hmem := hR_nbr_sub r_a hraR hw
        rw [mem_neighborFinset] at hw
        rw [hReq] at hmem
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with (h1 | h2 | h3) | (h4 | h5 | h6 | h7)
        · exact Or.inl h1
        · exact absurd (h2 ▸ hw).symm hra_not_b
        · exact absurd (h3 ▸ hw).symm hra_not_c
        · exact absurd (h4 ▸ hw) hra_not_r0
        · exact absurd (h5 ▸ hw) (H.loopless.irrefl r_a)
        · exact Or.inr (Or.inl h6)
        · exact Or.inr (Or.inr h7)
      have hra_eq : H.neighborFinset r_a = {a, r_b, r_c} := by
        apply Finset.eq_of_subset_of_card_le hra_sub
        rw [card_neighborFinset_eq_degree]
        have h3 : ({a, r_b, r_c} : Finset V).card ≤ 3 := by
          calc ({a, r_b, r_c} : Finset V).card ≤ ({r_b, r_c} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ 3 := by rw [Finset.card_pair hrb_rc_ne]
        have := hdeg r_a; omega
      have hra_rc : H.Adj r_a r_c := (mem_neighborFinset H r_a r_c).mp (hra_eq ▸ by simp)
      -- Explicit 8-cycle: x - y - b - r₀ - c - r_c - r_a - a - x!
      have hr0_i := (hmemR r₀).mp hr0R
      have hra_i := (hmemR r_a).mp hraR
      have hrc_i := (hmemR r_c).mp hrcR
      have ha_r0 : a ≠ r₀ := fun h => hr0_i.2.2.2.1 (h ▸ haA)
      have ha_ra : a ≠ r_a := fun h => hra_i.2.2.2.1 (h ▸ haA)
      have ha_rc : a ≠ r_c := fun h => hrc_i.2.2.2.1 (h ▸ haA)
      have hnd8 : ([x, y, b, r₀, c, r_c, r_a, a] : List V).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hxy_ne, hbx.symm, hr0_i.1.symm, hcx.symm, hrc_i.1.symm, hra_i.1.symm, hax.symm⟩,
          ⟨hby.symm, hr0_i.2.1.symm, hcy.symm, hrc_i.2.1.symm, hra_i.2.1.symm, hay.symm⟩,
          ⟨hr0_i.2.2.2.2.1.symm, hbc_ne, hrc_i.2.2.2.2.1.symm, hra_i.2.2.2.2.1.symm, hab_ne.symm⟩,
          ⟨hr0_i.2.2.2.2.2, hrc_ne0.symm, hra_ne0.symm, ha_r0.symm⟩,
          ⟨hrc_i.2.2.2.2.2.symm, hra_i.2.2.2.2.2.symm, hac_ne.symm⟩,
          ⟨hra_rc_ne.symm, ha_rc.symm⟩,
          ha_ra.symm⟩
      exact hasCycleOfLength_eight_of_vertices
        hxy hyb hbr0 hcr0.symm hcrc hra_rc.symm hara.symm hxa.symm hnd8
    · -- SUBCASE 2b: No r ∈ R hits all three of a, b, c!
      push Not at htriple
      -- Helper: no u ∈ {a, b, c} can have ≥ 3 neighbors in R
      have hdeg_R_eq2 : ∀ u v w : V, ({u, v, w} : Finset V) = {a, b, c} →
          u ≠ v → v ≠ w → u ≠ w →
          2 ≤ (H.neighborFinset u ∩ R).card →
          2 ≤ (H.neighborFinset v ∩ R).card →
          2 ≤ (H.neighborFinset w ∩ R).card →
          (H.neighborFinset u ∩ R).card = 2 := by
        intro u v w hset huv hvw huw hu2 hv2 hw2
        have hle_R : (H.neighborFinset u ∩ R).card ≤ 4 := hR4 ▸ Finset.card_le_card Finset.inter_subset_right
        have hne4 : (H.neighborFinset u ∩ R).card ≠ 4 := by
          intro h4
          have heq : H.neighborFinset u ∩ R = R :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have hsub : H.neighborFinset v ∩ R ⊆ H.neighborFinset u ∩ H.neighborFinset v := by
            intro r hr
            have hrR : r ∈ R := (Finset.mem_inter.mp hr).2
            rw [← heq] at hrR
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hrR).1, (Finset.mem_inter.mp hr).1⟩
          have hle1 := c4_free_common_neighbors_le_one H hc4 huv
          have := Finset.card_le_card hsub
          omega
        have hne3 : (H.neighborFinset u ∩ R).card ≠ 3 := by
          intro h3
          have hrem : (R \ (H.neighborFinset u ∩ R)).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, hR4, h3]
          obtain ⟨r₄, hr4_eq⟩ := Finset.card_eq_one.mp hrem
          have hr4_in : r₄ ∈ R \ (H.neighborFinset u ∩ R) := hr4_eq ▸ Finset.mem_singleton_self r₄
          have hr4R : r₄ ∈ R := (Finset.mem_sdiff.mp hr4_in).1
          have hr4_not_u : ¬ H.Adj u r₄ := fun h =>
            (Finset.mem_sdiff.mp hr4_in).2 (Finset.mem_inter.mpr ⟨(mem_neighborFinset H u r₄).mpr h, hr4R⟩)
          have hu_eq : H.neighborFinset u ∩ R = R.erase r₄ := by
            apply Finset.eq_of_subset_of_card_le
            · intro r hr
              refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hr).2⟩
              intro hr4; exact hr4_not_u ((mem_neighborFinset H u r₄).mp (hr4 ▸ (Finset.mem_inter.mp hr).1))
            · rw [Finset.card_erase_of_mem hr4R, hR4, h3]
          -- Both v and w have ≤ 1 neighbor in N_R(u), so BOTH must hit r₄ and each hits 1 in N_R(u)
          have hv_inter_le1 : ((H.neighborFinset v ∩ R) ∩ (H.neighborFinset u ∩ R)).card ≤ 1 :=
            le_trans (Finset.card_le_card (fun r hr => by simp only [Finset.mem_inter] at hr ⊢; exact ⟨hr.1.1, hr.2.1⟩))
              (c4_free_common_neighbors_le_one H hc4 huv.symm)
          have hw_inter_le1 : ((H.neighborFinset w ∩ R) ∩ (H.neighborFinset u ∩ R)).card ≤ 1 :=
            le_trans (Finset.card_le_card (fun r hr => by simp only [Finset.mem_inter] at hr ⊢; exact ⟨hr.1.1, hr.2.1⟩))
              (c4_free_common_neighbors_le_one H hc4 huw.symm)
          have hvr4 : H.Adj v r₄ := by
            by_contra hno
            have hsub : H.neighborFinset v ∩ R ⊆ (H.neighborFinset v ∩ R) ∩ (H.neighborFinset u ∩ R) := by
              intro r hr
              refine Finset.mem_inter.mpr ⟨hr, ?_⟩
              rw [hu_eq]
              refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hr).2⟩
              intro hr4; exact hno ((mem_neighborFinset H v r₄).mp (hr4 ▸ (Finset.mem_inter.mp hr).1))
            have := Finset.card_le_card hsub; omega
          have hwr4 : H.Adj w r₄ := by
            by_contra hno
            have hsub : H.neighborFinset w ∩ R ⊆ (H.neighborFinset w ∩ R) ∩ (H.neighborFinset u ∩ R) := by
              intro r hr
              refine Finset.mem_inter.mpr ⟨hr, ?_⟩
              rw [hu_eq]
              refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hr).2⟩
              intro hr4; exact hno ((mem_neighborFinset H w r₄).mp (hr4 ▸ (Finset.mem_inter.mp hr).1))
            have := Finset.card_le_card hsub; omega
          have hv_in_u : ((H.neighborFinset v ∩ R).erase r₄).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset H v r₄).mpr hvr4, hr4R⟩)]
            omega
          have hw_in_u : ((H.neighborFinset w ∩ R).erase r₄).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset H w r₄).mpr hwr4, hr4R⟩)]
            omega
          rcases hv_in_u with ⟨r₁, hr1_in⟩
          rcases hw_in_u with ⟨r₂, hr2_in⟩
          have hr1_ne4 : r₁ ≠ r₄ := (Finset.mem_erase.mp hr1_in).1
          have hr2_ne4 : r₂ ≠ r₄ := (Finset.mem_erase.mp hr2_in).1
          have hr1R : r₁ ∈ R := (Finset.mem_inter.mp (Finset.mem_erase.mp hr1_in).2).2
          have hr2R : r₂ ∈ R := (Finset.mem_inter.mp (Finset.mem_erase.mp hr2_in).2).2
          have hvr1 : H.Adj v r₁ := (mem_neighborFinset H v r₁).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hr1_in).2).1
          have hwr2 : H.Adj w r₂ := (mem_neighborFinset H w r₂).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hr2_in).2).1
          have hur1 : H.Adj u r₁ := (mem_neighborFinset H u r₁).mp (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_erase.mpr ⟨hr1_ne4, hr1R⟩)).1
          have hur2 : H.Adj u r₂ := (mem_neighborFinset H u r₂).mp (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_erase.mpr ⟨hr2_ne4, hr2R⟩)).1
          have hr12_ne : r₁ ≠ r₂ := by
            rintro rfl
            exact hc4 (hasCycleOfLength_four_of_vertices hvr4 hwr4.symm hwr2 hvr1.symm hvw hr1_ne4.symm)
          -- Extract the 3rd element r₃ of N_R(u) = R.erase r₄
          have hr3_card : (((R.erase r₄).erase r₁).erase r₂).card = 1 := by
            have h1 : r₁ ∈ R.erase r₄ := Finset.mem_erase.mpr ⟨hr1_ne4, hr1R⟩
            have h2 : r₂ ∈ (R.erase r₄).erase r₁ := Finset.mem_erase.mpr ⟨hr12_ne.symm, Finset.mem_erase.mpr ⟨hr2_ne4, hr2R⟩⟩
            rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hr4R, hR4]
          obtain ⟨r₃, hr3_eq⟩ := Finset.card_eq_one.mp hr3_card
          have hr3_in : r₃ ∈ ((R.erase r₄).erase r₁).erase r₂ := hr3_eq ▸ Finset.mem_singleton_self r₃
          have hr3_ne2 : r₃ ≠ r₂ := (Finset.mem_erase.mp hr3_in).1
          have hr3_ne1 : r₃ ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr3_in).2).1
          have hr3_ne4 : r₃ ≠ r₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr3_in).2).2).1
          have hr3R : r₃ ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr3_in).2).2).2
          have hur3 : H.Adj u r₃ := (mem_neighborFinset H u r₃).mp (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_erase.mpr ⟨hr3_ne4, hr3R⟩)).1
          have hr3_not_v : ¬ H.Adj v r₃ := fun h =>
            hc4 (hasCycleOfLength_four_of_vertices hur1 hvr1.symm h hur3.symm huv hr3_ne1.symm)
          have hr3_not_w : ¬ H.Adj w r₃ := fun h =>
            hc4 (hasCycleOfLength_four_of_vertices hur2 hwr2.symm h hur3.symm huw hr3_ne2.symm)
          have hReq4 : R = {r₁, r₂, r₃, r₄} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl | rfl | rfl; exact hr1R; exact hr2R; exact hr3R; exact hr4R
            · rw [hR4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hr3_ne4]
              · simp [hr3_ne2.symm, hr2_ne4]
              · simp [hr12_ne, hr3_ne1.symm, hr1_ne4]
          -- r₃ has ≥ 2 neighbors inside {r₁, r₂, r₄}
          have hr3_sub : H.neighborFinset r₃ \ {u} ⊆ {r₁, r₂, r₄} := by
            intro r hr
            rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
            have hm := hR_nbr_sub r₃ hr3R hr.1
            rw [← hset, hReq4] at hm
            have hadj : H.Adj r₃ r := (mem_neighborFinset H r₃ r).mp hr.1
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with (h1 | h2 | h3) | (h4 | h5 | h6 | h7)
            · exact absurd h1 hr.2
            · exact absurd (h2 ▸ hadj).symm hr3_not_v
            · exact absurd (h3 ▸ hadj).symm hr3_not_w
            · exact Or.inl h4
            · exact Or.inr (Or.inl h5)
            · exact absurd (h6 ▸ hadj) (H.loopless.irrefl r₃)
            · exact Or.inr (Or.inr h7)
          have hr3_card2 : 2 ≤ (H.neighborFinset r₃ ∩ {r₁, r₂, r₄}).card := by
            have hsub2 : H.neighborFinset r₃ \ {u} ⊆ H.neighborFinset r₃ ∩ {r₁, r₂, r₄} :=
              fun r hr => Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hr3_sub hr⟩
            have hu_in : u ∈ H.neighborFinset r₃ := (mem_neighborFinset H r₃ u).mpr hur3.symm
            have hc : (H.neighborFinset r₃ \ {u}).card = H.degree r₃ - 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hu_in),
                card_neighborFinset_eq_degree, Finset.card_singleton]
            have hle := Finset.card_le_card hsub2
            have := hdeg r₃; omega
          -- Any 2 of {r₁, r₂, r₄} adjacent to r₃ create a C_4!
          have hu_ne_r3 : u ≠ r₃ := hur3.ne
          have hv_ne_r3 : v ≠ r₃ := by
            intro hvr
            have hv_in : v ∈ ({a, b, c} : Finset V) := hset ▸ by simp
            have hr3_i := (hmemR r₃).mp hr3R
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
            rcases hv_in with h | h | h
            · exact hr3_i.2.2.2.1 (hvr ▸ h ▸ haA)
            · exact hr3_i.2.2.2.2.1 (hvr.symm.trans h)
            · exact hr3_i.2.2.2.2.2 (hvr.symm.trans h)
          have hw_ne_r3 : w ≠ r₃ := by
            intro hwr
            have hw_in : w ∈ ({a, b, c} : Finset V) := hset ▸ by simp
            have hr3_i := (hmemR r₃).mp hr3R
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
            rcases hw_in with h | h | h
            · exact hr3_i.2.2.2.1 (hwr ▸ h ▸ haA)
            · exact hr3_i.2.2.2.2.1 (hwr.symm.trans h)
            · exact hr3_i.2.2.2.2.2 (hwr.symm.trans h)
          by_cases h31 : H.Adj r₃ r₁
          · by_cases h32 : H.Adj r₃ r₂
            · exact hc4 (hasCycleOfLength_four_of_vertices hur1 h31.symm h32 hur2.symm hu_ne_r3 hr12_ne)
            · by_cases h34 : H.Adj r₃ r₄
              · exact hc4 (hasCycleOfLength_four_of_vertices hvr1 h31.symm h34 hvr4.symm hv_ne_r3 hr1_ne4)
              · have hsub1 : H.neighborFinset r₃ ∩ {r₁, r₂, r₄} ⊆ {r₁} := by
                  intro r hr; rw [Finset.mem_inter] at hr
                  have ha := (mem_neighborFinset H r₃ r).mp hr.1
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
                  rcases hr.2 with h1 | h2 | h3
                  · exact h1
                  · exact absurd (h2 ▸ ha) h32
                  · exact absurd (h3 ▸ ha) h34
                have := Finset.card_le_card hsub1; simp at this; omega
          · by_cases h32 : H.Adj r₃ r₂
            · by_cases h34 : H.Adj r₃ r₄
              · exact hc4 (hasCycleOfLength_four_of_vertices hwr2 h32.symm h34 hwr4.symm hw_ne_r3 hr2_ne4)
              · have hsub1 : H.neighborFinset r₃ ∩ {r₁, r₂, r₄} ⊆ {r₂} := by
                  intro r hr; rw [Finset.mem_inter] at hr
                  have ha := (mem_neighborFinset H r₃ r).mp hr.1
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
                  rcases hr.2 with h1 | h2 | h3
                  · exact absurd (h1 ▸ ha) h31
                  · exact h2
                  · exact absurd (h3 ▸ ha) h34
                have := Finset.card_le_card hsub1; simp at this; omega
            · have hsub1 : H.neighborFinset r₃ ∩ {r₁, r₂, r₄} ⊆ {r₄} := by
                intro r hr; rw [Finset.mem_inter] at hr
                have ha := (mem_neighborFinset H r₃ r).mp hr.1
                simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
                rcases hr.2 with h1 | h2 | h3
                · exact absurd (h1 ▸ ha) h31
                · exact absurd (h2 ▸ ha) h32
                · exact h3
              have := Finset.card_le_card hsub1; simp at this; omega
        omega
      have hna_R2 : (H.neighborFinset a ∩ R).card = 2 :=
        hdeg_R_eq2 a b c rfl hab_ne hbc_ne hac_ne hna_R_ge2 hnb_R_ge2 hnc_R_ge2
      have hnb_R2 : (H.neighborFinset b ∩ R).card = 2 :=
        hdeg_R_eq2 b a c (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hab_ne.symm hac_ne hbc_ne hnb_R_ge2 hna_R_ge2 hnc_R_ge2
      have hnc_R2 : (H.neighborFinset c ∩ R).card = 2 :=
        hdeg_R_eq2 c a b (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hac_ne.symm hab_ne hbc_ne.symm hnc_R_ge2 hna_R_ge2 hnb_R_ge2
      -- Every r ∈ R has ≥ 1 neighbor in {a, b, c} (else r hits all 3 of R\{r}, forming C_4 with a!)
      have hR_cover : R = (H.neighborFinset a ∩ R) ∪ (H.neighborFinset b ∩ R) ∪ (H.neighborFinset c ∩ R) := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
            Finset.inter_subset_right
        · by_contra hlt
          have hne : (R \ ((H.neighborFinset a ∩ R) ∪ (H.neighborFinset b ∩ R) ∪ (H.neighborFinset c ∩ R))).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.union_subset
              (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) Finset.inter_subset_right)]
            omega
          rcases hne with ⟨r₀, hr0_in⟩
          have hr0R : r₀ ∈ R := (Finset.mem_sdiff.mp hr0_in).1
          have hr0_not : r₀ ∉ (H.neighborFinset a ∩ R) ∪ (H.neighborFinset b ∩ R) ∪ (H.neighborFinset c ∩ R) :=
            (Finset.mem_sdiff.mp hr0_in).2
          have hr0_na : ¬ H.Adj a r₀ := fun h => hr0_not (by simp [mem_neighborFinset, h, hr0R])
          have hr0_nb : ¬ H.Adj b r₀ := fun h => hr0_not (by simp [mem_neighborFinset, h, hr0R])
          have hr0_nc : ¬ H.Adj c r₀ := fun h => hr0_not (by simp [mem_neighborFinset, h, hr0R])
          have hr0_sub : H.neighborFinset r₀ ⊆ R.erase r₀ := by
            intro w hw
            have hm := hR_nbr_sub r₀ hr0R hw
            rw [mem_neighborFinset] at hw
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with (rfl | rfl | rfl) | hwR
            · exact absurd hw.symm hr0_na
            · exact absurd hw.symm hr0_nb
            · exact absurd hw.symm hr0_nc
            · exact Finset.mem_erase.mpr ⟨hw.ne.symm, hwR⟩
          have hr0_eq : H.neighborFinset r₀ = R.erase r₀ := by
            apply Finset.eq_of_subset_of_card_le hr0_sub
            rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hr0R, hR4]
            exact hdeg r₀
          -- Since N_R(a) ⊆ R.erase r₀ = H.neighborFinset r₀, a and r₀ share 2 common neighbors → C_4!
          have hsub_ar0 : H.neighborFinset a ∩ R ⊆ H.neighborFinset a ∩ H.neighborFinset r₀ := by
            intro w hw
            rw [Finset.mem_inter] at hw ⊢
            refine ⟨hw.1, ?_⟩
            rw [hr0_eq]
            refine Finset.mem_erase.mpr ⟨?_, hw.2⟩
            intro hr0; exact hr0_na ((mem_neighborFinset H a r₀).mp (hr0 ▸ hw.1))
          have ha_ne_r0 : a ≠ r₀ := fun h => ((hmemR r₀).mp hr0R).2.2.2.1 (h ▸ haA)
          have hle1 := c4_free_common_neighbors_le_one H hc4 ha_ne_r0
          have h2 := Finset.card_le_card hsub_ar0
          omega
      -- Helper: given a symmetric labeling (t₀, u₀), (t₁, u₁), (t₂, u₂) where
      -- N_R(u₀) ∩ N_R(u₁) = {r₁} and N_R(u₀) ∩ N_R(u₂) = {r₂} with r₁ ≠ r₂, build C_8!
      have hbuild_c8 : ∀ (t₀ t₁ t₂ u₀ u₁ u₂ : V),
          H.Adj t₀ t₁ → H.Adj t₀ u₀ → H.Adj t₁ u₁ → H.Adj t₂ u₂ →
          ({t₀, t₁, t₂} : Finset V) = T →
          ({u₀, u₁, u₂} : Finset V) = {a, b, c} →
          t₀ ≠ t₁ → u₀ ≠ u₁ → u₀ ≠ u₂ → u₁ ≠ u₂ →
          (H.neighborFinset u₀ ∩ R).card = 2 →
          (H.neighborFinset u₁ ∩ R).card = 2 →
          (H.neighborFinset u₂ ∩ R).card = 2 →
          ((H.neighborFinset u₀ ∩ R) ∩ (H.neighborFinset u₁ ∩ R)).Nonempty →
          ((H.neighborFinset u₀ ∩ R) ∩ (H.neighborFinset u₂ ∩ R)).Nonempty →
          HasCycleOfLength H 8 := by
        intro t₀ t₁ t₂ u₀ u₁ u₂ ht01 ht0u0 ht1u1 ht2u2 hTset hUset ht01_ne hu01 hu02 hu12 hu0_c hu1_c hu2_c h01ne h02ne
        rcases h01ne with ⟨r₁, hr1_in⟩
        rcases h02ne with ⟨r₂, hr2_in⟩
        have hr1R : r₁ ∈ R := (Finset.mem_inter.mp (Finset.mem_inter.mp hr1_in).1).2
        have hr2R : r₂ ∈ R := (Finset.mem_inter.mp (Finset.mem_inter.mp hr2_in).1).2
        have hu0r1 : H.Adj u₀ r₁ := (mem_neighborFinset H u₀ r₁).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hr1_in).1).1
        have hu1r1 : H.Adj u₁ r₁ := (mem_neighborFinset H u₁ r₁).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hr1_in).2).1
        have hu0r2 : H.Adj u₀ r₂ := (mem_neighborFinset H u₀ r₂).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hr2_in).1).1
        have hu2r2 : H.Adj u₂ r₂ := (mem_neighborFinset H u₂ r₂).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hr2_in).2).1
        have hr12_ne : r₁ ≠ r₂ := by
          rintro rfl
          have : H.Adj a r₁ ∧ H.Adj b r₁ ∧ H.Adj c r₁ := by
            have hm : ∀ v ∈ ({a, b, c} : Finset V), H.Adj v r₁ := by
              intro v hv; rw [← hUset] at hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl; exact hu0r1; exact hu1r1; exact hu2r2
            exact ⟨hm a (by simp), hm b (by simp), hm c (by simp)⟩
          exact htriple r₁ hr1R this.1 this.2.1 this.2.2
        have hu1_other : ((H.neighborFinset u₁ ∩ R).erase r₁).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hr1_in).2, hu1_c]; omega
        have hu2_other : ((H.neighborFinset u₂ ∩ R).erase r₂).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hr2_in).2, hu2_c]; omega
        rcases hu1_other with ⟨r₃, hr3_in⟩
        rcases hu2_other with ⟨r₄, hr4_in⟩
        have hr3_ne1 : r₃ ≠ r₁ := (Finset.mem_erase.mp hr3_in).1
        have hr4_ne2 : r₄ ≠ r₂ := (Finset.mem_erase.mp hr4_in).1
        have hr3R : r₃ ∈ R := (Finset.mem_inter.mp (Finset.mem_erase.mp hr3_in).2).2
        have hr4R : r₄ ∈ R := (Finset.mem_inter.mp (Finset.mem_erase.mp hr4_in).2).2
        have hu1r3 : H.Adj u₁ r₃ := (mem_neighborFinset H u₁ r₃).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hr3_in).2).1
        have hu2r4 : H.Adj u₂ r₄ := (mem_neighborFinset H u₂ r₄).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hr4_in).2).1
        have hr3_ne2 : r₃ ≠ r₂ := by
          rintro rfl
          exact hc4 (hasCycleOfLength_four_of_vertices hu0r1 hu1r1.symm hu1r3 hu0r2.symm hu01 hr12_ne)
        have hr4_ne1 : r₄ ≠ r₁ := by
          rintro rfl
          exact hc4 (hasCycleOfLength_four_of_vertices hu0r2 hu2r2.symm hu2r4 hu0r1.symm hu02 hr12_ne.symm)
        have hu0_eq : H.neighborFinset u₀ ∩ R = {r₁, r₂} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl; exact (Finset.mem_inter.mp hr1_in).1; exact (Finset.mem_inter.mp hr2_in).1
          · rw [hu0_c, Finset.card_pair hr12_ne]
        have hr3_not_u0 : ¬ H.Adj u₀ r₃ := by
          intro h
          have hin : r₃ ∈ H.neighborFinset u₀ ∩ R := Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₀ r₃).mpr h, hr3R⟩
          rw [hu0_eq] at hin; simp [hr3_ne1, hr3_ne2] at hin
        -- r₃ ≠ r₄ (since R = N_R(u₀) ∪ N_R(u₁) ∪ N_R(u₂) has card 4!)
        have hr34_ne : r₃ ≠ r₄ := by
          rintro rfl
          have hsub : R ⊆ {r₁, r₂, r₃} := by
            intro r hr
            have hcov := hR_cover ▸ hr
            have hU_cov : (H.neighborFinset a ∩ R) ∪ (H.neighborFinset b ∩ R) ∪ (H.neighborFinset c ∩ R) =
                (H.neighborFinset u₀ ∩ R) ∪ (H.neighborFinset u₁ ∩ R) ∪ (H.neighborFinset u₂ ∩ R) := by
              ext w
              simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
              constructor
              · rintro ((⟨hw, hR⟩ | ⟨hw, hR⟩) | ⟨hw, hR⟩)
                · have ha_u : a ∈ ({u₀, u₁, u₂} : Finset V) := hUset ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_u
                  rcases ha_u with h | h | h <;> simp [← h, hw, hR]
                · have hb_u : b ∈ ({u₀, u₁, u₂} : Finset V) := hUset ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hb_u
                  rcases hb_u with h | h | h <;> simp [← h, hw, hR]
                · have hc_u : c ∈ ({u₀, u₁, u₂} : Finset V) := hUset ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hc_u
                  rcases hc_u with h | h | h <;> simp [← h, hw, hR]
              · rintro ((⟨hw, hR⟩ | ⟨hw, hR⟩) | ⟨hw, hR⟩)
                · have hu_a : u₀ ∈ ({a, b, c} : Finset V) := hUset ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_a
                  rcases hu_a with h | h | h <;> simp [← h, hw, hR]
                · have hu_a : u₁ ∈ ({a, b, c} : Finset V) := hUset ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_a
                  rcases hu_a with h | h | h <;> simp [← h, hw, hR]
                · have hu_a : u₂ ∈ ({a, b, c} : Finset V) := hUset ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_a
                  rcases hu_a with h | h | h <;> simp [← h, hw, hR]
            rw [hU_cov] at hcov
            have hu1_eq : H.neighborFinset u₁ ∩ R = {r₁, r₃} := by
              symm; apply Finset.eq_of_subset_of_card_le
              · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl; exact (Finset.mem_inter.mp hr1_in).2; exact (Finset.mem_erase.mp hr3_in).2
              · rw [hu1_c, Finset.card_pair hr3_ne1.symm]
            have hu2_eq : H.neighborFinset u₂ ∩ R = {r₂, r₃} := by
              symm; apply Finset.eq_of_subset_of_card_le
              · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl; exact (Finset.mem_inter.mp hr2_in).2; exact (Finset.mem_erase.mp hr4_in).2
              · rw [hu2_c, Finset.card_pair hr3_ne2.symm]
            rw [hu0_eq, hu1_eq, hu2_eq] at hcov
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hcov ⊢
            tauto
          have hle := Finset.card_le_card hsub
          have h3 : ({r₁, r₂, r₃} : Finset V).card ≤ 3 := by
            calc ({r₁, r₂, r₃} : Finset V).card ≤ ({r₂, r₃} : Finset V).card + 1 := Finset.card_insert_le _ _
              _ ≤ 3 := by rw [Finset.card_pair hr3_ne2.symm]
          omega
        have hu2_eq : H.neighborFinset u₂ ∩ R = {r₂, r₄} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exact (Finset.mem_inter.mp hr2_in).2; exact (Finset.mem_erase.mp hr4_in).2
          · rw [hu2_c, Finset.card_pair hr4_ne2.symm]
        have hr3_not_u2 : ¬ H.Adj u₂ r₃ := by
          intro h
          have hin : r₃ ∈ H.neighborFinset u₂ ∩ R := Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₂ r₃).mpr h, hr3R⟩
          rw [hu2_eq] at hin; simp [hr3_ne2, hr34_ne] at hin
        have hReq4 : R = {r₁, r₂, r₃, r₄} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl | rfl; exact hr1R; exact hr2R; exact hr3R; exact hr4R
          · rw [hR4, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hr34_ne]
            · simp [hr3_ne2.symm, hr4_ne2.symm]
            · simp [hr12_ne, hr3_ne1.symm, hr4_ne1.symm]
        -- 2-line proof of H.Adj r₃ r₄!
        have hr3_r4 : H.Adj r₃ r₄ := by
          by_contra hno34
          have hsub : H.neighborFinset r₃ ⊆ {u₁, r₁, r₂} := by
            intro w hw
            have hm := hR_nbr_sub r₃ hr3R hw
            rw [← hUset, hReq4] at hm
            rw [mem_neighborFinset] at hw
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with (h1 | h2 | h3) | (h4 | h5 | h6 | h7)
            · exact absurd (h1 ▸ hw).symm hr3_not_u0
            · exact Or.inl h2
            · exact absurd (h3 ▸ hw).symm hr3_not_u2
            · exact Or.inr (Or.inl h4)
            · exact Or.inr (Or.inr h5)
            · exact absurd (h6 ▸ hw) (H.loopless.irrefl r₃)
            · exact absurd (h7 ▸ hw) hno34
          have heq : H.neighborFinset r₃ = {u₁, r₁, r₂} := by
            apply Finset.eq_of_subset_of_card_le hsub
            rw [card_neighborFinset_eq_degree]
            have h3 : ({u₁, r₁, r₂} : Finset V).card ≤ 3 := by
              calc ({u₁, r₁, r₂} : Finset V).card ≤ ({r₁, r₂} : Finset V).card + 1 := Finset.card_insert_le _ _
                _ ≤ 3 := by rw [Finset.card_pair hr12_ne]
            have := hdeg r₃; omega
          have hr31 : H.Adj r₃ r₁ := (mem_neighborFinset H r₃ r₁).mp (heq ▸ by simp)
          have hr32 : H.Adj r₃ r₂ := (mem_neighborFinset H r₃ r₂).mp (heq ▸ by simp)
          have hu0_ne_r3 : u₀ ≠ r₃ := fun h => hr3_not_u0 (by
            exfalso; have hu_in : u₀ ∈ ({a, b, c} : Finset V) := hUset ▸ by simp
            have hr3_i := (hmemR r₃).mp hr3R
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
            rcases hu_in with h' | h' | h'
            · exact hr3_i.2.2.2.1 ((h.symm.trans h').symm ▸ haA)
            · exact hr3_i.2.2.2.2.1 (h.symm.trans h')
            · exact hr3_i.2.2.2.2.2 (h.symm.trans h'))
          exact hc4 (hasCycleOfLength_four_of_vertices hu0r1 hr31.symm hr32 hu0r2.symm hu0_ne_r3 hr12_ne)
        -- Explicit 8-cycle: t₀ - t₁ - u₁ - r₃ - r₄ - u₂ - r₂ - u₀ - t₀!
        have hT_disj_U : ∀ t ∈ T, ∀ u ∈ ({a, b, c} : Finset V), t ≠ u := by
          intro t ht u hu
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht hu
          rcases hu with rfl | rfl | rfl
          · rcases ht with rfl | rfl | rfl; exact hax.symm; exact hay.symm; exact haz.symm
          · rcases ht with rfl | rfl | rfl; exact hbx.symm; exact hby.symm; exact hbz.symm
          · rcases ht with rfl | rfl | rfl; exact hcx.symm; exact hcy.symm; exact hcz.symm
        have hT_disj_R : ∀ t ∈ T, ∀ r ∈ R, t ≠ r := by
          intro t ht r hr
          have hi := (hmemR r).mp hr
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl; exact hi.1.symm; exact hi.2.1.symm; exact hi.2.2.1.symm
        have hU_disj_R : ∀ u ∈ ({a, b, c} : Finset V), ∀ r ∈ R, u ≠ r := by
          intro u hu r hr
          have hi := (hmemR r).mp hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact fun h => hi.2.2.2.1 (h ▸ haA)
          · exact hi.2.2.2.2.1.symm
          · exact hi.2.2.2.2.2.symm
        have ht0T : t₀ ∈ T := hTset ▸ by simp
        have ht1T : t₁ ∈ T := hTset ▸ by simp
        have hu0U : u₀ ∈ ({a, b, c} : Finset V) := hUset ▸ by simp
        have hu1U : u₁ ∈ ({a, b, c} : Finset V) := hUset ▸ by simp
        have hu2U : u₂ ∈ ({a, b, c} : Finset V) := hUset ▸ by simp
        have hnd8 : ([t₀, t₁, u₁, r₃, r₄, u₂, r₂, u₀] : List V).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨ht01_ne, hT_disj_U t₀ ht0T u₁ hu1U, hT_disj_R t₀ ht0T r₃ hr3R,
              hT_disj_R t₀ ht0T r₄ hr4R, hT_disj_U t₀ ht0T u₂ hu2U,
              hT_disj_R t₀ ht0T r₂ hr2R, hT_disj_U t₀ ht0T u₀ hu0U⟩,
            ⟨hT_disj_U t₁ ht1T u₁ hu1U, hT_disj_R t₁ ht1T r₃ hr3R,
              hT_disj_R t₁ ht1T r₄ hr4R, hT_disj_U t₁ ht1T u₂ hu2U,
              hT_disj_R t₁ ht1T r₂ hr2R, hT_disj_U t₁ ht1T u₀ hu0U⟩,
            ⟨hU_disj_R u₁ hu1U r₃ hr3R, hU_disj_R u₁ hu1U r₄ hr4R, hu12,
              hU_disj_R u₁ hu1U r₂ hr2R, hu01.symm⟩,
            ⟨hr34_ne, (hU_disj_R u₂ hu2U r₃ hr3R).symm, hr3_ne2, (hU_disj_R u₀ hu0U r₃ hr3R).symm⟩,
            ⟨(hU_disj_R u₂ hu2U r₄ hr4R).symm, hr4_ne2, (hU_disj_R u₀ hu0U r₄ hr4R).symm⟩,
            ⟨hU_disj_R u₂ hu2U r₂ hr2R, hu02.symm⟩,
            (hU_disj_R u₀ hu0U r₂ hr2R).symm⟩
        exact hasCycleOfLength_eight_of_vertices
          ht01 ht1u1 hu1r3 hr3_r4 hu2r4.symm hu2r2 hu0r2.symm ht0u0.symm hnd8
      -- By inclusion-exclusion on |R| = 4 with triple intersection ∅ and |N_R(a)|=|N_R(b)|=|N_R(c)|=2,
      -- at least TWO of the three pairwise intersections (a,b), (a,c), (b,c) are nonempty!
      have hsum_inter : ((H.neighborFinset a ∩ R) ∩ (H.neighborFinset b ∩ R)).card +
          ((H.neighborFinset a ∩ R) ∩ (H.neighborFinset c ∩ R)).card +
          ((H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R)).card = 2 := by
        have h1 := Finset.card_union_add_card_inter (H.neighborFinset a ∩ R) (H.neighborFinset b ∩ R)
        have h2 := Finset.card_union_add_card_inter ((H.neighborFinset a ∩ R) ∪ (H.neighborFinset b ∩ R))
          (H.neighborFinset c ∩ R)
        have hdist : ((H.neighborFinset a ∩ R) ∪ (H.neighborFinset b ∩ R)) ∩ (H.neighborFinset c ∩ R) =
            ((H.neighborFinset a ∩ R) ∩ (H.neighborFinset c ∩ R)) ∪
            ((H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R)) := by
          ext w; simp only [Finset.mem_inter, Finset.mem_union]; tauto
        have hdisj_ac_bc : Disjoint ((H.neighborFinset a ∩ R) ∩ (H.neighborFinset c ∩ R))
            ((H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R)) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          simp only [Finset.mem_inter, mem_neighborFinset] at hr1 hr2
          exact htriple r hr1.1.2 hr1.1.1 hr2.1.1 hr1.2.1
        rw [← hR_cover, hR4, hdist, Finset.card_union_of_disjoint hdisj_ac_bc] at h2
        omega
      have hab_le1 : ((H.neighborFinset a ∩ R) ∩ (H.neighborFinset b ∩ R)).card ≤ 1 :=
        le_trans (Finset.card_le_card (fun w hw => by simp only [Finset.mem_inter] at hw ⊢; exact ⟨hw.1.1, hw.2.1⟩))
          (c4_free_common_neighbors_le_one H hc4 hab_ne)
      have hac_le1 : ((H.neighborFinset a ∩ R) ∩ (H.neighborFinset c ∩ R)).card ≤ 1 :=
        le_trans (Finset.card_le_card (fun w hw => by simp only [Finset.mem_inter] at hw ⊢; exact ⟨hw.1.1, hw.2.1⟩))
          (c4_free_common_neighbors_le_one H hc4 hac_ne)
      have hbc_le1 : ((H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R)).card ≤ 1 := hbc_inter_le1
      -- Exactly two of the three intersections have card 1 → apply hbuild_c8!
      by_cases hab1 : 0 < ((H.neighborFinset a ∩ R) ∩ (H.neighborFinset b ∩ R)).card
      · by_cases hac1 : 0 < ((H.neighborFinset a ∩ R) ∩ (H.neighborFinset c ∩ R)).card
        · exact hbuild_c8 x y z a b c hxy hxa hyb hzc rfl rfl hxy_ne hab_ne hac_ne hbc_ne
            hna_R2 hnb_R2 hnc_R2 (Finset.card_pos.mp hab1) (Finset.card_pos.mp hac1)
        · have hbc1 : 0 < ((H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R)).card := by omega
          have hba1 : ((H.neighborFinset b ∩ R) ∩ (H.neighborFinset a ∩ R)).Nonempty := by
            rw [Finset.inter_comm]; exact Finset.card_pos.mp hab1
          exact hbuild_c8 y x z b a c hxy.symm hyb hxa hzc
            (by ext w; simp only [T, Finset.mem_insert, Finset.mem_singleton]; exact or_left_comm)
            (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_left_comm)
            hxy_ne.symm hab_ne.symm hbc_ne hac_ne
            hnb_R2 hna_R2 hnc_R2 hba1 (Finset.card_pos.mp hbc1)
      · have hac1 : 0 < ((H.neighborFinset a ∩ R) ∩ (H.neighborFinset c ∩ R)).card := by omega
        have hbc1 : 0 < ((H.neighborFinset b ∩ R) ∩ (H.neighborFinset c ∩ R)).card := by omega
        have hca1 : ((H.neighborFinset c ∩ R) ∩ (H.neighborFinset a ∩ R)).Nonempty := by
          rw [Finset.inter_comm]; exact Finset.card_pos.mp hac1
        have hcb1 : ((H.neighborFinset c ∩ R) ∩ (H.neighborFinset b ∩ R)).Nonempty := by
          rw [Finset.inter_comm]; exact Finset.card_pos.mp hbc1
        exact hbuild_c8 z x y c a b hzx hzc hxa hyb
          (by ext w; simp only [T, Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩)
          (by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩)
          hxz_ne.symm hac_ne.symm hbc_ne.symm hab_ne
          hnc_R2 hna_R2 hnb_R2 hca1 hcb1

/-- **Unconditional `|V| ≤ 10` Erdős #64 Theorem (Zero `sorry`s):**
Every finite nonempty graph `G` on at most `10` vertices with `δ(G) ≥ 3` contains a cycle of
length `4` or `8` (hence satisfies Erdős #64)!
Combines `erdos64_of_card_le_nine` (`|V| ≤ 9`), `erdos64_triangleFree_of_card_le_ten`
(Petersen / triangle-free `|V| = 10`), and our edge-minimal triangle decomposition
`has_c8_of_triangle_deg3_yz` (triangle-containing `|V| = 10`). -/
theorem erdos64_of_card_le_ten (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V ≤ 10) :
    HasPowerOfTwoCycle G := by
  by_cases hle9 : Fintype.card V ≤ 9
  · exact erdos64_of_card_le_nine G hne hdeg hle9
  · have h10 : Fintype.card V = 10 := by omega
    by_contra hno
    -- Pass to an edge-minimal spanning counterexample H ≤ G on the same 10 vertices
    obtain ⟨H, _, _, hHdeg, hHno, hHcrit⟩ := exists_edge_minimal_counterexample G hdeg hno
    have hHc4 : ¬ HasCycleOfLength H 4 := fun hc4 => hHno (hasPowerOfTwoCycle_of_c4 hc4)
    by_cases htf : ∀ a b c : V, H.Adj a b → H.Adj b c → ¬ H.Adj a c
    · exact hHno (erdos64_triangleFree_of_card_le_ten H hne hHdeg hcard htf)
    · push Not at htf
      rcases htf with ⟨x, y, z, hxy, hyz, hxz⟩
      have hzx : H.Adj z x := hxz.symm
      -- By edge-minimality on the triangle x - y - z - x, at least two vertices have degree 3
      rcases hHcrit x y hxy with hdx | hdy
      · rcases hHcrit y z hyz with hdy | hdz
        · exact hHno (hasPowerOfTwoCycle_of_c8
            (has_c8_of_triangle_deg3_yz H h10 hHdeg hHcrit hHc4 hzx hxy hyz hdx hdy))
        · exact hHno (hasPowerOfTwoCycle_of_c8
            (has_c8_of_triangle_deg3_yz H h10 hHdeg hHcrit hHc4 hxy.symm hzx.symm hyz.symm hdx hdz))
      · rcases hHcrit z x hzx with hdz | hdx
        · exact hHno (hasPowerOfTwoCycle_of_c8
            (has_c8_of_triangle_deg3_yz H h10 hHdeg hHcrit hHc4 hxy hyz hzx hdy hdz))
        · exact hHno (hasPowerOfTwoCycle_of_c8
            (has_c8_of_triangle_deg3_yz H h10 hHdeg hHcrit hHc4 hzx hxy hyz hdx hdy))

end CardEqTen

section CardEqEleven

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Triangle-Free + `C_4`-Free Degree Bound (Zero `sorry`s):**
In any triangle-free, `C_4`-free finite graph `H` with `MinDegreeAtLeast H 3`, every vertex
`v₀` satisfies `1 + 3 * H.degree v₀ ≤ Fintype.card V`. In particular, no triangle-free,
`C_4`-free graph on `|V| = 11` with `δ(H) ≥ 3` can exist (since Handshaking forces a vertex
of degree `≥ 4`, requiring `≥ 13` vertices)! -/
theorem not_triangleFree_c4Free_card_eq_eleven (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard : Fintype.card V = 11) (hdeg : MinDegreeAtLeast H 3)
    (htf : ∀ a b c : V, H.Adj a b → H.Adj b c → ¬ H.Adj a c)
    (hc4 : ¬ HasCycleOfLength H 4) : False := by
  -- Handshaking parity: 11 * 3 = 33 is odd, so some v₀ has degree ≥ 4
  have hex4 : ∃ v₀ : V, 4 ≤ H.degree v₀ := by
    by_contra hall
    push Not at hall
    have hreg : ∀ v : V, H.degree v = 3 := fun v => by have := hdeg v; have := hall v; omega
    have hshake := H.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, H.degree v = 33 := by
      calc ∑ v : V, H.degree v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hreg v
        _ = 3 * Fintype.card V := by simp [mul_comm]
        _ = 33 := by rw [hcard]
    omega
  rcases hex4 with ⟨v₀, hv₀4⟩
  let N : Finset V := H.neighborFinset v₀
  let R : Finset V := Finset.univ \ insert v₀ N
  have hv₀_notN : v₀ ∉ N := fun h => H.loopless.irrefl v₀ ((mem_neighborFinset H v₀ v₀).mp h)
  have hN_card : N.card = H.degree v₀ := card_neighborFinset_eq_degree H v₀
  have hR_card : R.card = 10 - H.degree v₀ := by
    have h1 : (insert v₀ N).card = H.degree v₀ + 1 := by
      rw [Finset.card_insert_of_notMem hv₀_notN, hN_card]
    have h2 : R.card = Fintype.card V - (insert v₀ N).card := by
      simp only [R]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  -- External neighborhoods ext(u) = N(u) ∩ R for u ∈ N are pairwise disjoint of size ≥ 2
  have hdisj : Set.PairwiseDisjoint (N : Set V) (fun u => H.neighborFinset u ∩ R) := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have h1 : H.Adj u₁ r := (mem_neighborFinset H u₁ r).mp (Finset.mem_inter.mp hr1).1
    have h2 : H.Adj u₂ r := (mem_neighborFinset H u₂ r).mp (Finset.mem_inter.mp hr2).1
    have hv1 : H.Adj v₀ u₁ := (mem_neighborFinset H v₀ u₁).mp hu₁
    have hv2 : H.Adj v₀ u₂ := (mem_neighborFinset H v₀ u₂).mp hu₂
    have hvr : v₀ ≠ r := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr1).2).2 (h ▸ Finset.mem_insert_self v₀ N)
    exact hc4 (hasCycleOfLength_four_of_vertices hv1 h1 h2.symm hv2.symm hvr hne)
  have hext_ge2 : ∀ u ∈ N, 2 ≤ (H.neighborFinset u ∩ R).card := by
    intro u hu
    have hvu : H.Adj v₀ u := (mem_neighborFinset H v₀ u).mp hu
    have hsub : H.neighborFinset u \ {v₀} ⊆ H.neighborFinset u ∩ R := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
      have huw : H.Adj u w := (mem_neighborFinset H u w).mp hw.1
      refine Finset.mem_inter.mpr ⟨hw.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩⟩
      rw [Finset.mem_insert]
      rintro (rfl | hwN)
      · exact hw.2 rfl
      · exact htf v₀ u w hvu huw ((mem_neighborFinset H v₀ w).mp hwN)
    have hv_in : v₀ ∈ H.neighborFinset u := (mem_neighborFinset H u v₀).mpr hvu.symm
    have hc : (H.neighborFinset u \ {v₀}).card = H.degree u - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv_in),
        card_neighborFinset_eq_degree, Finset.card_singleton]
    have := Finset.card_le_card hsub
    have := hdeg u
    omega
  have hbi : (N.biUnion fun u => H.neighborFinset u ∩ R).card ≤ R.card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  rw [Finset.card_biUnion hdisj] at hbi
  have hsum : 2 * N.card ≤ ∑ u ∈ N, (H.neighborFinset u ∩ R).card := by
    calc 2 * N.card = ∑ _u ∈ N, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ N, (H.neighborFinset u ∩ R).card := Finset.sum_le_sum hext_ge2
  omega

/-- Extract `Nodup` of any list of elements indexed by distinct `Fin 11` indices from `L.Nodup`. -/
private theorem nodup_map11 {α : Type*} {L : List α} (hnd : L.Nodup) (hL : L.length = 11)
    (idxs : List (Fin 11)) (hidx : idxs.Nodup) :
    (idxs.map fun i => L[i.1]'(by rw [hL]; exact i.2)).Nodup :=
  hidx.map fun i j h => Fin.ext (by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨i.1, by rw [hL]; exact i.2⟩ : Fin L.length) = ⟨j.1, by rw [hL]; exact j.2⟩ := hinj h
    exact Fin.mk.inj hfin)

/-- Extract `L[i] ≠ L[j]` for distinct `Fin 11` indices `i ≠ j` from `L.Nodup`. -/
private theorem ne11 {α : Type*} {L : List α} (hnd : L.Nodup) (hL : L.length = 11)
    (i j : Fin 11) (hij : i ≠ j) :
    L[i.1]'(by rw [hL]; exact i.2) ≠ L[j.1]'(by rw [hL]; exact j.2) := fun h => by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hfin : (⟨i.1, by rw [hL]; exact i.2⟩ : Fin L.length) = ⟨j.1, by rw [hL]; exact j.2⟩ := hinj h
  exact hij (Fin.ext (Fin.mk.inj hfin))

/-- Helper for `|V| = 11` Case `(m = 1, s = 2)`:
`v₀` has 4 neighbors `u₁ ~ u₂` (matched) and `u₃, u₄` (isolated), all of degree 3, with
`R = {r₁, r₂, p₁, p₂, q₁, q₂}` where `u₁ ~ r₁`, `u₂ ~ r₂`, `u₃ ~ {p₁, p₂}`, `u₄ ~ {q₁, q₂}`.
Forces an explicit 8-cycle! -/
private theorem has_c8_card11_m1s2 (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3) (hc4 : ¬ HasCycleOfLength H 4)
    {v₀ u₁ u₂ u₃ u₄ r₁ r₂ p₁ p₂ q₁ q₂ : V}
    (hnd11 : ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, p₁, p₂, q₁, q₂] : List V).Nodup)
    (huniv : ∀ w : V, w = v₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ ∨ w = u₄ ∨
      w = r₁ ∨ w = r₂ ∨ w = p₁ ∨ w = p₂ ∨ w = q₁ ∨ w = q₂)
    (hv1 : H.Adj v₀ u₁) (hv2 : H.Adj v₀ u₂)
    (h12 : H.Adj u₁ u₂)
    (hu1r1 : H.Adj u₁ r₁) (hu2r2 : H.Adj u₂ r₂)
    (hu3p1 : H.Adj u₃ p₁) (hu3p2 : H.Adj u₃ p₂)
    (hu4q1 : H.Adj u₄ q₁) (hu4q2 : H.Adj u₄ q₂)
    (hr1_sub : H.neighborFinset r₁ ⊆ {u₁, r₂, p₁, p₂, q₁, q₂})
    (hr2_sub : H.neighborFinset r₂ ⊆ {u₂, r₁, p₁, p₂, q₁, q₂}) :
    HasCycleOfLength H 8 := by
  have _ := huniv
  -- Indices in L11 = [0:v₀, 1:u₁, 2:u₂, 3:u₃, 4:u₄, 5:r₁, 6:r₂, 7:p₁, 8:p₂, 9:q₁, 10:q₂]
  have hu1_r2 : u₁ ≠ r₂ := ne11 hnd11 rfl 1 6 (by decide)
  have hu2_r1 : u₂ ≠ r₁ := ne11 hnd11 rfl 2 5 (by decide)
  have hp1_p2 : p₁ ≠ p₂ := ne11 hnd11 rfl 7 8 (by decide)
  have hq1_q2 : q₁ ≠ q₂ := ne11 hnd11 rfl 9 10 (by decide)
  have hr1_u3 : r₁ ≠ u₃ := ne11 hnd11 rfl 5 3 (by decide)
  have hr1_u4 : r₁ ≠ u₄ := ne11 hnd11 rfl 5 4 (by decide)
  have hr2_u3 : r₂ ≠ u₃ := ne11 hnd11 rfl 6 3 (by decide)
  have hr2_u4 : r₂ ≠ u₄ := ne11 hnd11 rfl 6 4 (by decide)
  have hr1_r2 : r₁ ≠ r₂ := ne11 hnd11 rfl 5 6 (by decide)
  have hp1_q1 : p₁ ≠ q₁ := ne11 hnd11 rfl 7 9 (by decide)
  have hp1_q2 : p₁ ≠ q₂ := ne11 hnd11 rfl 7 10 (by decide)
  have hp2_q1 : p₂ ≠ q₁ := ne11 hnd11 rfl 8 9 (by decide)
  have hp2_q2 : p₂ ≠ q₂ := ne11 hnd11 rfl 8 10 (by decide)
  have hr12_no : ¬ H.Adj r₁ r₂ := fun h =>
    hc4 (hasCycleOfLength_four_of_vertices h12 hu2r2 h.symm hu1r1.symm hu1_r2 hu2_r1)
  have hr_split : ∀ (r u : V), r ≠ u₃ → r ≠ u₄ →
      H.neighborFinset r ⊆ {u, r₁, r₂, p₁, p₂, q₁, q₂} →
      ¬ H.Adj r r₁ → ¬ H.Adj r r₂ →
      (H.Adj r p₁ ∨ H.Adj r p₂) ∧ (H.Adj r q₁ ∨ H.Adj r q₂) := by
    intro r u hru3 hru4 hsub hnr1 hnr2
    have hnot_both_p : ¬ (H.Adj r p₁ ∧ H.Adj r p₂) := fun ⟨h1, h2⟩ =>
      hc4 (hasCycleOfLength_four_of_vertices h1 hu3p1.symm hu3p2 h2.symm hru3 hp1_p2)
    have hnot_both_q : ¬ (H.Adj r q₁ ∧ H.Adj r q₂) := fun ⟨h1, h2⟩ =>
      hc4 (hasCycleOfLength_four_of_vertices h1 hu4q1.symm hu4q2 h2.symm hru4 hq1_q2)
    have hcard_le : ∀ (S : Finset V), H.neighborFinset r ⊆ S → 3 ≤ S.card := by
      intro S hS; have := Finset.card_le_card hS; rw [card_neighborFinset_eq_degree] at this; have := hdeg r; omega
    constructor
    · by_contra hnp
      push Not at hnp
      have hsub' : H.neighborFinset r ⊆ {u, q₁, q₂} := by
        intro w hw
        have hadj : H.Adj r w := (mem_neighborFinset H r w).mp hw
        have hm := hsub hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h | h | h | h
        · exact Or.inl h
        · exact absurd (h ▸ hadj) hnr1
        · exact absurd (h ▸ hadj) hnr2
        · exact absurd (h ▸ hadj) hnp.1
        · exact absurd (h ▸ hadj) hnp.2
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hsub2 : H.neighborFinset r ⊆ {u, q₁} ∨ H.neighborFinset r ⊆ {u, q₂} := by
        by_cases hq1 : H.Adj r q₁
        · left; intro w hw; have hm := hsub' hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h; exact Or.inl h; exact Or.inr h
          exact absurd ⟨hq1, h ▸ (mem_neighborFinset H r w).mp hw⟩ hnot_both_q
        · right; intro w hw; have hm := hsub' hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h; exact Or.inl h
          exact absurd (h ▸ (mem_neighborFinset H r w).mp hw) hq1; exact Or.inr h
      rcases hsub2 with hs | hs
      · have h3 := hcard_le _ hs; have h2 : ({u, q₁} : Finset V).card ≤ 2 := Finset.card_le_two; omega
      · have h3 := hcard_le _ hs; have h2 : ({u, q₂} : Finset V).card ≤ 2 := Finset.card_le_two; omega
    · by_contra hnq
      push Not at hnq
      have hsub' : H.neighborFinset r ⊆ {u, p₁, p₂} := by
        intro w hw
        have hadj : H.Adj r w := (mem_neighborFinset H r w).mp hw
        have hm := hsub hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h | h | h | h
        · exact Or.inl h
        · exact absurd (h ▸ hadj) hnr1
        · exact absurd (h ▸ hadj) hnr2
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (h ▸ hadj) hnq.1
        · exact absurd (h ▸ hadj) hnq.2
      have hsub2 : H.neighborFinset r ⊆ {u, p₁} ∨ H.neighborFinset r ⊆ {u, p₂} := by
        by_cases hp1 : H.Adj r p₁
        · left; intro w hw; have hm := hsub' hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h; exact Or.inl h; exact Or.inr h
          exact absurd ⟨hp1, h ▸ (mem_neighborFinset H r w).mp hw⟩ hnot_both_p
        · right; intro w hw; have hm := hsub' hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h; exact Or.inl h
          exact absurd (h ▸ (mem_neighborFinset H r w).mp hw) hp1; exact Or.inr h
      rcases hsub2 with hs | hs
      · have h3 := hcard_le _ hs; have h2 : ({u, p₁} : Finset V).card ≤ 2 := Finset.card_le_two; omega
      · have h3 := hcard_le _ hs; have h2 : ({u, p₂} : Finset V).card ≤ 2 := Finset.card_le_two; omega
  have hr1_sub' : H.neighborFinset r₁ ⊆ {u₁, r₁, r₂, p₁, p₂, q₁, q₂} :=
    fun w hw => by have h := hr1_sub hw; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto
  have hr2_sub' : H.neighborFinset r₂ ⊆ {u₂, r₁, r₂, p₁, p₂, q₁, q₂} :=
    fun w hw => by have h := hr2_sub hw; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto
  obtain ⟨hr1p, hr1q⟩ := hr_split r₁ u₁ hr1_u3 hr1_u4 hr1_sub' (H.loopless.irrefl r₁) hr12_no
  obtain ⟨hr2p, hr2q⟩ := hr_split r₂ u₂ hr2_u3 hr2_u4 hr2_sub' (fun h => hr12_no h.symm) (H.loopless.irrefl r₂)
  -- Explicit 8-cycles via nodup_map11!
  rcases hr1p with h1p1 | h1p2
  · rcases hr2p with h2p1 | h2p2
    · rcases hr1q with h1q1 | h1q2
      · rcases hr2q with h2q1 | h2q2
        · exact absurd (hasCycleOfLength_four_of_vertices h1p1 h2p1.symm h2q1 h1q1.symm hr1_r2 hp1_q1) hc4
        · exact hasCycleOfLength_eight_of_vertices hv1 hu1r1 h1q1 hu4q1.symm hu4q2 h2q2.symm hu2r2.symm hv2.symm
            (nodup_map11 hnd11 rfl [0, 1, 5, 9, 4, 10, 6, 2] (by decide))
      · rcases hr2q with h2q1 | h2q2
        · exact hasCycleOfLength_eight_of_vertices hv1 hu1r1 h1q2 hu4q2.symm hu4q1 h2q1.symm hu2r2.symm hv2.symm
            (nodup_map11 hnd11 rfl [0, 1, 5, 10, 4, 9, 6, 2] (by decide))
        · exact absurd (hasCycleOfLength_four_of_vertices h1p1 h2p1.symm h2q2 h1q2.symm hr1_r2 hp1_q2) hc4
    · exact hasCycleOfLength_eight_of_vertices hv1 hu1r1 h1p1 hu3p1.symm hu3p2 h2p2.symm hu2r2.symm hv2.symm
        (nodup_map11 hnd11 rfl [0, 1, 5, 7, 3, 8, 6, 2] (by decide))
  · rcases hr2p with h2p1 | h2p2
    · exact hasCycleOfLength_eight_of_vertices hv1 hu1r1 h1p2 hu3p2.symm hu3p1 h2p1.symm hu2r2.symm hv2.symm
        (nodup_map11 hnd11 rfl [0, 1, 5, 8, 3, 7, 6, 2] (by decide))
    · rcases hr1q with h1q1 | h1q2
      · rcases hr2q with h2q1 | h2q2
        · exact absurd (hasCycleOfLength_four_of_vertices h1p2 h2p2.symm h2q1 h1q1.symm hr1_r2 hp2_q1) hc4
        · exact hasCycleOfLength_eight_of_vertices hv1 hu1r1 h1q1 hu4q1.symm hu4q2 h2q2.symm hu2r2.symm hv2.symm
            (nodup_map11 hnd11 rfl [0, 1, 5, 9, 4, 10, 6, 2] (by decide))
      · rcases hr2q with h2q1 | h2q2
        · exact hasCycleOfLength_eight_of_vertices hv1 hu1r1 h1q2 hu4q2.symm hu4q1 h2q1.symm hu2r2.symm hv2.symm
            (nodup_map11 hnd11 rfl [0, 1, 5, 10, 4, 9, 6, 2] (by decide))
        · exact absurd (hasCycleOfLength_four_of_vertices h1p2 h2p2.symm h2q2 h1q2.symm hr1_r2 hp2_q2) hc4

/-- Helper for `|V| = 11` Case `(m = 2, s = 0)`:
`v₀` has 4 neighbors in two matched pairs `u₁ ~ u₂` and `u₃ ~ u₄`, with distinct `R`-neighbors
`r₁, r₂, r₃, r₄` and two leftover vertices `w₁, w₂` whose neighbors all lie in `{r₁, r₂, r₃, r₄, w₁, w₂}`.
Proves `w₁ ~ w₂` in 3 lines and constructs an explicit 8-cycle! -/
private theorem has_c8_card11_m2s0 (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3) (hc4 : ¬ HasCycleOfLength H 4)
    {v₀ u₁ u₂ u₃ u₄ r₁ r₂ r₃ r₄ w₁ w₂ : V}
    (hnd11 : ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂] : List V).Nodup)
    (hv1 : H.Adj v₀ u₁) (hv2 : H.Adj v₀ u₂) (hv3 : H.Adj v₀ u₃) (hv4 : H.Adj v₀ u₄)
    (h12 : H.Adj u₁ u₂) (h34 : H.Adj u₃ u₄)
    (hu1r1 : H.Adj u₁ r₁) (hu2r2 : H.Adj u₂ r₂) (hu3r3 : H.Adj u₃ r₃) (hu4r4 : H.Adj u₄ r₄)
    (hw1_sub : H.neighborFinset w₁ ⊆ {r₁, r₂, r₃, r₄, w₂})
    (hw2_sub : H.neighborFinset w₂ ⊆ {r₁, r₂, r₃, r₄, w₁}) :
    HasCycleOfLength H 8 := by
  have _ := h34
  -- Indices in L11 = [0:v₀, 1:u₁, 2:u₂, 3:u₃, 4:u₄, 5:r₁, 6:r₂, 7:r₃, 8:r₄, 9:w₁, 10:w₂]
  have hw12_ne : w₁ ≠ w₂ := ne11 hnd11 rfl 9 10 (by decide)
  have hr12_ne : r₁ ≠ r₂ := ne11 hnd11 rfl 5 6 (by decide)
  have hr34_ne : r₃ ≠ r₄ := ne11 hnd11 rfl 7 8 (by decide)
  -- Step 1: Force w₁ ~ w₂ in 3 lines
  have hw12 : H.Adj w₁ w₂ := by
    by_contra hnw
    have hs1 : H.neighborFinset w₁ ⊆ ({r₁, r₂, r₃, r₄} : Finset V) := by
      intro x hx
      have hm := hw1_sub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd (h ▸ (mem_neighborFinset H w₁ x).mp hx) hnw
    have hs2 : H.neighborFinset w₂ ⊆ ({r₁, r₂, r₃, r₄} : Finset V) := by
      intro x hx
      have hm := hw2_sub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd (h ▸ (mem_neighborFinset H w₂ x).mp hx).symm hnw
    have hu := Finset.card_union_add_card_inter (H.neighborFinset w₁) (H.neighborFinset w₂)
    have hle4 : (H.neighborFinset w₁ ∪ H.neighborFinset w₂).card ≤ 4 := by
      calc (H.neighborFinset w₁ ∪ H.neighborFinset w₂).card
          ≤ ({r₁, r₂, r₃, r₄} : Finset V).card := Finset.card_le_card (Finset.union_subset hs1 hs2)
        _ ≤ 4 := by
          calc ({r₁, r₂, r₃, r₄} : Finset V).card ≤ ({r₂, r₃, r₄} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({r₃, r₄} : Finset V).card + 2 := by have := Finset.card_insert_le r₂ ({r₃, r₄} : Finset V); omega
            _ ≤ 4 := by have := Finset.card_le_two (a := r₃) (b := r₄); omega
    have hle1 := c4_free_common_neighbors_le_one H hc4 hw12_ne
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hu
    have := hdeg w₁; have := hdeg w₂
    omega
  -- Step 2: Each of w₁, w₂ has ≥ 2 neighbors in {r₁, r₂, r₃, r₄}
  have hw1_ge2 : 2 ≤ (H.neighborFinset w₁ ∩ {r₁, r₂, r₃, r₄}).card := by
    have hsub : H.neighborFinset w₁ \ {w₂} ⊆ H.neighborFinset w₁ ∩ {r₁, r₂, r₃, r₄} := by
      intro x hx; rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      refine Finset.mem_inter.mpr ⟨hx.1, ?_⟩
      have hm := hw1_sub hx.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd h hx.2
    have hin : w₂ ∈ H.neighborFinset w₁ := (mem_neighborFinset H w₁ w₂).mpr hw12
    have hc : (H.neighborFinset w₁ \ {w₂}).card = H.degree w₁ - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hin),
        card_neighborFinset_eq_degree, Finset.card_singleton]
    have := Finset.card_le_card hsub; have := hdeg w₁; omega
  have hw2_ge2 : 2 ≤ (H.neighborFinset w₂ ∩ {r₁, r₂, r₃, r₄}).card := by
    have hsub : H.neighborFinset w₂ \ {w₁} ⊆ H.neighborFinset w₂ ∩ {r₁, r₂, r₃, r₄} := by
      intro x hx; rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      refine Finset.mem_inter.mpr ⟨hx.1, ?_⟩
      have hm := hw2_sub hx.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd h hx.2
    have hin : w₁ ∈ H.neighborFinset w₂ := (mem_neighborFinset H w₂ w₁).mpr hw12.symm
    have hc : (H.neighborFinset w₂ \ {w₁}).card = H.degree w₂ - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hin),
        card_neighborFinset_eq_degree, Finset.card_singleton]
    have := Finset.card_le_card hsub; have := hdeg w₂; omega
  -- Step 3: Either (w₁ hits {r₁,r₂} ∧ w₂ hits {r₃,r₄}) or (w₂ hits {r₁,r₂} ∧ w₁ hits {r₃,r₄})!
  have hcross :
      ((H.Adj w₁ r₁ ∨ H.Adj w₁ r₂) ∧ (H.Adj w₂ r₃ ∨ H.Adj w₂ r₄)) ∨
      ((H.Adj w₂ r₁ ∨ H.Adj w₂ r₂) ∧ (H.Adj w₁ r₃ ∨ H.Adj w₁ r₄)) := by
    by_cases h1_34 : H.Adj w₁ r₃ ∨ H.Adj w₁ r₄
    · by_cases h2_12 : H.Adj w₂ r₁ ∨ H.Adj w₂ r₂
      · exact Or.inr ⟨h2_12, h1_34⟩
      · push Not at h2_12
        have h2_sub34 : H.neighborFinset w₂ ∩ {r₁, r₂, r₃, r₄} ⊆ {r₃, r₄} := by
          intro x hx; rw [Finset.mem_inter] at hx
          have hadj := (mem_neighborFinset H w₂ x).mp hx.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with h | h | h | h
          · exact absurd (h ▸ hadj) h2_12.1
          · exact absurd (h ▸ hadj) h2_12.2
          · exact Or.inl h
          · exact Or.inr h
        have h2_eq34 : H.neighborFinset w₂ ∩ {r₁, r₂, r₃, r₄} = {r₃, r₄} := by
          apply Finset.eq_of_subset_of_card_le h2_sub34
          have h2 : ({r₃, r₄} : Finset V).card ≤ 2 := Finset.card_le_two; omega
        have h2r3 : H.Adj w₂ r₃ := (mem_neighborFinset H w₂ r₃).mp (Finset.mem_inter.mp (h2_eq34.symm ▸ Finset.mem_insert_self r₃ {r₄})).1
        have h2r4 : H.Adj w₂ r₄ := (mem_neighborFinset H w₂ r₄).mp (Finset.mem_inter.mp (h2_eq34.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₄))).1
        have h1_12 : H.Adj w₁ r₁ ∨ H.Adj w₁ r₂ := by
          by_contra hno12; push Not at hno12
          have h1_sub34 : H.neighborFinset w₁ ∩ {r₁, r₂, r₃, r₄} ⊆ {r₃, r₄} := by
            intro x hx; rw [Finset.mem_inter] at hx
            have hadj := (mem_neighborFinset H w₁ x).mp hx.1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx.2 with h | h | h | h
            · exact absurd (h ▸ hadj) hno12.1
            · exact absurd (h ▸ hadj) hno12.2
            · exact Or.inl h
            · exact Or.inr h
          have h1_eq34 : H.neighborFinset w₁ ∩ {r₁, r₂, r₃, r₄} = {r₃, r₄} := by
            apply Finset.eq_of_subset_of_card_le h1_sub34
            have h2 : ({r₃, r₄} : Finset V).card ≤ 2 := Finset.card_le_two; omega
          have h1r3 : H.Adj w₁ r₃ := (mem_neighborFinset H w₁ r₃).mp (Finset.mem_inter.mp (h1_eq34.symm ▸ Finset.mem_insert_self r₃ {r₄})).1
          have h1r4 : H.Adj w₁ r₄ := (mem_neighborFinset H w₁ r₄).mp (Finset.mem_inter.mp (h1_eq34.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₄))).1
          exact hc4 (hasCycleOfLength_four_of_vertices h1r3 h2r3.symm h2r4 h1r4.symm hw12_ne hr34_ne)
        exact Or.inl ⟨h1_12, Or.inl h2r3⟩
    · push Not at h1_34
      have h1_sub12 : H.neighborFinset w₁ ∩ {r₁, r₂, r₃, r₄} ⊆ {r₁, r₂} := by
        intro x hx; rw [Finset.mem_inter] at hx
        have hadj := (mem_neighborFinset H w₁ x).mp hx.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.2 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h ▸ hadj) h1_34.1
        · exact absurd (h ▸ hadj) h1_34.2
      have h1_eq12 : H.neighborFinset w₁ ∩ {r₁, r₂, r₃, r₄} = {r₁, r₂} := by
        apply Finset.eq_of_subset_of_card_le h1_sub12
        have h2 : ({r₁, r₂} : Finset V).card ≤ 2 := Finset.card_le_two; omega
      have h1r1 : H.Adj w₁ r₁ := (mem_neighborFinset H w₁ r₁).mp (Finset.mem_inter.mp (h1_eq12.symm ▸ Finset.mem_insert_self r₁ {r₂})).1
      have h1r2 : H.Adj w₁ r₂ := (mem_neighborFinset H w₁ r₂).mp (Finset.mem_inter.mp (h1_eq12.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))).1
      have h2_34 : H.Adj w₂ r₃ ∨ H.Adj w₂ r₄ := by
        by_contra hno34; push Not at hno34
        have h2_sub12 : H.neighborFinset w₂ ∩ {r₁, r₂, r₃, r₄} ⊆ {r₁, r₂} := by
          intro x hx; rw [Finset.mem_inter] at hx
          have hadj := (mem_neighborFinset H w₂ x).mp hx.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (h ▸ hadj) hno34.1
          · exact absurd (h ▸ hadj) hno34.2
        have h2_eq12 : H.neighborFinset w₂ ∩ {r₁, r₂, r₃, r₄} = {r₁, r₂} := by
          apply Finset.eq_of_subset_of_card_le h2_sub12
          have h2 : ({r₁, r₂} : Finset V).card ≤ 2 := Finset.card_le_two; omega
        have h2r1 : H.Adj w₂ r₁ := (mem_neighborFinset H w₂ r₁).mp (Finset.mem_inter.mp (h2_eq12.symm ▸ Finset.mem_insert_self r₁ {r₂})).1
        have h2r2 : H.Adj w₂ r₂ := (mem_neighborFinset H w₂ r₂).mp (Finset.mem_inter.mp (h2_eq12.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂))).1
        exact hc4 (hasCycleOfLength_four_of_vertices h1r1 h2r1.symm h2r2 h1r2.symm hw12_ne hr12_ne)
      exact Or.inl ⟨Or.inl h1r1, h2_34⟩
  -- Step 4: Construct the explicit 8-cycle via nodup_map11!
  rcases hcross with ⟨h1_12, h2_34⟩ | ⟨h2_12, h1_34⟩
  · rcases h1_12 with h1r1 | h1r2 <;> rcases h2_34 with h2r3 | h2r4
    · exact hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 h1r1.symm hw12 h2r3 hu3r3.symm hv3.symm
        (nodup_map11 hnd11 rfl [0, 2, 1, 5, 9, 10, 7, 3] (by decide))
    · exact hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 h1r1.symm hw12 h2r4 hu4r4.symm hv4.symm
        (nodup_map11 hnd11 rfl [0, 2, 1, 5, 9, 10, 8, 4] (by decide))
    · exact hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 h1r2.symm hw12 h2r3 hu3r3.symm hv3.symm
        (nodup_map11 hnd11 rfl [0, 1, 2, 6, 9, 10, 7, 3] (by decide))
    · exact hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 h1r2.symm hw12 h2r4 hu4r4.symm hv4.symm
        (nodup_map11 hnd11 rfl [0, 1, 2, 6, 9, 10, 8, 4] (by decide))
  · rcases h2_12 with h2r1 | h2r2 <;> rcases h1_34 with h1r3 | h1r4
    · exact hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 h2r1.symm hw12.symm h1r3 hu3r3.symm hv3.symm
        (nodup_map11 hnd11 rfl [0, 2, 1, 5, 10, 9, 7, 3] (by decide))
    · exact hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 h2r1.symm hw12.symm h1r4 hu4r4.symm hv4.symm
        (nodup_map11 hnd11 rfl [0, 2, 1, 5, 10, 9, 8, 4] (by decide))
    · exact hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 h2r2.symm hw12.symm h1r3 hu3r3.symm hv3.symm
        (nodup_map11 hnd11 rfl [0, 1, 2, 6, 10, 9, 7, 3] (by decide))
    · exact hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 h2r2.symm hw12.symm h1r4 hu4r4.symm hv4.symm
        (nodup_map11 hnd11 rfl [0, 1, 2, 6, 10, 9, 8, 4] (by decide))

set_option maxHeartbeats 800000 in
/-- **Unconditional `|V| ≤ 11` Erdős #64 Theorem (Zero `sorry`s):**
Every finite nonempty graph `G` on at most `11` vertices with `δ(G) ≥ 3` contains a cycle of
length `4` or `8` (hence satisfies Erdős #64)!
Proof via edge-minimality + Handshaking (`∃ v₀, deg(v₀) ≥ 4`) + exact `C_4`-free neighborhood
counting (`2 * |M| + 3 * |S| ≤ 10`, `|M| + |S| ≥ 4`, `Even |M|`), which leaves ONLY
`(m = 1, s = 2)` (`has_c8_card11_m1s2`) and `(m = 2, s = 0)` (`has_c8_card11_m2s0`). -/
theorem erdos64_of_card_le_eleven (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V ≤ 11) :
    HasPowerOfTwoCycle G := by
  by_cases hle10 : Fintype.card V ≤ 10
  · exact erdos64_of_card_le_ten G hne hdeg hle10
  · have h11 : Fintype.card V = 11 := by omega
    by_contra hno
    obtain ⟨H, _, _, hHdeg, hHno, hHcrit⟩ := exists_edge_minimal_counterexample G hdeg hno
    have hc4 : ¬ HasCycleOfLength H 4 := fun h => hHno (hasPowerOfTwoCycle_of_c4 h)
    -- Step 1: Handshaking parity forces some v₀ with H.degree v₀ ≥ 4
    have hex4 : ∃ v₀ : V, 4 ≤ H.degree v₀ := by
      by_contra hall; push Not at hall
      have hreg : ∀ v : V, H.degree v = 3 := fun v => by have := hHdeg v; have := hall v; omega
      have hshake := H.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : V, H.degree v = 33 := by
        calc ∑ v : V, H.degree v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hreg v
          _ = 3 * Fintype.card V := by simp [mul_comm]
          _ = 33 := by rw [h11]
      omega
    rcases hex4 with ⟨v₀, hv₀4⟩
    let N : Finset V := H.neighborFinset v₀
    let R : Finset V := Finset.univ \ insert v₀ N
    have hv₀_notN : v₀ ∉ N := fun h => H.loopless.irrefl v₀ ((mem_neighborFinset H v₀ v₀).mp h)
    have hN_card : N.card = H.degree v₀ := card_neighborFinset_eq_degree H v₀
    have hR_card : R.card = 10 - H.degree v₀ := by
      have h1 : (insert v₀ N).card = H.degree v₀ + 1 := by
        rw [Finset.card_insert_of_notMem hv₀_notN, hN_card]
      have h2 : R.card = Fintype.card V - (insert v₀ N).card := by
        simp only [R]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    -- Step 2: Every u ∈ N has deg(u) = 3 (edge-minimal) and ≤ 1 neighbor in N (C_4-free)
    have hN_deg3 : ∀ u ∈ N, H.degree u = 3 := fun u hu =>
      (hHcrit v₀ u ((mem_neighborFinset H v₀ u).mp hu)).resolve_left (by omega)
    have hN_in_le1 : ∀ u ∈ N, (H.neighborFinset u ∩ N).card ≤ 1 := by
      intro u hu
      by_contra hgt
      have hge2 : 1 < (H.neighborFinset u ∩ N).card := by omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hne12⟩ := Finset.one_lt_card.mp hge2
      have hvu : H.Adj v₀ u := (mem_neighborFinset H v₀ u).mp hu
      have hw1u : H.Adj u w₁ := (mem_neighborFinset H u w₁).mp (Finset.mem_inter.mp hw₁).1
      have hw2u : H.Adj u w₂ := (mem_neighborFinset H u w₂).mp (Finset.mem_inter.mp hw₂).1
      have hv1 : H.Adj v₀ w₁ := (mem_neighborFinset H v₀ w₁).mp (Finset.mem_inter.mp hw₁).2
      have hv2 : H.Adj v₀ w₂ := (mem_neighborFinset H v₀ w₂).mp (Finset.mem_inter.mp hw₂).2
      exact hc4 (hasCycleOfLength_four_of_vertices hv1 hw1u.symm hw2u hv2.symm hvu.ne hne12)
    -- Step 3: Partition N into M (1 neighbor in N) and S (0 neighbors in N)
    let M : Finset V := N.filter fun u => (H.neighborFinset u ∩ N).card = 1
    let S : Finset V := N.filter fun u => (H.neighborFinset u ∩ N).card = 0
    have hMS_disj : Disjoint M S := by
      rw [Finset.disjoint_left]; intro u h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hMS_union : M ∪ S = N := by
      ext u; simp only [M, S, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
      · intro hu; have hle := hN_in_le1 u hu
        by_cases h1 : (H.neighborFinset u ∩ N).card = 1
        · exact Or.inl ⟨hu, h1⟩
        · exact Or.inr ⟨hu, by omega⟩
    have hMS_card : M.card + S.card = H.degree v₀ := by
      rw [← Finset.card_union_of_disjoint hMS_disj, hMS_union, hN_card]
    -- Every u ∈ M has a unique mate inside M, so M.card is EVEN!
    have hM_even : Even M.card := by
      let K : SimpleGraph M := H.induce (M : Set V)
      have hKdeg1 : ∀ x : M, K.degree x = 1 := by
        intro x
        have hxN : x.1 ∈ N := (Finset.mem_filter.mp x.2).1
        have hx1 : (H.neighborFinset x.1 ∩ N).card = 1 := (Finset.mem_filter.mp x.2).2
        rw [← card_neighborFinset_eq_degree]
        have hbij : (K.neighborFinset x).card = (H.neighborFinset x.1 ∩ N).card := by
          refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
          · intro y hy; rw [mem_neighborFinset] at hy
            exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H x.1 y.1).mpr hy, (Finset.mem_filter.mp y.2).1⟩
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro w hw
            rw [Finset.mem_inter, mem_neighborFinset] at hw
            have hwM : w ∈ M := by
              refine Finset.mem_filter.mpr ⟨hw.2, ?_⟩
              have hle := hN_in_le1 w hw.2
              have hpos : 0 < (H.neighborFinset w ∩ N).card :=
                Finset.card_pos.mpr ⟨x.1, Finset.mem_inter.mpr ⟨(mem_neighborFinset H w x.1).mpr hw.1.symm, hxN⟩⟩
              omega
            exact ⟨⟨w, hwM⟩, (mem_neighborFinset K x ⟨w, hwM⟩).mpr hw.1, rfl⟩
        omega
      have hshake := K.sum_degrees_eq_twice_card_edges
      have hsum : ∑ x : M, K.degree x = M.card := by
        calc ∑ x : M, K.degree x = ∑ _x : M, 1 := Finset.sum_congr rfl fun x _ => hKdeg1 x
          _ = Fintype.card M := by simp
          _ = M.card := Fintype.card_coe M
      exact ⟨K.edgeFinset.card, by omega⟩
    -- Step 4: External neighborhoods ext(u) = N(u) ∩ R are pairwise disjoint with sizes 1 (on M) and 2 (on S)
    have hext_disj : Set.PairwiseDisjoint (N : Set V) (fun u => H.neighborFinset u ∩ R) := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 : H.Adj u₁ r := (mem_neighborFinset H u₁ r).mp (Finset.mem_inter.mp hr1).1
      have h2 : H.Adj u₂ r := (mem_neighborFinset H u₂ r).mp (Finset.mem_inter.mp hr2).1
      have hv1 : H.Adj v₀ u₁ := (mem_neighborFinset H v₀ u₁).mp hu₁
      have hv2 : H.Adj v₀ u₂ := (mem_neighborFinset H v₀ u₂).mp hu₂
      have hvr : v₀ ≠ r := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr1).2).2 (h ▸ Finset.mem_insert_self v₀ N)
      exact hc4 (hasCycleOfLength_four_of_vertices hv1 h1 h2.symm hv2.symm hvr hne)
    have hext_card : ∀ u ∈ N, (H.neighborFinset u ∩ R).card = 2 - (H.neighborFinset u ∩ N).card := by
      intro u hu
      have hvu : H.Adj v₀ u := (mem_neighborFinset H v₀ u).mp hu
      have hpart : H.neighborFinset u = insert v₀ ((H.neighborFinset u ∩ N) ∪ (H.neighborFinset u ∩ R)) := by
        ext w; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff,
          Finset.mem_univ, true_and, mem_neighborFinset]
        constructor
        · intro hw
          by_cases hwv : w = v₀; · exact Or.inl hwv
          by_cases hwN : w ∈ N; · exact Or.inr (Or.inl ⟨hw, hwN⟩)
          · exact Or.inr (Or.inr ⟨hw, by simp [hwv, hwN]⟩)
        · rintro (rfl | ⟨hw, _⟩ | ⟨hw, _⟩); exact hvu.symm; exact hw; exact hw
      have hv_not : v₀ ∉ (H.neighborFinset u ∩ N) ∪ (H.neighborFinset u ∩ R) := by
        simp [hv₀_notN, R]
      have hdNR : Disjoint (H.neighborFinset u ∩ N) (H.neighborFinset u ∩ R) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).2)
      have hc := congrArg Finset.card hpart
      rw [card_neighborFinset_eq_degree, hN_deg3 u hu, Finset.card_insert_of_notMem hv_not,
        Finset.card_union_of_disjoint hdNR] at hc
      omega
    have hbi : (N.biUnion fun u => H.neighborFinset u ∩ R).card ≤ R.card :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
    rw [Finset.card_biUnion hext_disj] at hbi
    have hsum_ext : ∑ u ∈ N, (H.neighborFinset u ∩ R).card = M.card + 2 * S.card := by
      rw [← hMS_union, Finset.sum_union hMS_disj]
      have hM1 : ∑ u ∈ M, (H.neighborFinset u ∩ R).card = M.card := by
        calc ∑ u ∈ M, (H.neighborFinset u ∩ R).card
            = ∑ _u ∈ M, 1 := Finset.sum_congr rfl fun u hu => by
                rw [hext_card u (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2]
          _ = M.card := by simp
      have hS2 : ∑ u ∈ S, (H.neighborFinset u ∩ R).card = 2 * S.card := by
        calc ∑ u ∈ S, (H.neighborFinset u ∩ R).card
            = ∑ _u ∈ S, 2 := Finset.sum_congr rfl fun u hu => by
                rw [hext_card u (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2]
          _ = 2 * S.card := by simp [mul_comm]
      omega
    -- Exact arithmetic forces ONLY (M.card = 2 ∧ S.card = 2) ∨ (M.card = 4 ∧ S.card = 0)!
    have hcases : (M.card = 2 ∧ S.card = 2) ∨ (M.card = 4 ∧ S.card = 0) := by
      rcases hM_even with ⟨k, hk⟩
      omega
    rcases hcases with ⟨hM2, hS2⟩ | ⟨hM4, hS0⟩
    · -- ========================================================================
      -- CASE 1: M.card = 2, S.card = 2, N.card = 4, R.card = 6
      -- ========================================================================
      obtain ⟨u₁, u₂, hu12_ne, hMeq⟩ := Finset.card_eq_two.mp hM2
      obtain ⟨u₃, u₄, hu34_ne, hSeq⟩ := Finset.card_eq_two.mp hS2
      have hu1M : u₁ ∈ M := hMeq ▸ by simp
      have hu2M : u₂ ∈ M := hMeq ▸ by simp
      have hu3S : u₃ ∈ S := hSeq ▸ by simp
      have hu4S : u₄ ∈ S := hSeq ▸ by simp
      have hu1N : u₁ ∈ N := (Finset.mem_filter.mp hu1M).1
      have hu2N : u₂ ∈ N := (Finset.mem_filter.mp hu2M).1
      have hu3N : u₃ ∈ N := (Finset.mem_filter.mp hu3S).1
      have hu4N : u₄ ∈ N := (Finset.mem_filter.mp hu4S).1
      -- Since u₁ ∈ M has a neighbor in N, and u₃, u₄ ∈ S have 0 neighbors in N, u₁ ~ u₂!
      have h12 : H.Adj u₁ u₂ := by
        have hpos : (H.neighborFinset u₁ ∩ N).Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hu1M).2]; omega)
        rcases hpos with ⟨w, hw⟩
        rw [Finset.mem_inter, mem_neighborFinset] at hw
        have hwMS : w ∈ M ∪ S := hMS_union ▸ hw.2
        rw [Finset.mem_union] at hwMS
        rcases hwMS with hwM | hwS
        · rw [hMeq] at hwM; simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
          rcases hwM with h | h
          · exact absurd (h ▸ hw.1) (H.loopless.irrefl u₁)
          · exact h ▸ hw.1
        · exfalso
          have h0 := (Finset.mem_filter.mp hwS).2
          have hpos' : 0 < (H.neighborFinset w ∩ N).card :=
            Finset.card_pos.mpr ⟨u₁, Finset.mem_inter.mpr ⟨(mem_neighborFinset H w u₁).mpr hw.1.symm, hu1N⟩⟩
          omega
      -- Extract the 6 external neighbors r₁, r₂, p₁, p₂, q₁, q₂
      have he1 : (H.neighborFinset u₁ ∩ R).card = 1 := by rw [hext_card u₁ hu1N, (Finset.mem_filter.mp hu1M).2]
      have he2 : (H.neighborFinset u₂ ∩ R).card = 1 := by rw [hext_card u₂ hu2N, (Finset.mem_filter.mp hu2M).2]
      have he3 : (H.neighborFinset u₃ ∩ R).card = 2 := by rw [hext_card u₃ hu3N, (Finset.mem_filter.mp hu3S).2]
      have he4 : (H.neighborFinset u₄ ∩ R).card = 2 := by rw [hext_card u₄ hu4N, (Finset.mem_filter.mp hu4S).2]
      obtain ⟨r₁, hr1_eq⟩ := Finset.card_eq_one.mp he1
      obtain ⟨r₂, hr2_eq⟩ := Finset.card_eq_one.mp he2
      obtain ⟨p₁, p₂, hp12_ne, hp_eq⟩ := Finset.card_eq_two.mp he3
      obtain ⟨q₁, q₂, hq12_ne, hq_eq⟩ := Finset.card_eq_two.mp he4
      have hr1_in : r₁ ∈ H.neighborFinset u₁ ∩ R := hr1_eq ▸ by simp
      have hr2_in : r₂ ∈ H.neighborFinset u₂ ∩ R := hr2_eq ▸ by simp
      have hp1_in : p₁ ∈ H.neighborFinset u₃ ∩ R := hp_eq ▸ by simp
      have hp2_in : p₂ ∈ H.neighborFinset u₃ ∩ R := hp_eq ▸ by simp
      have hq1_in : q₁ ∈ H.neighborFinset u₄ ∩ R := hq_eq ▸ by simp
      have hq2_in : q₂ ∈ H.neighborFinset u₄ ∩ R := hq_eq ▸ by simp
      have hNeq : N = {u₁, u₂, u₃, u₄} := by
        rw [← hMS_union, hMeq, hSeq]; ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hReq : R = {r₁, r₂, p₁, p₂, q₁, q₂} := by
        have hbi_eq : N.biUnion (fun u => H.neighborFinset u ∩ R) = R :=
          Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right) (by
            rw [Finset.card_biUnion hext_disj, hsum_ext]; omega)
        rw [← hbi_eq, hNeq]
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨u, (rfl | rfl | rfl | rfl), hw⟩
          · rw [hr1_eq, Finset.mem_singleton] at hw; exact Or.inl hw
          · rw [hr2_eq, Finset.mem_singleton] at hw; exact Or.inr (Or.inl hw)
          · rw [hp_eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · rw [hq_eq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact ⟨u₁, by simp, hr1_in⟩
          · exact ⟨u₂, by simp, hr2_in⟩
          · exact ⟨u₃, by simp, hp1_in⟩
          · exact ⟨u₃, by simp, hp2_in⟩
          · exact ⟨u₄, by simp, hq1_in⟩
          · exact ⟨u₄, by simp, hq2_in⟩
      -- Show all 11 vertices are pairwise distinct (via card = 11!)
      let L11 : List V := [v₀, u₁, u₂, u₃, u₄, r₁, r₂, p₁, p₂, q₁, q₂]
      have hL11_all : ∀ w : V, w ∈ L11 := by
        intro w
        by_cases hwv : w = v₀; · simp [L11, hwv]
        by_cases hwN : w ∈ N
        · rw [hNeq] at hwN; simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl | rfl | rfl <;> simp [L11]
        · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwv, hwN]⟩
          rw [hReq] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L11]
      have hL11_nd : L11.Nodup := by
        have hto : L11.toFinset = Finset.univ := by ext w; simp [hL11_all w]
        have hc : L11.dedup.length = L11.length := by
          rw [← List.card_toFinset, hto, Finset.card_univ, h11]; rfl
        exact List.dedup_eq_self.mp ((List.dedup_sublist L11).eq_of_length hc)
      have hR_sub_from_u : ∀ (r u : V), u ∈ N → r ∈ H.neighborFinset u ∩ R →
          H.neighborFinset r ⊆ insert u (R.erase r) := by
        intro r u hu hr w hw
        have hadj : H.Adj r w := (mem_neighborFinset H r w).mp hw
        by_cases hwu : w = u; · exact Finset.mem_insert.mpr (Or.inl hwu)
        apply Finset.mem_insert_of_mem
        refine Finset.mem_erase.mpr ⟨hadj.ne.symm, ?_⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
        rw [Finset.mem_insert]
        rintro (hwv | hwN)
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr).2).2
            (Finset.mem_insert_of_mem ((mem_neighborFinset H v₀ r).mpr (hwv ▸ hadj).symm))
        · have hin : r ∈ H.neighborFinset w ∩ R := Finset.mem_inter.mpr ⟨(mem_neighborFinset H w r).mpr hadj.symm, (Finset.mem_inter.mp hr).2⟩
          exact Finset.disjoint_left.mp (hext_disj hwN hu hwu) hin hr
      have hr1_sub : H.neighborFinset r₁ ⊆ {u₁, r₂, p₁, p₂, q₁, q₂} := by
        intro w hw
        have hm := hR_sub_from_u r₁ u₁ hu1N hr1_in hw
        rw [Finset.mem_insert, Finset.mem_erase, hReq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | ⟨hne, h | h | h | h | h | h⟩
        · exact Or.inl h
        · exact absurd h hne
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      have hr2_sub : H.neighborFinset r₂ ⊆ {u₂, r₁, p₁, p₂, q₁, q₂} := by
        intro w hw
        have hm := hR_sub_from_u r₂ u₂ hu2N hr2_in hw
        rw [Finset.mem_insert, Finset.mem_erase, hReq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | ⟨hne, h | h | h | h | h | h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd h hne
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      exact hHno (hasPowerOfTwoCycle_of_c8 (has_c8_card11_m1s2 H hHdeg hc4 hL11_nd
        (fun w => by have := hL11_all w; simp only [L11, List.mem_cons, List.not_mem_nil, or_false] at this; exact this)
        ((mem_neighborFinset H v₀ u₁).mp hu1N) ((mem_neighborFinset H v₀ u₂).mp hu2N)
        h12
        ((mem_neighborFinset H u₁ r₁).mp (Finset.mem_inter.mp hr1_in).1)
        ((mem_neighborFinset H u₂ r₂).mp (Finset.mem_inter.mp hr2_in).1)
        ((mem_neighborFinset H u₃ p₁).mp (Finset.mem_inter.mp hp1_in).1)
        ((mem_neighborFinset H u₃ p₂).mp (Finset.mem_inter.mp hp2_in).1)
        ((mem_neighborFinset H u₄ q₁).mp (Finset.mem_inter.mp hq1_in).1)
        ((mem_neighborFinset H u₄ q₂).mp (Finset.mem_inter.mp hq2_in).1)
        hr1_sub hr2_sub))
    · -- ========================================================================
      -- CASE 2: M.card = 4, S.card = 0, N.card = 4, R.card = 6
      -- ========================================================================
      have hMN : M = N := by
        have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
        rw [← hMS_union, hSempty, Finset.union_empty]
      -- Pick u₁ ∈ N, its unique neighbor u₂ ∈ N, then the remaining 2 vertices u₃ ~ u₄ in N!
      have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
      rcases hNne with ⟨u₁, hu1N⟩
      have hu1M : u₁ ∈ M := hMN ▸ hu1N
      have hu1_pos : (H.neighborFinset u₁ ∩ N).Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hu1M).2]; omega)
      rcases hu1_pos with ⟨u₂, hu2_in⟩
      have h12 : H.Adj u₁ u₂ := (mem_neighborFinset H u₁ u₂).mp (Finset.mem_inter.mp hu2_in).1
      have hu2N : u₂ ∈ N := (Finset.mem_inter.mp hu2_in).2
      have hu12_ne : u₁ ≠ u₂ := h12.ne
      have hremN : ((N.erase u₁).erase u₂).card = 2 := by
        have h2in : u₂ ∈ N.erase u₁ := Finset.mem_erase.mpr ⟨hu12_ne.symm, hu2N⟩
        rw [Finset.card_erase_of_mem h2in, Finset.card_erase_of_mem hu1N, hN_card]; omega
      obtain ⟨u₃, u₄, hu34_ne, hrem_eq⟩ := Finset.card_eq_two.mp hremN
      have hu3_in : u₃ ∈ (N.erase u₁).erase u₂ := hrem_eq ▸ by simp
      have hu4_in : u₄ ∈ (N.erase u₁).erase u₂ := hrem_eq ▸ by simp
      have hu3N : u₃ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_in).2).2
      have hu4N : u₄ ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hu4_in).2).2
      have hNeq : N = {u₁, u₂, u₃, u₄} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl; exact hu1N; exact hu2N; exact hu3N; exact hu4N
        · have hu3_ne2 : u₃ ≠ u₂ := (Finset.mem_erase.mp hu3_in).1
          have hu3_ne1 : u₃ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_in).2).1
          have hu4_ne2 : u₄ ≠ u₂ := (Finset.mem_erase.mp hu4_in).1
          have hu4_ne1 : u₄ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu4_in).2).1
          rw [hN_card, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hu34_ne]
          · omega
          · simp [hu3_ne2.symm, hu4_ne2.symm]
          · simp [hu12_ne, hu3_ne1.symm, hu4_ne1.symm]
      have h34 : H.Adj u₃ u₄ := by
        have hu3M : u₃ ∈ M := hMN ▸ hu3N
        have hpos : (H.neighborFinset u₃ ∩ N).Nonempty :=
          Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hu3M).2]; omega)
        rcases hpos with ⟨w, hw⟩
        rw [Finset.mem_inter, mem_neighborFinset] at hw
        have hwN := hw.2; rw [hNeq] at hwN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with h1 | h2 | h3 | h4
        · -- u₃ ~ u₁ contradicts |N(u₁) ∩ N| = 1 (since u₁ ~ u₂ and u₃ ≠ u₂)
          have hcard1 := (Finset.mem_filter.mp hu1M).2
          have hu3_ne2 : u₃ ≠ u₂ := (Finset.mem_erase.mp hu3_in).1
          have hsub : ({u₂, u₃} : Finset V) ⊆ H.neighborFinset u₁ ∩ N := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx1 | hx2
            · exact hx1 ▸ hu2_in
            · exact hx2 ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₁ u₃).mpr (h1 ▸ hw.1).symm, hu3N⟩
          have h2' := Finset.card_le_card hsub; rw [Finset.card_pair hu3_ne2.symm] at h2'; omega
        · -- u₃ ~ u₂ contradicts |N(u₂) ∩ N| = 1 (since u₂ ~ u₁ and u₃ ≠ u₁)
          have hu2M : u₂ ∈ M := hMN ▸ hu2N
          have hcard1 := (Finset.mem_filter.mp hu2M).2
          have hu3_ne1 : u₃ ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_in).2).1
          have hsub : ({u₁, u₃} : Finset V) ⊆ H.neighborFinset u₂ ∩ N := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx1 | hx2
            · exact hx1 ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₂ u₁).mpr h12.symm, hu1N⟩
            · exact hx2 ▸ Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₂ u₃).mpr (h2 ▸ hw.1).symm, hu3N⟩
          have h2' := Finset.card_le_card hsub; rw [Finset.card_pair hu3_ne1.symm] at h2'; omega
        · exact absurd (h3 ▸ hw.1) (H.loopless.irrefl u₃)
        · exact h4 ▸ hw.1
      -- Extract unique R-neighbors r₁, r₂, r₃, r₄ of u₁, u₂, u₃, u₄
      have hu2M : u₂ ∈ M := hMN ▸ hu2N
      have hu3M : u₃ ∈ M := hMN ▸ hu3N
      have hu4M : u₄ ∈ M := hMN ▸ hu4N
      have he1 : (H.neighborFinset u₁ ∩ R).card = 1 := by rw [hext_card u₁ hu1N, (Finset.mem_filter.mp hu1M).2]
      have he2 : (H.neighborFinset u₂ ∩ R).card = 1 := by rw [hext_card u₂ hu2N, (Finset.mem_filter.mp hu2M).2]
      have he3 : (H.neighborFinset u₃ ∩ R).card = 1 := by rw [hext_card u₃ hu3N, (Finset.mem_filter.mp hu3M).2]
      have he4 : (H.neighborFinset u₄ ∩ R).card = 1 := by rw [hext_card u₄ hu4N, (Finset.mem_filter.mp hu4M).2]
      obtain ⟨r₁, hr1_eq⟩ := Finset.card_eq_one.mp he1
      obtain ⟨r₂, hr2_eq⟩ := Finset.card_eq_one.mp he2
      obtain ⟨r₃, hr3_eq⟩ := Finset.card_eq_one.mp he3
      obtain ⟨r₄, hr4_eq⟩ := Finset.card_eq_one.mp he4
      have hr1_in : r₁ ∈ H.neighborFinset u₁ ∩ R := hr1_eq ▸ by simp
      have hr2_in : r₂ ∈ H.neighborFinset u₂ ∩ R := hr2_eq ▸ by simp
      have hr3_in : r₃ ∈ H.neighborFinset u₃ ∩ R := hr3_eq ▸ by simp
      have hr4_in : r₄ ∈ H.neighborFinset u₄ ∩ R := hr4_eq ▸ by simp
      let R4 : Finset V := N.biUnion fun u => H.neighborFinset u ∩ R
      have hR4_eq : R4 = {r₁, r₂, r₃, r₄} := by
        simp only [R4, hNeq]; ext w
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨u, (rfl | rfl | rfl | rfl), hw⟩
          · rw [hr1_eq, Finset.mem_singleton] at hw; simp [hw]
          · rw [hr2_eq, Finset.mem_singleton] at hw; simp [hw]
          · rw [hr3_eq, Finset.mem_singleton] at hw; simp [hw]
          · rw [hr4_eq, Finset.mem_singleton] at hw; simp [hw]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨u₁, by simp, hr1_in⟩
          · exact ⟨u₂, by simp, hr2_in⟩
          · exact ⟨u₃, by simp, hr3_in⟩
          · exact ⟨u₄, by simp, hr4_in⟩
      have hR4_sub : R4 ⊆ R := Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
      have hR4_card : R4.card = 4 := by
        simp only [R4]; rw [Finset.card_biUnion hext_disj, hsum_ext]; omega
      have hW_card : (R \ R4).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR4_sub, hR4_card]; omega
      obtain ⟨w₁, w₂, hw12_ne, hWeq⟩ := Finset.card_eq_two.mp hW_card
      have hw1_in : w₁ ∈ R \ R4 := hWeq ▸ by simp
      have hw2_in : w₂ ∈ R \ R4 := hWeq ▸ by simp
      have hReq : R = {r₁, r₂, r₃, r₄, w₁, w₂} := by
        ext z
        by_cases hz4 : z ∈ R4
        · have hzR := hR4_sub hz4
          rw [hR4_eq] at hz4
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          exact ⟨fun _ => by tauto, fun _ => hzR⟩
        · constructor
          · intro hzR
            have hzW : z ∈ R \ R4 := Finset.mem_sdiff.mpr ⟨hzR, hz4⟩
            rw [hWeq] at hzW
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzW ⊢
            tauto
          · intro hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
            · exact (Finset.mem_inter.mp hr1_in).2
            · exact (Finset.mem_inter.mp hr2_in).2
            · exact (Finset.mem_inter.mp hr3_in).2
            · exact (Finset.mem_inter.mp hr4_in).2
            · exact (Finset.mem_sdiff.mp hw1_in).1
            · exact (Finset.mem_sdiff.mp hw2_in).1
      -- Show all 11 vertices are pairwise distinct (via card = 11!)
      let L11 : List V := [v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂]
      have hL11_all : ∀ z : V, z ∈ L11 := by
        intro z
        by_cases hzv : z = v₀; · simp [L11, hzv]
        by_cases hzN : z ∈ N
        · rw [hNeq] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
          rcases hzN with rfl | rfl | rfl | rfl <;> simp [L11]
        · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzv, hzN]⟩
          rw [hReq] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
          rcases hzR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L11]
      have hL11_nd : L11.Nodup := by
        have hto : L11.toFinset = Finset.univ := by ext z; simp [hL11_all z]
        have hc : L11.dedup.length = L11.length := by
          rw [← List.card_toFinset, hto, Finset.card_univ, h11]; rfl
        exact List.dedup_eq_self.mp ((List.dedup_sublist L11).eq_of_length hc)
      -- Neighbors of w₁ (resp. w₂) all lie in R \ {w₁} = {r₁, r₂, r₃, r₄, w₂}
      have hw_sub_R : ∀ w ∈ R \ R4, H.neighborFinset w ⊆ R.erase w := by
        intro w hw z hz
        have hadj : H.Adj w z := (mem_neighborFinset H w z).mp hz
        refine Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩⟩
        rw [Finset.mem_insert]
        rintro (hzv | hzN)
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
            (Finset.mem_insert_of_mem ((mem_neighborFinset H v₀ w).mpr (hzv ▸ hadj).symm))
        · have hw_in4 : w ∈ R4 := Finset.mem_biUnion.mpr ⟨z, hzN,
            Finset.mem_inter.mpr ⟨(mem_neighborFinset H z w).mpr hadj.symm, (Finset.mem_sdiff.mp hw).1⟩⟩
          exact (Finset.mem_sdiff.mp hw).2 hw_in4
      have hw1_sub : H.neighborFinset w₁ ⊆ {r₁, r₂, r₃, r₄, w₂} := by
        intro z hz
        have hm := hw_sub_R w₁ hw1_in hz
        rw [Finset.mem_erase, hReq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm.2 with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact absurd h hm.1
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      have hw2_sub : H.neighborFinset w₂ ⊆ {r₁, r₂, r₃, r₄, w₁} := by
        intro z hz
        have hm := hw_sub_R w₂ hw2_in hz
        rw [Finset.mem_erase, hReq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm.2 with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact absurd h hm.1
      exact hHno (hasPowerOfTwoCycle_of_c8 (has_c8_card11_m2s0 H hHdeg hc4 hL11_nd
        ((mem_neighborFinset H v₀ u₁).mp hu1N) ((mem_neighborFinset H v₀ u₂).mp hu2N)
        ((mem_neighborFinset H v₀ u₃).mp hu3N) ((mem_neighborFinset H v₀ u₄).mp hu4N)
        h12 h34
        ((mem_neighborFinset H u₁ r₁).mp (Finset.mem_inter.mp hr1_in).1)
        ((mem_neighborFinset H u₂ r₂).mp (Finset.mem_inter.mp hr2_in).1)
        ((mem_neighborFinset H u₃ r₃).mp (Finset.mem_inter.mp hr3_in).1)
        ((mem_neighborFinset H u₄ r₄).mp (Finset.mem_inter.mp hr4_in).1)
        hw1_sub hw2_sub))

end CardEqEleven

section TriangleContraction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex type obtained by contracting a triangle `{x, y, z}` to a single vertex `none`. -/
abbrev ContractTriV (x y z : V) := Option {w : V // w ≠ x ∧ w ≠ y ∧ w ≠ z}

/-- **Triangle Contraction Graph `H / T`:**
Contracts a triangle `T = {x, y, z}` into `none`, preserving all edges inside `V \ T` and
joining `none` to every `w ∈ V \ T` adjacent to at least one of `x, y, z`. -/
def contractTriangle (H : SimpleGraph V) (x y z : V) : SimpleGraph (ContractTriV x y z) where
  Adj u v := match u, v with
    | none, none => False
    | none, some w => H.Adj x w.1 ∨ H.Adj y w.1 ∨ H.Adj z w.1
    | some w, none => H.Adj x w.1 ∨ H.Adj y w.1 ∨ H.Adj z w.1
    | some u, some w => H.Adj u.1 w.1
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u with
    | none => exact h
    | some w => exact H.loopless.irrefl w.1 h⟩

instance instDecidableRelContractTriangle (H : SimpleGraph V) [DecidableRel H.Adj] (x y z : V) :
    DecidableRel (contractTriangle H x y z).Adj := fun u v => by
  cases u <;> cases v
  · exact isFalse id
  · exact inferInstanceAs (Decidable (H.Adj x _ ∨ H.Adj y _ ∨ H.Adj z _))
  · exact inferInstanceAs (Decidable (H.Adj x _ ∨ H.Adj y _ ∨ H.Adj z _))
  · exact inferInstanceAs (Decidable (H.Adj _ _))

/-- **Exact Order Reduction (`|V(H/T)| = |V| - 2`, Zero `sorry`s):** -/
theorem card_contractTriV {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Fintype.card (ContractTriV x y z) = Fintype.card V - 2 := by
  have hT3 : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hxz]
  have hsub : Fintype.card {w : V // w ≠ x ∧ w ≠ y ∧ w ≠ z} = Fintype.card V - 3 := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun w : V => w ≠ x ∧ w ≠ y ∧ w ≠ z) = Finset.univ \ {x, y, z} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hT3]
  have hge3 : 3 ≤ Fintype.card V := by
    calc 3 = ({x, y, z} : Finset V).card := hT3.symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  rw [Fintype.card_option, hsub]
  omega

omit [Fintype V] [DecidableEq V] in
/-- In a `C_4`-free graph `H` with triangle `{x, y, z}`, no external vertex `w ∉ {x, y, z}`
can be adjacent to two distinct vertices of `{x, y, z}`. -/
private theorem c4_free_triangle_ext_unique (H : SimpleGraph V)
    (hc4 : ¬ HasCycleOfLength H 4)
    {x y z w : V} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z) :
    (H.Adj x w → ¬ H.Adj y w ∧ ¬ H.Adj z w) ∧
    (H.Adj y w → ¬ H.Adj z w) := by
  refine ⟨fun h1 => ⟨fun h2 => ?_, fun h3 => ?_⟩, fun h2 h3 => ?_⟩
  · exact hc4 (hasCycleOfLength_four_of_vertices h1.symm hzx.symm hyz.symm h2 hwz hxy.ne)
  · exact hc4 (hasCycleOfLength_four_of_vertices h1.symm hxy hyz h3 hwy hzx.ne.symm)
  · exact hc4 (hasCycleOfLength_four_of_vertices h2.symm hxy.symm hzx.symm h3 hwx hyz.ne)

/-- **Contracted Vertex Degree Preservation (`deg_{H/T}(v_T) = 3`, Zero `sorry`s):**
In a `C_4`-free graph `H`, contracting a triangle `T = {x, y, z}` whose three vertices all
have degree `3` gives `(contractTriangle H x y z).degree none = 3`. -/
theorem contractTriangle_degree_none (H : SimpleGraph V) [DecidableRel H.Adj]
    (hc4 : ¬ HasCycleOfLength H 4)
    {x y z : V} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (hdx : H.degree x = 3) (hdy : H.degree y = 3) (hdz : H.degree z = 3) :
    (contractTriangle H x y z).degree none = 3 := by
  let T : Finset V := {x, y, z}
  let A : Finset V := H.neighborFinset x \ T
  let B : Finset V := H.neighborFinset y \ T
  let C : Finset V := H.neighborFinset z \ T
  have hA1 : A.card = 1 := by
    have hsub : ({y, z} : Finset V) ⊆ H.neighborFinset x := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl; exact hxy; exact hzx.symm
    have heq : A = H.neighborFinset x \ {y, z} := by
      ext w; simp only [A, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h1.ne.symm, h2, h3⟩⟩
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
      Finset.card_pair hyz.ne, hdx]
  have hB1 : B.card = 1 := by
    have hsub : ({x, z} : Finset V) ⊆ H.neighborFinset y := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl; exact hxy.symm; exact hyz
    have heq : B = H.neighborFinset y \ {x, z} := by
      ext w; simp only [B, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h1.ne.symm, h3⟩⟩
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
      Finset.card_pair hzx.ne.symm, hdy]
  have hC1 : C.card = 1 := by
    have hsub : ({x, y} : Finset V) ⊆ H.neighborFinset z := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl; exact hzx; exact hyz.symm
    have heq : C = H.neighborFinset z \ {x, y} := by
      ext w; simp only [C, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, h1.ne.symm⟩⟩
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree,
      Finset.card_pair hxy.ne, hdz]
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro w hA hB
    simp only [A, B, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hA hB
    exact (c4_free_triangle_ext_unique H hc4 hxy hyz hzx hA.2.1 hA.2.2.1 hA.2.2.2).1 hA.1 |>.1 hB.1
  have hdisjAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro w hA hC
    simp only [A, C, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hA hC
    exact (c4_free_triangle_ext_unique H hc4 hxy hyz hzx hA.2.1 hA.2.2.1 hA.2.2.2).1 hA.1 |>.2 hC.1
  have hdisjBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro w hB hC
    simp only [B, C, T, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hB hC
    exact (c4_free_triangle_ext_unique H hc4 hxy hyz hzx hB.2.1 hB.2.2.1 hB.2.2.2).2 hB.1 hC.1
  have hABC3 : (A ∪ B ∪ C).card = 3 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩),
      Finset.card_union_of_disjoint hdisjAB, hA1, hB1, hC1]
  rw [← card_neighborFinset_eq_degree, ← hABC3]
  refine Finset.card_bij (fun u _ => match u with | none => x | some w => w.1) ?_ ?_ ?_
  · intro u hu
    rw [mem_neighborFinset] at hu
    cases u with
    | none => exact absurd hu id
    | some w =>
      dsimp only
      simp only [A, B, C, T, Finset.mem_union, Finset.mem_sdiff, mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases hu with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h1, w.2.1, w.2.2.1, w.2.2.2⟩)
      · exact Or.inl (Or.inr ⟨h2, w.2.1, w.2.2.1, w.2.2.2⟩)
      · exact Or.inr ⟨h3, w.2.1, w.2.2.1, w.2.2.2⟩
  · intro u₁ hu₁ u₂ hu₂ h
    rw [mem_neighborFinset] at hu₁ hu₂
    cases u₁ <;> cases u₂
    · rfl
    · exact absurd hu₁ id
    · exact absurd hu₂ id
    · exact congrArg some (Subtype.ext h)
  · intro w hw
    simp only [A, B, C, T, Finset.mem_union, Finset.mem_sdiff, mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    have hwT : w ≠ x ∧ w ≠ y ∧ w ≠ z := by
      rcases hw with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
    have hadj : H.Adj x w ∨ H.Adj y w ∨ H.Adj z w := by
      rcases hw with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    exact ⟨some ⟨w, hwT⟩, (mem_neighborFinset (contractTriangle H x y z) none (some ⟨w, hwT⟩)).mpr hadj, rfl⟩

/-- **External Vertex Degree Preservation (`deg_{H/T}(some w) = deg_H(w)`, Zero `sorry`s):**
In a `C_4`-free graph `H`, contracting a triangle `{x, y, z}` preserves the exact degree
of EVERY vertex `w ∉ {x, y, z}`! -/
theorem contractTriangle_degree_some (H : SimpleGraph V) [DecidableRel H.Adj]
    (hc4 : ¬ HasCycleOfLength H 4)
    {x y z : V} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (w : {w : V // w ≠ x ∧ w ≠ y ∧ w ≠ z}) :
    (contractTriangle H x y z).degree (some w) = H.degree w.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have huniq := c4_free_triangle_ext_unique H hc4 hxy hyz hzx w.2.1 w.2.2.1 w.2.2.2
  -- Map neighbors of `some w` in H/T to neighbors of `w.1` in H:
  -- `some u ↦ u.1`, and `none ↦` the unique neighbor of `w.1` in `{x, y, z}`!
  let f : ContractTriV x y z → V := fun u =>
    match u with
    | some v => v.1
    | none => if H.Adj x w.1 then x else if H.Adj y w.1 then y else z
  refine Finset.card_bij (fun u _ => f u) ?_ ?_ ?_
  · intro u hu
    rw [mem_neighborFinset] at hu ⊢
    cases u with
    | some v => exact hu
    | none =>
      dsimp only [f]
      split_ifs with hx hy
      · exact hx.symm
      · exact hy.symm
      · rcases hu with h1 | h2 | h3
        · exact absurd h1 hx
        · exact absurd h2 hy
        · exact h3.symm
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_neighborFinset] at hu₁ hu₂
    cases u₁ with
    | some v₁ =>
      cases u₂ with
      | some v₂ => exact congrArg some (Subtype.ext heq)
      | none =>
        exfalso
        dsimp only [f] at heq
        split_ifs at heq with hx hy
        · exact v₁.2.1 heq
        · exact v₁.2.2.1 heq
        · exact v₁.2.2.2 heq
    | none =>
      cases u₂ with
      | some v₂ =>
        exfalso
        dsimp only [f] at heq
        split_ifs at heq with hx hy
        · exact v₂.2.1 heq.symm
        · exact v₂.2.2.1 heq.symm
        · exact v₂.2.2.2 heq.symm
      | none => rfl
  · intro v hv
    rw [mem_neighborFinset] at hv
    by_cases hvT : v ≠ x ∧ v ≠ y ∧ v ≠ z
    · exact ⟨some ⟨v, hvT⟩, (mem_neighborFinset (contractTriangle H x y z) (some w) (some ⟨v, hvT⟩)).mpr hv, rfl⟩
    · have hv_in : v = x ∨ v = y ∨ v = z := by
        by_contra hno; push Not at hno; exact hvT hno
      have hnone : none ∈ (contractTriangle H x y z).neighborFinset (some w) := by
        rw [mem_neighborFinset]
        rcases hv_in with rfl | rfl | rfl
        · exact Or.inl hv.symm
        · exact Or.inr (Or.inl hv.symm)
        · exact Or.inr (Or.inr hv.symm)
      refine ⟨none, hnone, ?_⟩
      dsimp only [f]
      rcases hv_in with rfl | rfl | rfl
      · simp [hv.symm]
      · have hnx : ¬ H.Adj x w.1 := fun hx => (huniq.1 hx).1 hv.symm
        simp [hnx, hv.symm]
      · have hnx : ¬ H.Adj x w.1 := fun hx => (huniq.1 hx).2 hv.symm
        have hny : ¬ H.Adj y w.1 := fun hy => huniq.2 hy hv.symm
        simp [hnx, hny]

/-- **Cubic & Minimum-Degree Preservation under Triangle Contraction (Zero `sorry`s):** -/
theorem contractTriangle_minDegree_three (H : SimpleGraph V) [DecidableRel H.Adj]
    (hc4 : ¬ HasCycleOfLength H 4) (hdeg : MinDegreeAtLeast H 3)
    {x y z : V} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (hdx : H.degree x = 3) (hdy : H.degree y = 3) (hdz : H.degree z = 3) :
    MinDegreeAtLeast (contractTriangle H x y z) 3 := by
  intro u
  cases u with
  | none =>
    rw [contractTriangle_degree_none H hc4 hxy hyz hzx hdx hdy hdz]
  | some w =>
    rw [contractTriangle_degree_some H hc4 hxy hyz hzx w]
    exact hdeg w.1

/-- Helper: lift any walk in `contractTriangle H x y z` that avoids `none` to a walk in `H`
with identical length and mapped support. -/
private theorem lift_walk_avoiding_none {H : SimpleGraph V} {x y z : V}
    {a b : {w : V // w ≠ x ∧ w ≠ y ∧ w ≠ z}}
    (q : (contractTriangle H x y z).Walk (some a) (some b))
    (hno : none ∉ q.support) :
    ∃ q' : H.Walk a.1 b.1,
      q'.length = q.length ∧
      q'.support.map (fun v => (some v : Option V)) =
        q.support.map (Option.map Subtype.val) := by
  generalize hu : (some a : ContractTriV x y z) = u at q hno
  generalize hv : (some b : ContractTriV x y z) = v at q hno
  induction q generalizing a b with
  | nil =>
    cases hu
    cases hv
    exact ⟨.nil, rfl, rfl⟩
  | @cons u m c hadj rest ih =>
    subst hu
    cases m with
    | none =>
      exfalso
      exact hno (by simp [Walk.support_cons])
    | some m' =>
      have hno' : none ∉ rest.support := fun h => hno (by simp [Walk.support_cons, h])
      obtain ⟨q', hlen', hsupp'⟩ := ih rfl hv hno'
      have hadj' : H.Adj a.1 m'.1 := hadj
      refine ⟨Walk.cons hadj' q', ?_, ?_⟩
      · simp [Walk.length_cons, hlen']
      · simp [Walk.support_cons, hsupp']

/-- **Exact Cycle Lifting (Avoiding `v_T`, Zero `sorry`s):**
Any cycle of length `L` in `contractTriangle H x y z` that does NOT pass through `none`
lifts directly to a simple cycle of exact length `L` in `H`. -/
theorem hasCycleOfLength_of_contractTriangle_avoiding_none {H : SimpleGraph V} {x y z : V}
    {u : ContractTriV x y z} {p : (contractTriangle H x y z).Walk u u}
    (hp : p.IsCycle) (hno : none ∉ p.support) :
    HasCycleOfLength H p.length := by
  cases u with
  | none =>
    exact absurd (Walk.start_mem_support p) hno
  | some a =>
    obtain ⟨q', hlen', hsupp'⟩ := lift_walk_avoiding_none p hno
    have hnd_tail : q'.support.tail.Nodup := by
      have hmap_nd : (q'.support.tail.map (fun v => (some v : Option V))).Nodup := by
        have h1 : q'.support.tail.map (fun v => (some v : Option V)) =
            p.support.tail.map (Option.map Subtype.val) := by
          rw [List.map_tail, List.map_tail, hsupp']
        rw [h1]
        apply hp.support_nodup.map_on
        intro u₁ hu₁ u₂ hu₂ heq
        cases u₁ with
        | none => exact absurd (List.mem_of_mem_tail hu₁) hno
        | some v₁ =>
          cases u₂ with
          | none => exact absurd (List.mem_of_mem_tail hu₂) hno
          | some v₂ =>
            simp only [Option.map_some, Option.some.injEq] at heq
            exact congrArg some (Subtype.ext heq)
      exact List.Nodup.of_map _ hmap_nd
    have h3 : 3 ≤ q'.length := by rw [hlen']; exact hp.three_le_length
    -- A closed walk of length ≥ 3 with `q'.support.tail.Nodup` is a `Walk.IsCycle`!
    have hq_cyc : q'.IsCycle := by
      cases q' with
      | nil => simp at h3
      | @cons _ b _ hab r =>
        have hr_path : r.IsPath := by
          rw [Walk.isPath_def]
          simpa [Walk.support_cons] using hnd_tail
        have hnotmem : s(a.1, b) ∉ r.edges := by
          intro hmem
          cases r with
          | nil => simp at hmem
          | @cons _ c _ hbc r' =>
            simp only [Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | hmem'
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact H.loopless.irrefl a.1 (h1 ▸ hab)
              · cases r' with
                | nil => simp at h3
                | cons hcd r'' =>
                  have hnd_r := hr_path.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd_r
                  exact hnd_r.2.1 (h1 ▸ Walk.end_mem_support r'')
            · have hb_in : b ∈ r'.support := Walk.snd_mem_support_of_mem_edges r' hmem'
              have hnd_r := hr_path.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hnd_r
              exact hnd_r.1 hb_in
        exact ⟨⟨⟨List.nodup_cons.mpr ⟨hnotmem, hr_path.edges_nodup⟩⟩, by intro h; cases h⟩,
          hr_path.support_nodup⟩
    exact ⟨a.1, q', hq_cyc, hlen'⟩

omit [Fintype V] [DecidableEq V] in
/-- Helper: given a simple path `q : H.Walk a b` disjoint from `{t₁, t₂, t₃}` (a triangle in `H`)
with `H.Adj t₁ a`, `H.Adj b t₂`, `a ≠ b`, and `q.length ≥ 1`, produces BOTH a cycle of length
`q.length + 3` (`t₁ - a - ... - b - t₂ - t₁`) AND a cycle of length `q.length + 4`
(`t₁ - a - ... - b - t₂ - t₃ - t₁`)! -/
private theorem two_lifted_cycles_of_triangle_path {H : SimpleGraph V}
    {t₁ t₂ t₃ a b : V}
    (ht12 : H.Adj t₁ t₂) (ht23 : H.Adj t₂ t₃) (ht31 : H.Adj t₃ t₁)
    (ht1a : H.Adj t₁ a) (hbt2 : H.Adj b t₂)
    (q : H.Walk a b) (hq : q.IsPath) (hq1 : 1 ≤ q.length)
    (hnt1 : t₁ ∉ q.support) (hnt2 : t₂ ∉ q.support) (hnt3 : t₃ ∉ q.support) :
    HasCycleOfLength H (q.length + 3) ∧ HasCycleOfLength H (q.length + 4) := by
  have ht12_ne : t₁ ≠ t₂ := ht12.ne
  have ht23_ne : t₂ ≠ t₃ := ht23.ne
  have ht31_ne : t₃ ≠ t₁ := ht31.ne
  -- Cycle 1 (length q.length + 3): t₁ - a - ... - b - t₂ - t₁
  have hc1 : HasCycleOfLength H (q.length + 3) := by
    let r : H.Walk t₁ t₂ := Walk.cons ht1a (q.concat hbt2)
    have hr_supp : r.support = t₁ :: (q.support ++ [t₂]) := by
      simp [r, Walk.support_cons, Walk.support_concat]
    have hr_path : r.IsPath := by
      rw [Walk.isPath_def, hr_supp, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp [hnt1, ht12_ne]
      · exact List.nodup_append.mpr ⟨hq.support_nodup, List.nodup_singleton t₂,
          fun w hw z hz heq => by rw [List.mem_singleton] at hz; subst hz; exact hnt2 (heq ▸ hw)⟩
    have hnotmem : s(t₂, t₁) ∉ r.edges := by
      intro hm
      simp only [r, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false, Sym2.eq_iff] at hm
      rcases hm with (⟨h1, _⟩ | ⟨h1, _⟩) | (hmq | (⟨h1, _⟩ | ⟨_, h2⟩))
      · exact ht12_ne.symm h1
      · exact hnt2 (h1 ▸ Walk.start_mem_support q)
      · exact hnt1 (Walk.snd_mem_support_of_mem_edges q hmq)
      · exact hnt2 (h1 ▸ Walk.end_mem_support q)
      · exact hnt1 (h2 ▸ Walk.end_mem_support q)
    refine ⟨t₂, Walk.cons ht12.symm r, ⟨⟨⟨List.nodup_cons.mpr ⟨hnotmem, hr_path.edges_nodup⟩⟩,
      by intro h; cases h⟩, hr_path.support_nodup⟩, ?_⟩
    simp [r, Walk.length_concat]
  -- Cycle 2 (length q.length + 4): t₁ - a - ... - b - t₂ - t₃ - t₁
  have hc2 : HasCycleOfLength H (q.length + 4) := by
    let r : H.Walk t₁ t₃ := (Walk.cons ht1a (q.concat hbt2)).concat ht23
    have hr_supp : r.support = t₁ :: (q.support ++ [t₂, t₃]) := by
      simp [r, Walk.support_cons, Walk.support_concat, List.append_assoc]
    have hr_path : r.IsPath := by
      rw [Walk.isPath_def, hr_supp, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp [hnt1, ht12_ne, ht31_ne.symm]
      · refine List.nodup_append.mpr ⟨hq.support_nodup, ?_, fun w hw z hz heq => ?_⟩
        · simp [ht23_ne]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hnt2 (heq ▸ hw)
          · exact hnt3 (heq ▸ hw)
    have hnotmem : s(t₃, t₁) ∉ r.edges := by
      intro hm
      simp only [r, Walk.edges_concat, Walk.edges_cons, List.concat_eq_append,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at hm
      rcases hm with ((⟨h1, _⟩ | ⟨h1, _⟩) | (hmq | (⟨h1, _⟩ | ⟨_, h2⟩))) | (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact ht31_ne h1
      · exact hnt3 (h1 ▸ Walk.start_mem_support q)
      · exact hnt1 (Walk.snd_mem_support_of_mem_edges q hmq)
      · exact hnt3 (h1 ▸ Walk.end_mem_support q)
      · exact hnt1 (h2 ▸ Walk.end_mem_support q)
      · exact ht23_ne.symm h1
      · exact ht12_ne h2
    refine ⟨t₃, Walk.cons ht31 r, ⟨⟨⟨List.nodup_cons.mpr ⟨hnotmem, hr_path.edges_nodup⟩⟩,
      by intro h; cases h⟩, hr_path.support_nodup⟩, ?_⟩
    simp [r, Walk.length_concat]
  exact ⟨hc1, hc2⟩

/-- **Exact Cycle Lifting (Passing Through `v_T`, Zero `sorry`s):**
In a `C_4`-free graph `H` where a triangle `T = {x, y, z}` has `deg x = deg y = deg z = 3`,
ANY cycle of length `L` in `contractTriangle H x y z` that passes through `none` lifts to
**BOTH** a simple cycle of length `L + 1` AND a simple cycle of length `L + 2` in `H`! -/
theorem hasCycleOfLength_of_contractTriangle_through_none (H : SimpleGraph V) [DecidableRel H.Adj]
    (hc4 : ¬ HasCycleOfLength H 4)
    {x y z : V} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (hdx : H.degree x = 3) (hdy : H.degree y = 3) (hdz : H.degree z = 3)
    {p : (contractTriangle H x y z).Walk none none} (hp : p.IsCycle) :
    HasCycleOfLength H (p.length + 1) ∧ HasCycleOfLength H (p.length + 2) := by
  have h3 : 3 ≤ p.length := hp.three_le_length
  -- Peel first step `none -> some a`
  cases p with
  | nil => simp at h3
  | @cons _ u₁ _ h01 rest =>
    cases u₁ with
    | none => exact absurd h01 id
    | some a =>
      have hrest_path : rest.IsPath := by
        rw [Walk.isPath_def]
        simpa [Walk.support_cons] using hp.support_nodup
      -- Peel last step `some b -> none` by reversing `rest`
      have hrev_path : rest.reverse.IsPath := hrest_path.reverse
      cases hrr : rest.reverse with
      | @cons _ u₂ _ hlast revq =>
        cases u₂ with
        | none => exact absurd hlast id
        | some b =>
          let q := revq.reverse
          have hq_path : q.IsPath := by
            have h1 : revq.IsPath := by
              rw [Walk.isPath_def]
              have hnd := hrev_path.support_nodup
              rw [hrr, Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.2
            exact h1.reverse
          have hq_no_none : none ∉ q.support := by
            have hnd := hrev_path.support_nodup
            rw [hrr, Walk.support_cons, List.nodup_cons] at hnd
            intro hm
            rw [Walk.support_reverse, List.mem_reverse] at hm
            exact hnd.1 hm
          have hq_len : q.length + 2 = (Walk.cons h01 rest).length := by
            have h1 : rest.length = revq.length + 1 := by
              rw [← Walk.length_reverse, hrr]; simp
            have h2 : q.length = revq.length := Walk.length_reverse revq
            simp [h1, h2]
          have hq_ge1 : 1 ≤ q.length := by omega
          obtain ⟨q', hq'_len, hq'_supp⟩ := lift_walk_avoiding_none q hq_no_none
          have hq'_path : q'.IsPath := by
            rw [Walk.isPath_def]
            have hmap_nd : (q'.support.map (fun v => (some v : Option V))).Nodup := by
              rw [hq'_supp]
              apply hq_path.support_nodup.map_on
              intro s₁ hs₁ s₂ hs₂ heq
              cases s₁ with
              | none => exact absurd hs₁ hq_no_none
              | some v₁ =>
                cases s₂ with
                | none => exact absurd hs₂ hq_no_none
                | some v₂ =>
                  simp only [Option.map_some, Option.some.injEq] at heq
                  exact congrArg some (Subtype.ext heq)
            exact List.Nodup.of_map _ hmap_nd
          have hq'_not_T : x ∉ q'.support ∧ y ∉ q'.support ∧ z ∉ q'.support := by
            have hall : ∀ v ∈ q'.support, v ≠ x ∧ v ≠ y ∧ v ≠ z := by
              intro v hv
              have hm : (some v : Option V) ∈ q'.support.map (fun w => (some w : Option V)) :=
                List.mem_map.mpr ⟨v, hv, rfl⟩
              rw [hq'_supp, List.mem_map] at hm
              rcases hm with ⟨s, _, hs⟩
              cases s with
              | none => simp at hs
              | some w => simp only [Option.map_some, Option.some.injEq] at hs; exact hs ▸ w.2
            exact ⟨fun h => (hall x h).1 rfl, fun h => (hall y h).2.1 rfl, fun h => (hall z h).2.2 rfl⟩
          -- `a.1 ≠ b.1` since `q'.IsPath` and `q'.length ≥ 1`
          have hpath_ne : ∀ {u v : V} (w : H.Walk u v), w.IsPath → 1 ≤ w.length → u ≠ v := by
            intro u v w hw hlen hEq
            cases w with
            | nil => simp at hlen
            | cons hadj r' =>
              have hnd := hw.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (hEq ▸ Walk.end_mem_support r')
          have hab_ne : a.1 ≠ b.1 := hpath_ne q' hq'_path (by omega)
          -- Each of x, y, z has ONLY ONE external neighbor outside T (since deg = 3!),
          -- so `a.1` and `b.1` MUST attach to TWO DISTINCT vertices of {x, y, z}!
          have _ := hc4
          have h_no_same_x : ¬ (H.Adj x a.1 ∧ H.Adj x b.1) := by
            rintro ⟨hxa, hxb⟩
            have hsub : ({y, z, a.1, b.1} : Finset V) ⊆ H.neighborFinset x := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [mem_neighborFinset]
              rcases hw with rfl | rfl | rfl | rfl; exact hxy; exact hzx.symm; exact hxa; exact hxb
            have hc4_set : ({y, z, a.1, b.1} : Finset V).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hab_ne]
              · simp [a.2.2.2.symm, b.2.2.2.symm]
              · simp [hyz.ne, a.2.2.1.symm, b.2.2.1.symm]
            have hle := Finset.card_le_card hsub
            rw [card_neighborFinset_eq_degree, hdx, hc4_set] at hle; omega
          have h_no_same_y : ¬ (H.Adj y a.1 ∧ H.Adj y b.1) := by
            rintro ⟨hya, hyb⟩
            have hsub : ({x, z, a.1, b.1} : Finset V) ⊆ H.neighborFinset y := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [mem_neighborFinset]
              rcases hw with rfl | rfl | rfl | rfl; exact hxy.symm; exact hyz; exact hya; exact hyb
            have hc4_set : ({x, z, a.1, b.1} : Finset V).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hab_ne]
              · simp [a.2.2.2.symm, b.2.2.2.symm]
              · simp [hzx.ne.symm, a.2.1.symm, b.2.1.symm]
            have hle := Finset.card_le_card hsub
            rw [card_neighborFinset_eq_degree, hdy, hc4_set] at hle; omega
          have h_no_same_z : ¬ (H.Adj z a.1 ∧ H.Adj z b.1) := by
            rintro ⟨hza, hzb⟩
            have hsub : ({x, y, a.1, b.1} : Finset V) ⊆ H.neighborFinset z := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rw [mem_neighborFinset]
              rcases hw with rfl | rfl | rfl | rfl; exact hzx; exact hyz.symm; exact hza; exact hzb
            have hc4_set : ({x, y, a.1, b.1} : Finset V).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hab_ne]
              · simp [a.2.2.1.symm, b.2.2.1.symm]
              · simp [hxy.ne, a.2.1.symm, b.2.1.symm]
            have hle := Finset.card_le_card hsub
            rw [card_neighborFinset_eq_degree, hdz, hc4_set] at hle; omega
          have hlen1 : q'.length + 3 = (Walk.cons h01 rest).length + 1 := by omega
          have hlen2 : q'.length + 4 = (Walk.cons h01 rest).length + 2 := by omega
          rw [← hlen1, ← hlen2]
          rcases h01 with hxa | hya | hza <;> rcases hlast with hxb | hyb | hzb
          · exact absurd ⟨hxa, hxb⟩ h_no_same_x
          · exact two_lifted_cycles_of_triangle_path hxy hyz hzx hxa hyb.symm q' hq'_path (by omega)
              hq'_not_T.1 hq'_not_T.2.1 hq'_not_T.2.2
          · exact two_lifted_cycles_of_triangle_path hzx.symm hyz.symm hxy.symm hxa hzb.symm q' hq'_path (by omega)
              hq'_not_T.1 hq'_not_T.2.2 hq'_not_T.2.1
          · exact two_lifted_cycles_of_triangle_path hxy.symm hzx.symm hyz.symm hya hxb.symm q' hq'_path (by omega)
              hq'_not_T.2.1 hq'_not_T.1 hq'_not_T.2.2
          · exact absurd ⟨hya, hyb⟩ h_no_same_y
          · exact two_lifted_cycles_of_triangle_path hyz hzx hxy hya hzb.symm q' hq'_path (by omega)
              hq'_not_T.2.1 hq'_not_T.2.2 hq'_not_T.1
          · exact two_lifted_cycles_of_triangle_path hzx hxy hyz hza hxb.symm q' hq'_path (by omega)
              hq'_not_T.2.2 hq'_not_T.1 hq'_not_T.2.1
          · exact two_lifted_cycles_of_triangle_path hyz.symm hxy.symm hzx.symm hza hyb.symm q' hq'_path (by omega)
              hq'_not_T.2.2 hq'_not_T.2.1 hq'_not_T.1
          · exact absurd ⟨hza, hzb⟩ h_no_same_z

/-- **Unified Triangle-Contraction Cycle-Lifting Theorem (Zero `sorry`s):**
Every cycle of length `L` in `contractTriangle H x y z` (for a degree-3 triangle in a `C_4`-free
graph `H`) lifts to either a cycle of length `L` in `H` (when avoiding `v_T`) or BOTH cycles
of lengths `L + 1` and `L + 2` in `H` (when passing through `v_T`). -/
theorem hasCycleOfLength_lift_of_contractTriangle (H : SimpleGraph V) [DecidableRel H.Adj]
    (hc4 : ¬ HasCycleOfLength H 4)
    {x y z : V} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (hdx : H.degree x = 3) (hdy : H.degree y = 3) (hdz : H.degree z = 3)
    {L : ℕ} (hcyc : HasCycleOfLength (contractTriangle H x y z) L) :
    HasCycleOfLength H L ∨ (HasCycleOfLength H (L + 1) ∧ HasCycleOfLength H (L + 2)) := by
  rcases hcyc with ⟨u, p, hp, rfl⟩
  by_cases hmem : none ∈ p.support
  · right
    let q : (contractTriangle H x y z).Walk none none := p.rotate none hmem
    have hrot_cyc : q.IsCycle := hp.rotate hmem
    have hrot_len : q.length = p.length := by rw [Walk.length_rotate]
    have hres := hasCycleOfLength_of_contractTriangle_through_none H hc4 hxy hyz hzx hdx hdy hdz hrot_cyc
    rwa [hrot_len] at hres
  · left
    exact hasCycleOfLength_of_contractTriangle_avoiding_none hp hmem

/-- **Contracted-Triangle Power-of-Two Obstruction (Zero `sorry`s):**
If `H` has no `2^k`-cycle (`k ≥ 2`) and contains a degree-3 triangle `T = {x, y, z}`, then in
`contractTriangle H x y z`, NO cycle passing through `v_T` can have length `2^k - 1` or `2^k - 2`
(in particular `v_T` cannot lie in any `C_3`, `C_6`, `C_7`, `C_{14}`, `C_{15}`, ...). -/
theorem contractTriangle_no_pred_pow2_through_none (H : SimpleGraph V) [DecidableRel H.Adj]
    (hno : ¬ HasPowerOfTwoCycle H)
    {x y z : V} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (hdx : H.degree x = 3) (hdy : H.degree y = 3) (hdz : H.degree z = 3)
    {p : (contractTriangle H x y z).Walk none none} (hp : p.IsCycle) :
    ∀ k : ℕ, 2 ≤ k → p.length ≠ 2 ^ k - 1 ∧ p.length ≠ 2 ^ k - 2 := by
  have hc4 : ¬ HasCycleOfLength H 4 := fun h => hno (hasPowerOfTwoCycle_of_c4 h)
  obtain ⟨hl1, hl2⟩ :=
    hasCycleOfLength_of_contractTriangle_through_none H hc4 hxy hyz hzx hdx hdy hdz hp
  intro k hk
  have hge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : p.length + 1 = 2 ^ k := by omega
    exact hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h1 ▸ hl1⟩
  · have h2 : p.length + 2 = 2 ^ k := by omega
    exact hno ⟨2 ^ k, ⟨k, rfl, hk⟩, h2 ▸ hl2⟩

end TriangleContraction

/-!
## Unconditional `|V| ≤ 12` Erdős #64 Theorem (Zero `sorry`s)

Combines:
1. **Cubic triangle-free `|V| = 12`** (`has_c8_cubic_triFree_card12`): 10-vertex `B_2(v₀)` + `{w₁, w₂}`
   directly forces an explicit `C_8` in both `w₁ ~ w₂` and `w₁ ≁ w₂`.
2. **Cubic triangle-containing `|V| = 12`** (`no_contracted_cubic_card10` + `contractTriangle`):
   contracting a degree-3 triangle produces a 10-vertex cubic graph `K = H / T` whose `K - {v_T}` is
   `C_4`-free, which is forced to contain a `C_3`, `C_6`, or `C_7` through `v_T` — contradicting
   `contractTriangle_no_pred_pow2_through_none`!
3. **Non-cubic `|V| = 12`** (`has_c8_card12_m2s0`, `has_c8_card12_m2s1`, `has_c8_card12_m1s2`):
   around any vertex `v₀` with `deg(v₀) ≥ 4`, edge-minimality and `C_4`-freeness force
   `2 * |M| + 3 * |S| ≤ 11`, leaving only `(m, s) ∈ {(2, 0), (2, 1), (1, 2)}`, each yielding `C_8`.
-/

section CardTwelve

variable [Fintype V] [DecidableEq V]

private theorem nodup_of_toFinset_eq_univ {L : List V}
    (hcard : Fintype.card V = L.length) (huniv : L.toFinset = Finset.univ) : L.Nodup := by
  have hc : L.dedup.length = L.length := by
    have := List.toFinset_card_of_nodup (List.nodup_dedup L)
    rw [List.toFinset_dedup, huniv, Finset.card_univ, hcard] at this
    exact this.symm
  exact List.dedup_eq_self.mp ((List.dedup_sublist L).eq_of_length hc)

private theorem nodup_map12 {L : List V} (hnd : L.Nodup) (hL : L.length = 12)
    (idxs : List (Fin 12)) (hidx : idxs.Nodup) :
    (idxs.map fun i => L[i.1]'(by rw [hL]; exact i.2)).Nodup :=
  hidx.map fun i j h => Fin.ext (by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨i.1, by rw [hL]; exact i.2⟩ : Fin L.length) = ⟨j.1, by rw [hL]; exact j.2⟩ := hinj h
    exact Fin.mk.inj hfin)

private theorem ne12 {L : List V} (hnd : L.Nodup) (hL : L.length = 12)
    (i j : Fin 12) (hij : i ≠ j) :
    L[i.1]'(by rw [hL]; exact i.2) ≠ L[j.1]'(by rw [hL]; exact j.2) := fun h => by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hfin : (⟨i.1, by rw [hL]; exact i.2⟩ : Fin L.length) = ⟨j.1, by rw [hL]; exact j.2⟩ := hinj h
  exact hij (Fin.ext (Fin.mk.inj hfin))

private theorem nodup_map10 {W : Type*} {L : List W} (hnd : L.Nodup) (hL : L.length = 10)
    (idxs : List (Fin 10)) (hidx : idxs.Nodup) :
    (idxs.map fun i => L[i.1]'(by rw [hL]; exact i.2)).Nodup :=
  hidx.map fun i j h => Fin.ext (by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨i.1, by rw [hL]; exact i.2⟩ : Fin L.length) = ⟨j.1, by rw [hL]; exact j.2⟩ := hinj h
    exact Fin.mk.inj hfin)

private theorem ne10 {W : Type*} {L : List W} (hnd : L.Nodup) (hL : L.length = 10)
    (i j : Fin 10) (hij : i ≠ j) :
    L[i.1]'(by rw [hL]; exact i.2) ≠ L[j.1]'(by rw [hL]; exact j.2) := fun h => by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hfin : (⟨i.1, by rw [hL]; exact i.2⟩ : Fin L.length) = ⟨j.1, by rw [hL]; exact j.2⟩ := hinj h
  exact hij (Fin.ext (Fin.mk.inj hfin))

private theorem exists_cycle_three_through {W : Type*} {K : SimpleGraph W}
    {v₀ v₁ v₂ : W} (h01 : K.Adj v₀ v₁) (h12 : K.Adj v₁ v₂) (h20 : K.Adj v₂ v₀) :
    ∃ p : K.Walk v₀ v₀, p.IsCycle ∧ p.length = 3 := by
  let q : K.Walk v₁ v₀ := .cons h12 (.cons h20 .nil)
  have h01_ne : v₀ ≠ v₁ := h01.ne
  have h12_ne : v₁ ≠ v₂ := h12.ne
  have h20_ne : v₂ ≠ v₀ := h20.ne
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    simp [q, h12_ne, h01_ne.symm, h20_ne]
  have hnotmem : s(v₀, v₁) ∉ q.edges := by
    intro hmem
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff] at hmem
    rcases hmem with (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> simp_all
  exact ⟨.cons h01 q, ⟨⟨⟨List.nodup_cons.mpr ⟨hnotmem, hq_path.edges_nodup⟩⟩,
    fun h => by cases h⟩, hq_path.support_nodup⟩, rfl⟩

private theorem exists_cycle_six_through {W : Type*} {K : SimpleGraph W}
    {v₀ v₁ v₂ v₃ v₄ v₅ : W}
    (h01 : K.Adj v₀ v₁) (h12 : K.Adj v₁ v₂) (h23 : K.Adj v₂ v₃)
    (h34 : K.Adj v₃ v₄) (h45 : K.Adj v₄ v₅) (h50 : K.Adj v₅ v₀)
    (hnd : ([v₀, v₁, v₂, v₃, v₄, v₅] : List W).Nodup) :
    ∃ p : K.Walk v₀ v₀, p.IsCycle ∧ p.length = 6 := by
  let q : K.Walk v₁ v₀ :=
    .cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h50 .nil))))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    have hperm : q.support.Perm [v₀, v₁, v₂, v₃, v₄, v₅] := by
      change [v₁, v₂, v₃, v₄, v₅, v₀].Perm [v₀, v₁, v₂, v₃, v₄, v₅]
      exact List.perm_append_singleton v₀ [v₁, v₂, v₃, v₄, v₅]
    exact hperm.nodup_iff.mpr hnd
  have hnotmem : s(v₀, v₁) ∉ q.edges := by
    have h0 : v₀ ∉ ([v₁, v₂, v₃, v₄, v₅] : List W) := (List.nodup_cons.mp hnd).1
    have h1 : v₁ ∉ ([v₂, v₃, v₄, v₅] : List W) :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    intro hmem
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0 h1
    rcases hmem with (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩) |
      (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩)
    all_goals simp_all
  exact ⟨.cons h01 q, ⟨⟨⟨List.nodup_cons.mpr ⟨hnotmem, hq_path.edges_nodup⟩⟩,
    fun h => by cases h⟩, hq_path.support_nodup⟩, rfl⟩

private theorem exists_cycle_seven_through {W : Type*} {K : SimpleGraph W}
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : W}
    (h01 : K.Adj v₀ v₁) (h12 : K.Adj v₁ v₂) (h23 : K.Adj v₂ v₃)
    (h34 : K.Adj v₃ v₄) (h45 : K.Adj v₄ v₅) (h56 : K.Adj v₅ v₆) (h60 : K.Adj v₆ v₀)
    (hnd : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆] : List W).Nodup) :
    ∃ p : K.Walk v₀ v₀, p.IsCycle ∧ p.length = 7 := by
  let q : K.Walk v₁ v₀ :=
    .cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.cons h60 .nil)))))
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    have hperm : q.support.Perm [v₀, v₁, v₂, v₃, v₄, v₅, v₆] := by
      change [v₁, v₂, v₃, v₄, v₅, v₆, v₀].Perm [v₀, v₁, v₂, v₃, v₄, v₅, v₆]
      exact List.perm_append_singleton v₀ [v₁, v₂, v₃, v₄, v₅, v₆]
    exact hperm.nodup_iff.mpr hnd
  have hnotmem : s(v₀, v₁) ∉ q.edges := by
    have h0 : v₀ ∉ ([v₁, v₂, v₃, v₄, v₅, v₆] : List W) := (List.nodup_cons.mp hnd).1
    have h1 : v₁ ∉ ([v₂, v₃, v₄, v₅, v₆] : List W) :=
      (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    intro hmem
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0 h1
    rcases hmem with (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩) |
      (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩) |
      (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩)
    all_goals simp_all
  exact ⟨.cons h01 q, ⟨⟨⟨List.nodup_cons.mpr ⟨hnotmem, hq_path.edges_nodup⟩⟩,
    fun h => by cases h⟩, hq_path.support_nodup⟩, rfl⟩

private theorem exists_c4_avoiding {W : Type*} {K : SimpleGraph W} {r a b c d : W}
    (hab : K.Adj a b) (hbc : K.Adj b c) (hcd : K.Adj c d) (hda : K.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d)
    (har : a ≠ r) (hbr : b ≠ r) (hcr : c ≠ r) (hdr : d ≠ r) :
    ∃ p : K.Walk a a, p.IsCycle ∧ p.length = 4 ∧ r ∉ p.support := by
  let q : K.Walk b a := .cons hbc (.cons hcd (.cons hda .nil))
  have hnd : ([a, b, c, d] : List W).Nodup := by
    simp [hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    have hperm : q.support.Perm [a, b, c, d] := by
      change [b, c, d, a].Perm [a, b, c, d]
      exact List.perm_append_singleton a [b, c, d]
    exact hperm.nodup_iff.mpr hnd
  have hnotmem : s(a, b) ∉ q.edges := by
    have hab_ne : a ≠ b := hab.ne
    have hbc_ne : b ≠ c := hbc.ne
    have hcd_ne : c ≠ d := hcd.ne
    have hda_ne : d ≠ a := hda.ne
    intro hmem
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff] at hmem
    rcases hmem with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      simp_all
  refine ⟨.cons hab q, ⟨⟨⟨List.nodup_cons.mpr ⟨hnotmem, hq_path.edges_nodup⟩⟩,
    fun h => by cases h⟩, hq_path.support_nodup⟩, rfl, ?_⟩
  simp [q, har.symm, hbr.symm, hcr.symm, hdr.symm]

/-- **Helper for `|V| = 12` Cubic Triangle-Free Case (`girth ≥ 5`, Zero `sorry`s):**
Every 3-regular triangle-free `C_4`-free graph on `12` vertices contains an explicit `C_8`. -/
private theorem has_c8_cubic_triFree_card12 (H : SimpleGraph V) [DecidableRel H.Adj]
    (h12 : Fintype.card V = 12) (hreg : ∀ v : V, H.degree v = 3)
    (htri : ∀ a b c : V, H.Adj a b → H.Adj b c → ¬ H.Adj a c)
    (hc4 : ¬ HasCycleOfLength H 4) :
    HasCycleOfLength H 8 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  have hN0_card : (H.neighborFinset v₀).card = 3 := by
    rw [card_neighborFinset_eq_degree, hreg]
  obtain ⟨v₁, v₂, v₃, h12_ne, h13_ne, h23_ne, hN0_eq⟩ := Finset.card_eq_three.mp hN0_card
  have hv01 : H.Adj v₀ v₁ := (mem_neighborFinset H v₀ v₁).mp (by rw [hN0_eq]; simp)
  have hv02 : H.Adj v₀ v₂ := (mem_neighborFinset H v₀ v₂).mp (by rw [hN0_eq]; simp)
  have hv03 : H.Adj v₀ v₃ := (mem_neighborFinset H v₀ v₃).mp (by rw [hN0_eq]; simp)
  -- For each i ∈ {1, 2, 3}, N(vᵢ) \ {v₀} has card 2
  have hex_pair : ∀ u : V, H.Adj v₀ u →
      ∃ a b : V, a ≠ b ∧ H.neighborFinset u = {v₀, a, b} ∧ H.Adj u a ∧ H.Adj u b := by
    intro u hvu
    have hc : (H.neighborFinset u \ {v₀}).card = 2 := by
      have hmem : v₀ ∈ H.neighborFinset u := (mem_neighborFinset H u _).mpr hvu.symm
      rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hmem, Finset.card_singleton,
        card_neighborFinset_eq_degree, hreg]
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ H.neighborFinset u \ {v₀} := by rw [heq]; simp
    have hb : b ∈ H.neighborFinset u \ {v₀} := by rw [heq]; simp
    have hua : H.Adj u a := (mem_neighborFinset H u a).mp (Finset.mem_sdiff.mp ha).1
    have hub : H.Adj u b := (mem_neighborFinset H u b).mp (Finset.mem_sdiff.mp hb).1
    refine ⟨a, b, hab, ?_, hua, hub⟩
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases hw0 : w = v₀
      · exact Or.inl hw0
      · have hws : w ∈ H.neighborFinset u \ {v₀} := Finset.mem_sdiff.mpr ⟨hw, by simp [hw0]⟩
        rw [heq] at hws; simp at hws; exact Or.inr hws
    · rintro (rfl | rfl | rfl)
      · exact (mem_neighborFinset H u _).mpr hvu.symm
      · exact (mem_neighborFinset H u _).mpr hua
      · exact (mem_neighborFinset H u _).mpr hub
  obtain ⟨v₄, v₅, h45_ne, hN1_eq, hv14, hv15⟩ := hex_pair v₁ hv01
  obtain ⟨v₆, v₇, h67_ne, hN2_eq, hv26, hv27⟩ := hex_pair v₂ hv02
  obtain ⟨v₈, v₉, h89_ne, hN3_eq, hv38, hv39⟩ := hex_pair v₃ hv03
  -- All 10 vertices of B_2(v₀) are pairwise distinct (triangle-free & C_4-free)
  have hdisj_L2 : ∀ {i j x y : V}, H.Adj v₀ i → H.Adj v₀ j → i ≠ j →
      H.Adj i x → H.Adj j y → x ≠ v₀ → y ≠ v₀ → x ≠ y := by
    intro i j x y h0i h0j hij hix hjy hx0 _ hxy
    subst hxy
    exact hc4 (hasCycleOfLength_four_of_vertices h0i hix hjy.symm h0j.symm hx0.symm hij)
  have hnot_L1 : ∀ {i j x : V}, H.Adj v₀ i → H.Adj v₀ j → H.Adj i x → x ≠ j := by
    intro i j x h0i h0j hix hxj
    subst hxj
    exact htri _ _ _ h0i hix h0j
  have hB2_nodup : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List V).Nodup := by
    have hv4_ne0 : v₄ ≠ v₀ := fun h => by
      have := hN1_eq; have hcard := card_neighborFinset_eq_degree H v₁
      rw [hreg v₁, hN1_eq, h] at hcard
      have : ({v₀, v₀, v₅} : Finset V).card ≤ 2 := by
        calc ({v₀, v₀, v₅} : Finset V).card = ({v₀, v₅} : Finset V).card := by simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have hv5_ne0 : v₅ ≠ v₀ := fun h => by
      have hcard := card_neighborFinset_eq_degree H v₁
      rw [hreg v₁, hN1_eq, h] at hcard
      have : ({v₀, v₄, v₀} : Finset V).card ≤ 2 := by
        calc ({v₀, v₄, v₀} : Finset V).card = ({v₀, v₄} : Finset V).card := by
              congr 1; ext x; simp [or_comm, or_left_comm]
          _ ≤ 2 := Finset.card_le_two
      omega
    have hv6_ne0 : v₆ ≠ v₀ := fun h => by
      have hcard := card_neighborFinset_eq_degree H v₂
      rw [hreg v₂, hN2_eq, h] at hcard
      have : ({v₀, v₀, v₇} : Finset V).card ≤ 2 := by
        calc ({v₀, v₀, v₇} : Finset V).card = ({v₀, v₇} : Finset V).card := by simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have hv7_ne0 : v₇ ≠ v₀ := fun h => by
      have hcard := card_neighborFinset_eq_degree H v₂
      rw [hreg v₂, hN2_eq, h] at hcard
      have : ({v₀, v₆, v₀} : Finset V).card ≤ 2 := by
        calc ({v₀, v₆, v₀} : Finset V).card = ({v₀, v₆} : Finset V).card := by
              congr 1; ext x; simp [or_comm, or_left_comm]
          _ ≤ 2 := Finset.card_le_two
      omega
    have hv8_ne0 : v₈ ≠ v₀ := fun h => by
      have hcard := card_neighborFinset_eq_degree H v₃
      rw [hreg v₃, hN3_eq, h] at hcard
      have : ({v₀, v₀, v₉} : Finset V).card ≤ 2 := by
        calc ({v₀, v₀, v₉} : Finset V).card = ({v₀, v₉} : Finset V).card := by simp
          _ ≤ 2 := Finset.card_le_two
      omega
    have hv9_ne0 : v₉ ≠ v₀ := fun h => by
      have hcard := card_neighborFinset_eq_degree H v₃
      rw [hreg v₃, hN3_eq, h] at hcard
      have : ({v₀, v₈, v₀} : Finset V).card ≤ 2 := by
        calc ({v₀, v₈, v₀} : Finset V).card = ({v₀, v₈} : Finset V).card := by
              congr 1; ext x; simp [or_comm, or_left_comm]
          _ ≤ 2 := Finset.card_le_two
      omega
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hv01.ne, hv02.ne, hv03.ne, hv4_ne0.symm, hv5_ne0.symm, hv6_ne0.symm,
        hv7_ne0.symm, hv8_ne0.symm, hv9_ne0.symm⟩,
      ⟨h12_ne, h13_ne, hv14.ne, hv15.ne, (hnot_L1 hv02 hv01 hv26).symm,
        (hnot_L1 hv02 hv01 hv27).symm, (hnot_L1 hv03 hv01 hv38).symm,
        (hnot_L1 hv03 hv01 hv39).symm⟩,
      ⟨h23_ne, (hnot_L1 hv01 hv02 hv14).symm, (hnot_L1 hv01 hv02 hv15).symm,
        hv26.ne, hv27.ne, (hnot_L1 hv03 hv02 hv38).symm, (hnot_L1 hv03 hv02 hv39).symm⟩,
      ⟨(hnot_L1 hv01 hv03 hv14).symm, (hnot_L1 hv01 hv03 hv15).symm,
        (hnot_L1 hv02 hv03 hv26).symm, (hnot_L1 hv02 hv03 hv27).symm, hv38.ne, hv39.ne⟩,
      ⟨h45_ne, hdisj_L2 hv01 hv02 h12_ne hv14 hv26 hv4_ne0 hv6_ne0,
        hdisj_L2 hv01 hv02 h12_ne hv14 hv27 hv4_ne0 hv7_ne0,
        hdisj_L2 hv01 hv03 h13_ne hv14 hv38 hv4_ne0 hv8_ne0,
        hdisj_L2 hv01 hv03 h13_ne hv14 hv39 hv4_ne0 hv9_ne0⟩,
      ⟨hdisj_L2 hv01 hv02 h12_ne hv15 hv26 hv5_ne0 hv6_ne0,
        hdisj_L2 hv01 hv02 h12_ne hv15 hv27 hv5_ne0 hv7_ne0,
        hdisj_L2 hv01 hv03 h13_ne hv15 hv38 hv5_ne0 hv8_ne0,
        hdisj_L2 hv01 hv03 h13_ne hv15 hv39 hv5_ne0 hv9_ne0⟩,
      ⟨h67_ne, hdisj_L2 hv02 hv03 h23_ne hv26 hv38 hv6_ne0 hv8_ne0,
        hdisj_L2 hv02 hv03 h23_ne hv26 hv39 hv6_ne0 hv9_ne0⟩,
      ⟨hdisj_L2 hv02 hv03 h23_ne hv27 hv38 hv7_ne0 hv8_ne0,
        hdisj_L2 hv02 hv03 h23_ne hv27 hv39 hv7_ne0 hv9_ne0⟩,
      h89_ne⟩
  -- Remaining 2 vertices outside B_2(v₀): w₁, w₂
  let B2 : Finset V := {v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉}
  have hB2_card : B2.card = 10 := by
    have hEq : B2 = ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List V).toFinset := by
      ext x; simp [B2]
    rw [hEq, List.toFinset_card_of_nodup hB2_nodup]; rfl
  have hout_card : (Finset.univ \ B2).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h12, hB2_card]
  obtain ⟨w₁, w₂, hw12_ne, hout_eq⟩ := Finset.card_eq_two.mp hout_card
  have hw1_notB2 : w₁ ∉ B2 := (Finset.mem_sdiff.mp (by rw [hout_eq]; simp)).2
  have hw2_notB2 : w₂ ∉ B2 := (Finset.mem_sdiff.mp (by rw [hout_eq]; simp)).2
  have hnd12 : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, w₁, w₂] : List V).Nodup := by
    have h1 : w₁ ∉ ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List V) := by
      intro hm; exact hw1_notB2 (by simpa [B2] using hm)
    have h2 : w₂ ∉ ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List V) := by
      intro hm; exact hw2_notB2 (by simpa [B2] using hm)
    have h10 : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] ++ [w₁, w₂]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hB2_nodup, by simp [hw12_ne], ?_⟩
      intro a ha b hb hab
      subst hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact h1 ha
      · exact h2 ha
    exact h10
  have hall_mem : ∀ x : V, x ∈ ({v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, w₁, w₂} : Finset V) := by
    intro x
    by_cases hx : x ∈ B2
    · simp only [B2, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · have : x ∈ Finset.univ \ B2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hout_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl <;> simp
  -- Neither w₁ nor w₂ can be adjacent to v₀, v₁, v₂, v₃ (their neighborhoods are already full!)
  have hout_no_L01 : ∀ w : V, w ∉ B2 → ¬ H.Adj w v₀ ∧ ¬ H.Adj w v₁ ∧ ¬ H.Adj w v₂ ∧ ¬ H.Adj w v₃ := by
    intro w hw
    have h0 : ¬ H.Adj w v₀ := fun h => by
      have : w ∈ H.neighborFinset v₀ := (mem_neighborFinset H v₀ w).mpr h.symm
      rw [hN0_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact hw (by rcases this with rfl | rfl | rfl <;> simp [B2])
    have h1 : ¬ H.Adj w v₁ := fun h => by
      have : w ∈ H.neighborFinset v₁ := (mem_neighborFinset H v₁ w).mpr h.symm
      rw [hN1_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact hw (by rcases this with rfl | rfl | rfl <;> simp [B2])
    have h2 : ¬ H.Adj w v₂ := fun h => by
      have : w ∈ H.neighborFinset v₂ := (mem_neighborFinset H v₂ w).mpr h.symm
      rw [hN2_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact hw (by rcases this with rfl | rfl | rfl <;> simp [B2])
    have h3 : ¬ H.Adj w v₃ := fun h => by
      have : w ∈ H.neighborFinset v₃ := (mem_neighborFinset H v₃ w).mpr h.symm
      rw [hN3_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact hw (by rcases this with rfl | rfl | rfl <;> simp [B2])
    exact ⟨h0, h1, h2, h3⟩
  -- For any x ≠ v₁, x cannot be adjacent to both v₄ and v₅ (C_4 with v₁), etc.
  have hno_both : ∀ {i a b x : V}, H.Adj i a → H.Adj i b → a ≠ b → x ≠ i →
      H.Adj x a → ¬ H.Adj x b := by
    intro i a b x hia hib hab hxi hxa hxb
    exact hc4 (hasCycleOfLength_four_of_vertices hia hxa.symm hxb hib.symm hxi.symm hab)
  -- Helper: w ∈ {w₁, w₂} with w ∉ {v₀..v₉} has all neighbors in {v₄..v₉, other w}
  have hL2_sub : ∀ {w w' : V}, (w = w₁ ∧ w' = w₂ ∨ w = w₂ ∧ w' = w₁) →
      H.neighborFinset w ⊆ {v₄, v₅, v₆, v₇, v₈, v₉, w'} := by
    intro w w' hww' u hu
    have hadj : H.Adj w u := (mem_neighborFinset H _ _).mp hu
    have hw_not : w ∉ B2 := by rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    obtain ⟨h0, h1, h2, h3⟩ := hout_no_L01 w hw_not
    have hmem := hall_mem u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hadj h0
    · exact absurd hadj h1
    · exact absurd hadj h2
    · exact absurd hadj h3
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hadj (H.loopless.irrefl _)
      · simp
    · rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exact absurd hadj (H.loopless.irrefl _)
  -- Helper: each vertex u ∈ {v₄..v₉} has NO edges to v₀ or the other two of {v₁, v₂, v₃}
  have hno_v45 : ¬ H.Adj v₄ v₅ := fun h => htri _ _ _ hv14 h hv15
  have hno_v67 : ¬ H.Adj v₆ v₇ := fun h => htri _ _ _ hv26 h hv27
  have hno_v89 : ¬ H.Adj v₈ v₉ := fun h => htri _ _ _ hv38 h hv39
  -- Symmetry-free helper for Case A (¬ H.Adj w₁ w₂):
  -- Given N(w₁) = {a₁, b₁, c₁} and N(w₂) = {a₂, b₂, c₂} with each in its respective pair
  have hcase_nonadj : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : V}
      (hnd' : ([v₀, v₁, v₂, v₃, a₁, a₂, b₁, b₂, c₁, c₂, w₁, w₂] : List V).Nodup),
      H.Adj v₁ a₁ → H.Adj v₁ a₂ → H.Adj v₂ b₁ → H.Adj v₂ b₂ → H.Adj v₃ c₁ → H.Adj v₃ c₂ →
      H.Adj w₁ a₁ → H.Adj w₁ b₁ → H.Adj w₁ c₁ →
      (H.Adj w₂ a₁ ∨ H.Adj w₂ a₂) → (H.Adj w₂ b₁ ∨ H.Adj w₂ b₂) → (H.Adj w₂ c₁ ∨ H.Adj w₂ c₂) →
      ¬ H.Adj w₁ w₂ →
      HasCycleOfLength H 8 := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ hnd' h1a1 h1a2 h2b1 h2b2 h3c1 h3c2 hw1a1 hw1b1 hw1c1 hw2a hw2b hw2c hno12
    -- Sub-helper when w₂ shares a common neighbor with w₁ (WLOG a₁): N(w₂) = {a₁, b₂, c₂}
    have hshare1 : ∀ {x₁ x₂ y₁ y₂ z₁ z₂ p₁ p₂ p₃ : V}
        (hnd'' : ([v₀, p₁, p₂, p₃, x₁, x₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V).Nodup),
        H.Adj v₀ p₁ → H.Adj v₀ p₂ → H.Adj v₀ p₃ →
        H.Adj p₁ x₁ → H.Adj p₁ x₂ → H.Adj p₂ y₁ → H.Adj p₂ y₂ → H.Adj p₃ z₁ → H.Adj p₃ z₂ →
        H.Adj w₁ x₁ → H.Adj w₁ y₁ → H.Adj w₁ z₁ →
        H.Adj w₂ x₁ → H.Adj w₂ y₂ → H.Adj w₂ z₂ →
        HasCycleOfLength H 8 := by
      intro x₁ x₂ y₁ y₂ z₁ z₂ p₁ p₂ p₃ hnd'' hp1 hp2 hp3 hx1 hx2 hy1 hy2 hz1 hz2
        hw1x1 hw1y1 hw1z1 hw2x1 hw2y2 hw2z2
      -- Look at x₂: deg 3, already has p₁; cannot touch x₁ (tri), w₁ (C_4 with p₁-x₁), w₂ (C_4 with p₁-x₁)
      have hx2_sub : H.neighborFinset x₂ ⊆ {p₁, y₁, y₂, z₁, z₂} := by
        intro u hu
        have hadj : H.Adj x₂ u := (mem_neighborFinset H _ _).mp hu
        have h12' : ([v₀, p₁, p₂, p₃, x₁, x₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V).toFinset = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup hnd'', h12]; rfl
        have hu' : u ∈ ([v₀, p₁, p₂, p₃, x₁, x₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V) := by
          rw [← List.mem_toFinset, h12']; exact Finset.mem_univ u
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj (fun h => htri _ _ _ hp1 hx2 h.symm)
        · simp
        · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hp1 hx2 h hp2.symm
            (ne12 hnd'' rfl 0 5 (by decide)) (ne12 hnd'' rfl 1 2 (by decide))))
        · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hp1 hx2 h hp3.symm
            (ne12 hnd'' rfl 0 5 (by decide)) (ne12 hnd'' rfl 1 3 (by decide))))
        · exact absurd hadj (fun h => htri _ _ _ hx1 h.symm hx2)
        · exact absurd hadj (H.loopless.irrefl _)
        · simp
        · simp
        · simp
        · simp
        · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hx1 hw1x1.symm h.symm hx2.symm
            (ne12 hnd'' rfl 1 10 (by decide)) (ne12 hnd'' rfl 4 5 (by decide))))
        · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hx1 hw2x1.symm h.symm hx2.symm
            (ne12 hnd'' rfl 1 11 (by decide)) (ne12 hnd'' rfl 4 5 (by decide))))
      -- x₂ has deg 3, cannot touch both y₁, y₂ (C_4 with p₂) or both z₁, z₂ (C_4 with p₃)
      have hx2_y : H.Adj x₂ y₁ ∨ H.Adj x₂ y₂ := by
        by_contra hno; push Not at hno
        have hsub : H.neighborFinset x₂ ⊆ {p₁, z₁, z₂} := fun u hu => by
          have := hx2_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl | rfl
          · simp
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.1
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.2
          · simp
          · simp
        have hc := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, hreg x₂] at hc
        have h2 : ({p₁, z₁, z₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton]; exact ne12 hnd'' rfl 8 9 (by decide)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne12 hnd'' rfl 1 8 (by decide), ne12 hnd'' rfl 1 9 (by decide)⟩
        have heq : H.neighborFinset x₂ = {p₁, z₁, z₂} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg x₂, h2])
        have hz1' : H.Adj x₂ z₁ := (mem_neighborFinset H x₂ z₁).mp (by rw [heq]; simp)
        have hz2' : H.Adj x₂ z₂ := (mem_neighborFinset H x₂ z₂).mp (by rw [heq]; simp)
        exact hc4 (hasCycleOfLength_four_of_vertices hz1 hz1'.symm hz2' hz2.symm
          (ne12 hnd'' rfl 3 5 (by decide)) (ne12 hnd'' rfl 8 9 (by decide)))
      have hx2_z : H.Adj x₂ z₁ ∨ H.Adj x₂ z₂ := by
        by_contra hno; push Not at hno
        have hsub : H.neighborFinset x₂ ⊆ {p₁, y₁, y₂} := fun u hu => by
          have := hx2_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · simp
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.1
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.2
        have h2 : ({p₁, y₁, y₂} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton]; exact ne12 hnd'' rfl 6 7 (by decide)
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne12 hnd'' rfl 1 6 (by decide), ne12 hnd'' rfl 1 7 (by decide)⟩
        have heq : H.neighborFinset x₂ = {p₁, y₁, y₂} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg x₂, h2])
        have hy1' : H.Adj x₂ y₁ := (mem_neighborFinset H x₂ y₁).mp (by rw [heq]; simp)
        have hy2' : H.Adj x₂ y₂ := (mem_neighborFinset H x₂ y₂).mp (by rw [heq]; simp)
        exact hc4 (hasCycleOfLength_four_of_vertices hy1 hy1'.symm hy2' hy2.symm
          (ne12 hnd'' rfl 2 5 (by decide)) (ne12 hnd'' rfl 6 7 (by decide)))
      rcases hx2_y with hx2y1 | hx2y2
      · rcases hx2_z with hx2z1 | hx2z2
        · -- C_4: x₂ - y₁ - w₁ - z₁ - x₂
          exact absurd (hasCycleOfLength_four_of_vertices hx2y1 hw1y1.symm hw1z1 hx2z1.symm
            (ne12 hnd'' rfl 5 10 (by decide)) (ne12 hnd'' rfl 6 8 (by decide))) hc4
        · -- C_8: v₀ - p₂ - y₁ - x₂ - z₂ - w₂ - x₁ - p₁ - v₀
          exact hasCycleOfLength_eight_of_vertices hp2 hy1 hx2y1.symm hx2z2 hw2z2.symm hw2x1 hx1.symm hp1.symm
            (nodup_map12 hnd'' rfl [0, 2, 6, 5, 9, 11, 4, 1] (by decide))
      · rcases hx2_z with hx2z1 | hx2z2
        · -- C_8: v₀ - p₂ - y₂ - x₂ - z₁ - w₁ - x₁ - p₁ - v₀
          exact hasCycleOfLength_eight_of_vertices hp2 hy2 hx2y2.symm hx2z1 hw1z1.symm hw1x1 hx1.symm hp1.symm
            (nodup_map12 hnd'' rfl [0, 2, 7, 5, 8, 10, 4, 1] (by decide))
        · -- C_4: x₂ - y₂ - w₂ - z₂ - x₂
          exact absurd (hasCycleOfLength_four_of_vertices hx2y2 hw2y2.symm hw2z2 hx2z2.symm
            (ne12 hnd'' rfl 5 11 (by decide)) (ne12 hnd'' rfl 7 9 (by decide))) hc4
    -- Now split on how w₂ overlaps N(w₁) = {a₁, b₁, c₁}:
    rcases hw2a with hw2a1 | hw2a2
    · -- w₂ ~ a₁ => w₂ cannot touch b₁ or c₁ (C_4 with w₁ - a₁)
      have hnb1 : ¬ H.Adj w₂ b₁ := fun h =>
        hc4 (hasCycleOfLength_four_of_vertices hw1a1 hw2a1.symm h hw1b1.symm
          (ne12 hnd' rfl 10 11 (by decide)) (ne12 hnd' rfl 4 6 (by decide)))
      have hnc1 : ¬ H.Adj w₂ c₁ := fun h =>
        hc4 (hasCycleOfLength_four_of_vertices hw1a1 hw2a1.symm h hw1c1.symm
          (ne12 hnd' rfl 10 11 (by decide)) (ne12 hnd' rfl 4 8 (by decide)))
      exact hshare1 hnd' hv01 hv02 hv03 h1a1 h1a2 h2b1 h2b2 h3c1 h3c2
        hw1a1 hw1b1 hw1c1 hw2a1 (hw2b.resolve_left hnb1) (hw2c.resolve_left hnc1)
    · rcases hw2b with hw2b1 | hw2b2
      · -- w₂ ~ b₁ => w₂ cannot touch c₁
        have hnc1 : ¬ H.Adj w₂ c₁ := fun h =>
          hc4 (hasCycleOfLength_four_of_vertices hw1b1 hw2b1.symm h hw1c1.symm
            (ne12 hnd' rfl 10 11 (by decide)) (ne12 hnd' rfl 6 8 (by decide)))
        exact hshare1 (nodup_map12 hnd' rfl [0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10, 11] (by decide))
          hv02 hv01 hv03 h2b1 h2b2 h1a1 h1a2 h3c1 h3c2
          hw1b1 hw1a1 hw1c1 hw2b1 hw2a2 (hw2c.resolve_left hnc1)
      · rcases hw2c with hw2c1 | hw2c2
        · -- w₂ ~ c₁
          exact hshare1 (nodup_map12 hnd' rfl [0, 3, 1, 2, 8, 9, 4, 5, 6, 7, 10, 11] (by decide))
            hv03 hv01 hv02 h3c1 h3c2 h1a1 h1a2 h2b1 h2b2
            hw1c1 hw1a1 hw1b1 hw2c1 hw2a2 hw2b2
        · -- Share 0: N(w₁) = {a₁, b₁, c₁}, N(w₂) = {a₂, b₂, c₂}!
          -- Look at a₁: deg 3, already has v₁ and w₁; its 3rd neighbor must be b₂ or c₂!
          have ha1_3rd : H.Adj a₁ b₂ ∨ H.Adj a₁ c₂ := by
            have hsub : H.neighborFinset a₁ ⊆ {v₁, w₁, b₂, c₂} := by
              intro u hu
              have hadj : H.Adj a₁ u := (mem_neighborFinset H _ _).mp hu
              have h12' : ([v₀, v₁, v₂, v₃, a₁, a₂, b₁, b₂, c₁, c₂, w₁, w₂] : List V).toFinset = Finset.univ := by
                apply Finset.eq_univ_of_card
                rw [List.toFinset_card_of_nodup hnd', h12]; rfl
              have hu' : u ∈ ([v₀, v₁, v₂, v₃, a₁, a₂, b₁, b₂, c₁, c₂, w₁, w₂] : List V) := by
                rw [← List.mem_toFinset, h12']; exact Finset.mem_univ u
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
              rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hadj (fun h => htri _ _ _ hv01 h1a1 h.symm)
              · simp
              · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hv01 h1a1 h hv02.symm
                  (ne12 hnd' rfl 0 4 (by decide)) (ne12 hnd' rfl 1 2 (by decide))))
              · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hv01 h1a1 h hv03.symm
                  (ne12 hnd' rfl 0 4 (by decide)) (ne12 hnd' rfl 1 3 (by decide))))
              · exact absurd hadj (H.loopless.irrefl _)
              · exact absurd hadj (fun h => htri _ _ _ h1a1 h h1a2)
              · exact absurd hadj (fun h => htri _ _ _ hw1a1 h hw1b1)
              · simp
              · exact absurd hadj (fun h => htri _ _ _ hw1a1 h hw1c1)
              · simp
              · simp
              · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices h1a1 h hw2a2 h1a2.symm
                  (ne12 hnd' rfl 1 11 (by decide)) (ne12 hnd' rfl 4 5 (by decide))))
            by_contra hno; push Not at hno
            have hsub2 : H.neighborFinset a₁ ⊆ {v₁, w₁} := fun u hu => by
              have := hsub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.1
              · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.2
            have hc := Finset.card_le_card hsub2
            rw [card_neighborFinset_eq_degree, hreg a₁] at hc
            have hle2 : ({v₁, w₁} : Finset V).card ≤ 2 := Finset.card_le_two
            omega
          -- Helper given a₁ ~ b₂: look at b₁ (3rd neighbor must be a₂ or c₂!)
          have hdisj_step : ∀ {p₂ p₃ y₁ y₂ z₁ z₂ : V}
              (hnd'' : ([v₀, v₁, p₂, p₃, a₁, a₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V).Nodup),
              H.Adj v₀ p₂ → H.Adj v₀ p₃ →
              H.Adj p₂ y₁ → H.Adj p₂ y₂ → H.Adj p₃ z₁ → H.Adj p₃ z₂ →
              H.Adj w₁ y₁ → H.Adj w₁ z₁ → H.Adj w₂ y₂ → H.Adj w₂ z₂ →
              H.Adj a₁ y₂ → HasCycleOfLength H 8 := by
            intro p₂ p₃ y₁ y₂ z₁ z₂ hnd'' hp2 hp3 hy1 hy2 hz1 hz2 hw1y1 hw1z1 hw2y2 hw2z2 ha1y2
            have hy1_3rd : H.Adj y₁ a₂ ∨ H.Adj y₁ z₂ := by
              have hsub : H.neighborFinset y₁ ⊆ {p₂, w₁, a₂, z₂} := by
                intro u hu
                have hadj : H.Adj y₁ u := (mem_neighborFinset H _ _).mp hu
                have h12' : ([v₀, v₁, p₂, p₃, a₁, a₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V).toFinset = Finset.univ := by
                  apply Finset.eq_univ_of_card
                  rw [List.toFinset_card_of_nodup hnd'', h12]; rfl
                have hu' : u ∈ ([v₀, v₁, p₂, p₃, a₁, a₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V) := by
                  rw [← List.mem_toFinset, h12']; exact Finset.mem_univ u
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
                rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact absurd hadj (fun h => htri _ _ _ hp2 hy1 h.symm)
                · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hp2 hy1 h hv01.symm
                    (ne12 hnd'' rfl 0 6 (by decide)) (ne12 hnd'' rfl 2 1 (by decide))))
                · simp
                · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hp2 hy1 h hp3.symm
                    (ne12 hnd'' rfl 0 6 (by decide)) (ne12 hnd'' rfl 2 3 (by decide))))
                · exact absurd hadj (fun h => htri _ _ _ hw1a1 h.symm hw1y1)
                · simp
                · exact absurd hadj (H.loopless.irrefl _)
                · exact absurd hadj (fun h => htri _ _ _ hy1 h hy2)
                · exact absurd hadj (fun h => htri _ _ _ hw1y1 h hw1z1)
                · simp
                · simp
                · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hy1 h hw2y2 hy2.symm
                    (ne12 hnd'' rfl 2 11 (by decide)) (ne12 hnd'' rfl 6 7 (by decide))))
              by_contra hno; push Not at hno
              have hsub2 : H.neighborFinset y₁ ⊆ {p₂, w₁} := fun u hu => by
                have := hsub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.1
                · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.2
              have hc := Finset.card_le_card hsub2
              rw [card_neighborFinset_eq_degree, hreg y₁] at hc
              have hle2 : ({p₂, w₁} : Finset V).card ≤ 2 := Finset.card_le_two
              omega
            rcases hy1_3rd with hy1a2 | hy1z2
            · -- C_8: v₀ - p₂ - y₁ - a₂ - w₂ - y₂ - a₁ - v₁ - v₀
              exact hasCycleOfLength_eight_of_vertices hp2 hy1 hy1a2 hw2a2.symm hw2y2 ha1y2.symm h1a1.symm hv01.symm
                (nodup_map12 hnd'' rfl [0, 2, 6, 5, 11, 7, 4, 1] (by decide))
            · -- C_8: v₀ - v₁ - a₁ - y₂ - p₂ - y₁ - z₂ - p₃ - v₀
              exact hasCycleOfLength_eight_of_vertices hv01 h1a1 ha1y2 hy2.symm hy1 hy1z2 hz2.symm hp3.symm
                (nodup_map12 hnd'' rfl [0, 1, 4, 7, 2, 6, 9, 3] (by decide))
          rcases ha1_3rd with ha1b2 | ha1c2
          · exact hdisj_step hnd' hv02 hv03 h2b1 h2b2 h3c1 h3c2 hw1b1 hw1c1 hw2b2 hw2c2 ha1b2
          · exact hdisj_step (nodup_map12 hnd' rfl [0, 1, 3, 2, 4, 5, 8, 9, 6, 7, 10, 11] (by decide))
              hv03 hv02 h3c1 h3c2 h2b1 h2b2 hw1c1 hw1b1 hw2c2 hw2b2 ha1c2
  -- Now split on H.Adj w₁ w₂ vs ¬ H.Adj w₁ w₂!
  by_cases hw12 : H.Adj w₁ w₂
  · -- Case B: w₁ ~ w₂! Each of w₁, w₂ has 2 neighbors in {v₄..v₉} from 2 distinct branches!
    -- Helper: given N(w₁) = {w₂, a₁, b₁} (a₁ ∈ branch p₁, b₁ ∈ branch p₂, remaining branch p₃ has {c₁, c₂})
    have hcase_adj : ∀ {p₁ p₂ p₃ a₁ a₂ b₁ b₂ c₁ c₂ : V}
        (hnd' : ([v₀, p₁, p₂, p₃, a₁, a₂, b₁, b₂, c₁, c₂, w₁, w₂] : List V).Nodup),
        H.Adj v₀ p₁ → H.Adj v₀ p₂ → H.Adj v₀ p₃ →
        H.Adj p₁ a₁ → H.Adj p₁ a₂ → H.Adj p₂ b₁ → H.Adj p₂ b₂ → H.Adj p₃ c₁ → H.Adj p₃ c₂ →
        H.Adj w₁ a₁ → H.Adj w₁ b₁ →
        HasCycleOfLength H 8 := by
      intro p₁ p₂ p₃ a₁ a₂ b₁ b₂ c₁ c₂ hnd' hp1 hp2 hp3 h1a1 h1a2 h2b1 h2b2 h3c1 h3c2 hw1a1 hw1b1
      -- w₂ (deg 3, already has w₁) has 2 neighbors in {a₂, b₂, c₁, c₂} (not a₁, b₁ by tri with w₁)
      have hw2_sub : H.neighborFinset w₂ ⊆ {w₁, a₂, b₂, c₁, c₂} := by
        intro u hu
        have hadj : H.Adj w₂ u := (mem_neighborFinset H _ _).mp hu
        have h12' : ([v₀, p₁, p₂, p₃, a₁, a₂, b₁, b₂, c₁, c₂, w₁, w₂] : List V).toFinset = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup hnd', h12]; rfl
        have hu' : u ∈ ([v₀, p₁, p₂, p₃, a₁, a₂, b₁, b₂, c₁, c₂, w₁, w₂] : List V) := by
          rw [← List.mem_toFinset, h12']; exact Finset.mem_univ u
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
        have h10_out : ∀ z : V, z ∈ ([v₀, p₁, p₂, p₃] : List V) → ¬ H.Adj w₂ z := by
          intro z hz h
          have ⟨h0, h1, h2, h3⟩ := hout_no_L01 w₂ hw2_notB2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact h0 h
          · have : z ∈ H.neighborFinset v₀ := (mem_neighborFinset H v₀ _).mpr hp1
            rw [hN0_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h' | h' | h' <;> (rw [h'] at h; first | exact h1 h | exact h2 h | exact h3 h)
          · have : z ∈ H.neighborFinset v₀ := (mem_neighborFinset H v₀ _).mpr hp2
            rw [hN0_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h' | h' | h' <;> (rw [h'] at h; first | exact h1 h | exact h2 h | exact h3 h)
          · have : z ∈ H.neighborFinset v₀ := (mem_neighborFinset H v₀ _).mpr hp3
            rw [hN0_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h' | h' | h' <;> (rw [h'] at h; first | exact h1 h | exact h2 h | exact h3 h)
        rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj (h10_out _ (by simp))
        · exact absurd hadj (h10_out _ (by simp))
        · exact absurd hadj (h10_out _ (by simp))
        · exact absurd hadj (h10_out _ (by simp))
        · exact absurd hadj (fun h => htri _ _ _ hw12 h hw1a1)
        · simp
        · exact absurd hadj (fun h => htri _ _ _ hw12 h hw1b1)
        · simp
        · simp
        · simp
        · simp
        · exact absurd hadj (H.loopless.irrefl _)
      -- Helper for Subcase B2: w₂ ~ a₂ and w₂ ~ c₁!
      have hsubB2 : ∀ {q₁ q₂ x₁ x₂ y₁ y₂ z₁ z₂ : V}
          (hnd'' : ([v₀, q₁, q₂, p₃, x₁, x₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V).Nodup),
          H.Adj v₀ q₁ → H.Adj v₀ q₂ →
          H.Adj q₁ x₁ → H.Adj q₁ x₂ → H.Adj q₂ y₁ → H.Adj q₂ y₂ → H.Adj p₃ z₁ → H.Adj p₃ z₂ →
          H.Adj w₁ x₁ → H.Adj w₁ y₁ → H.Adj w₂ x₂ → H.Adj w₂ z₁ →
          HasCycleOfLength H 8 := by
        intro q₁ q₂ x₁ x₂ y₁ y₂ z₁ z₂ hnd'' hq1 hq2 hx1 hx2 hy1 hy2 hz1 hz2 hw1x1 hw1y1 hw2x2 hw2z1
        -- Look at y₁: deg 3, already has q₂ and w₁; its 3rd neighbor MUST be z₂!
        have hy1z2 : H.Adj y₁ z₂ := by
          have hsub : H.neighborFinset y₁ ⊆ {q₂, w₁, z₂} := by
            intro u hu
            have hadj : H.Adj y₁ u := (mem_neighborFinset H _ _).mp hu
            have h12' : ([v₀, q₁, q₂, p₃, x₁, x₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V).toFinset = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [List.toFinset_card_of_nodup hnd'', h12]; rfl
            have hu' : u ∈ ([v₀, q₁, q₂, p₃, x₁, x₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V) := by
              rw [← List.mem_toFinset, h12']; exact Finset.mem_univ u
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
            rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hadj (fun h => htri _ _ _ hq2 hy1 h.symm)
            · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hq2 hy1 h hq1.symm
                (ne12 hnd'' rfl 0 6 (by decide)) (ne12 hnd'' rfl 2 1 (by decide))))
            · simp
            · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hq2 hy1 h hp3.symm
                (ne12 hnd'' rfl 0 6 (by decide)) (ne12 hnd'' rfl 2 3 (by decide))))
            · exact absurd hadj (fun h => htri _ _ _ hw1x1 h.symm hw1y1)
            · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hw1y1 h hw2x2.symm hw12.symm
                (ne12 hnd'' rfl 10 5 (by decide)) (ne12 hnd'' rfl 6 11 (by decide))))
            · exact absurd hadj (H.loopless.irrefl _)
            · exact absurd hadj (fun h => htri _ _ _ hy1 h hy2)
            · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hw1y1 h hw2z1.symm hw12.symm
                (ne12 hnd'' rfl 10 8 (by decide)) (ne12 hnd'' rfl 6 11 (by decide))))
            · simp
            · simp
            · exact absurd hadj (fun h => htri _ _ _ hw12 h.symm hw1y1)
          have hcard : ({q₂, w₁, z₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]; exact ne12 hnd'' rfl 10 9 (by decide)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne12 hnd'' rfl 2 10 (by decide), ne12 hnd'' rfl 2 9 (by decide)⟩
          have heq : H.neighborFinset y₁ = {q₂, w₁, z₂} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg y₁, hcard])
          exact (mem_neighborFinset H y₁ z₂).mp (by rw [heq]; simp)
        -- Look at x₁: deg 3, already has q₁ and w₁; its 3rd neighbor MUST be y₂!
        have hx1y2 : H.Adj x₁ y₂ := by
          have hsub : H.neighborFinset x₁ ⊆ {q₁, w₁, y₂} := by
            intro u hu
            have hadj : H.Adj x₁ u := (mem_neighborFinset H _ _).mp hu
            have h12' : ([v₀, q₁, q₂, p₃, x₁, x₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V).toFinset = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [List.toFinset_card_of_nodup hnd'', h12]; rfl
            have hu' : u ∈ ([v₀, q₁, q₂, p₃, x₁, x₂, y₁, y₂, z₁, z₂, w₁, w₂] : List V) := by
              rw [← List.mem_toFinset, h12']; exact Finset.mem_univ u
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
            rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hadj (fun h => htri _ _ _ hq1 hx1 h.symm)
            · simp
            · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hq1 hx1 h hq2.symm
                (ne12 hnd'' rfl 0 4 (by decide)) (ne12 hnd'' rfl 1 2 (by decide))))
            · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hq1 hx1 h hp3.symm
                (ne12 hnd'' rfl 0 4 (by decide)) (ne12 hnd'' rfl 1 3 (by decide))))
            · exact absurd hadj (H.loopless.irrefl _)
            · exact absurd hadj (fun h => htri _ _ _ hx1 h hx2)
            · exact absurd hadj (fun h => htri _ _ _ hw1x1 h hw1y1)
            · simp
            · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hw1x1 h hw2z1.symm hw12.symm
                (ne12 hnd'' rfl 10 8 (by decide)) (ne12 hnd'' rfl 4 11 (by decide))))
            · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hw1x1 h hy1z2.symm hw1y1.symm
                (ne12 hnd'' rfl 10 9 (by decide)) (ne12 hnd'' rfl 4 6 (by decide))))
            · simp
            · exact absurd hadj (fun h => htri _ _ _ hw12 h.symm hw1x1)
          have hcard : ({q₁, w₁, y₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]; exact ne12 hnd'' rfl 10 7 (by decide)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne12 hnd'' rfl 1 10 (by decide), ne12 hnd'' rfl 1 7 (by decide)⟩
          have heq : H.neighborFinset x₁ = {q₁, w₁, y₂} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg x₁, hcard])
          exact (mem_neighborFinset H x₁ y₂).mp (by rw [heq]; simp)
        -- C_8: v₀ - q₁ - x₁ - y₂ - q₂ - y₁ - z₂ - p₃ - v₀
        exact hasCycleOfLength_eight_of_vertices hq1 hx1 hx1y2 hy2.symm hy1 hy1z2 hz2.symm hp3.symm
          (nodup_map12 hnd'' rfl [0, 1, 4, 7, 2, 6, 9, 3] (by decide))
      -- Split on N(w₂) \ {w₁} ⊆ {a₂, b₂, c₁, c₂} (cannot be {c₁, c₂} by C_4 with p₃)
      by_cases hw2a2 : H.Adj w₂ a₂
      · by_cases hw2c1 : H.Adj w₂ c₁
        · exact hsubB2 hnd' hp1 hp2 h1a1 h1a2 h2b1 h2b2 h3c1 h3c2 hw1a1 hw1b1 hw2a2 hw2c1
        · by_cases hw2c2 : H.Adj w₂ c₂
          · exact hsubB2 (nodup_map12 hnd' rfl [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11] (by decide))
              hp1 hp2 h1a1 h1a2 h2b1 h2b2 h3c2 h3c1 hw1a1 hw1b1 hw2a2 hw2c2
          · -- Subcase B1: w₂ ~ a₂ and w₂ ~ b₂!
            have hw2b2 : H.Adj w₂ b₂ := by
              by_contra hnb2
              have hsub2 : H.neighborFinset w₂ ⊆ {w₁, a₂} := fun u hu => by
                have := hw2_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd ((mem_neighborFinset H _ _).mp hu) hnb2
                · exact absurd ((mem_neighborFinset H _ _).mp hu) hw2c1
                · exact absurd ((mem_neighborFinset H _ _).mp hu) hw2c2
              have hc := Finset.card_le_card hsub2
              rw [card_neighborFinset_eq_degree, hreg w₂] at hc
              have hle2 : ({w₁, a₂} : Finset V).card ≤ 2 := Finset.card_le_two
              omega
            -- Look at a₁: deg 3, already has p₁ and w₁; 3rd neighbor MUST be c₁ or c₂!
            have ha1_c : H.Adj a₁ c₁ ∨ H.Adj a₁ c₂ := by
              have hsub : H.neighborFinset a₁ ⊆ {p₁, w₁, c₁, c₂} := by
                intro u hu
                have hadj : H.Adj a₁ u := (mem_neighborFinset H _ _).mp hu
                have h12' : ([v₀, p₁, p₂, p₃, a₁, a₂, b₁, b₂, c₁, c₂, w₁, w₂] : List V).toFinset = Finset.univ := by
                  apply Finset.eq_univ_of_card
                  rw [List.toFinset_card_of_nodup hnd', h12]; rfl
                have hu' : u ∈ ([v₀, p₁, p₂, p₃, a₁, a₂, b₁, b₂, c₁, c₂, w₁, w₂] : List V) := by
                  rw [← List.mem_toFinset, h12']; exact Finset.mem_univ u
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
                rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact absurd hadj (fun h => htri _ _ _ hp1 h1a1 h.symm)
                · simp
                · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hp1 h1a1 h hp2.symm
                    (ne12 hnd' rfl 0 4 (by decide)) (ne12 hnd' rfl 1 2 (by decide))))
                · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hp1 h1a1 h hp3.symm
                    (ne12 hnd' rfl 0 4 (by decide)) (ne12 hnd' rfl 1 3 (by decide))))
                · exact absurd hadj (H.loopless.irrefl _)
                · exact absurd hadj (fun h => htri _ _ _ h1a1 h h1a2)
                · exact absurd hadj (fun h => htri _ _ _ hw1a1 h hw1b1)
                · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hw1a1 h hw2b2.symm hw12.symm
                    (ne12 hnd' rfl 10 7 (by decide)) (ne12 hnd' rfl 4 11 (by decide))))
                · simp
                · simp
                · simp
                · exact absurd hadj (fun h => htri _ _ _ hw12 h.symm hw1a1)
              by_contra hno; push Not at hno
              have hsub2 : H.neighborFinset a₁ ⊆ {p₁, w₁} := fun u hu => by
                have := hsub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
                rcases this with rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.1
                · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.2
              have hc := Finset.card_le_card hsub2
              rw [card_neighborFinset_eq_degree, hreg a₁] at hc
              have hle2 : ({p₁, w₁} : Finset V).card ≤ 2 := Finset.card_le_two
              omega
            -- Helper: given a₁ ~ z₁ (in {c₁, c₂}), b₁ must touch z₂!
            have hB1_step : ∀ {z₁ z₂ : V}
                (hnd'' : ([v₀, p₁, p₂, p₃, a₁, a₂, b₁, b₂, z₁, z₂, w₁, w₂] : List V).Nodup),
                H.Adj p₃ z₁ → H.Adj p₃ z₂ → H.Adj a₁ z₁ → HasCycleOfLength H 8 := by
              intro z₁ z₂ hnd'' hz1 hz2 ha1z1
              have hb1z2 : H.Adj b₁ z₂ := by
                have hsub : H.neighborFinset b₁ ⊆ {p₂, w₁, z₂} := by
                  intro u hu
                  have hadj : H.Adj b₁ u := (mem_neighborFinset H _ _).mp hu
                  have h12' : ([v₀, p₁, p₂, p₃, a₁, a₂, b₁, b₂, z₁, z₂, w₁, w₂] : List V).toFinset = Finset.univ := by
                    apply Finset.eq_univ_of_card
                    rw [List.toFinset_card_of_nodup hnd'', h12]; rfl
                  have hu' : u ∈ ([v₀, p₁, p₂, p₃, a₁, a₂, b₁, b₂, z₁, z₂, w₁, w₂] : List V) := by
                    rw [← List.mem_toFinset, h12']; exact Finset.mem_univ u
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
                  rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd hadj (fun h => htri _ _ _ hp2 h2b1 h.symm)
                  · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hp2 h2b1 h hp1.symm
                      (ne12 hnd'' rfl 0 6 (by decide)) (ne12 hnd'' rfl 2 1 (by decide))))
                  · simp
                  · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hp2 h2b1 h hp3.symm
                      (ne12 hnd'' rfl 0 6 (by decide)) (ne12 hnd'' rfl 2 3 (by decide))))
                  · exact absurd hadj (fun h => htri _ _ _ hw1a1 h.symm hw1b1)
                  · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hw1b1 h hw2a2.symm hw12.symm
                      (ne12 hnd'' rfl 10 5 (by decide)) (ne12 hnd'' rfl 6 11 (by decide))))
                  · exact absurd hadj (H.loopless.irrefl _)
                  · exact absurd hadj (fun h => htri _ _ _ h2b1 h h2b2)
                  · exact absurd hadj (fun h => hc4 (hasCycleOfLength_four_of_vertices hw1a1 ha1z1 h.symm hw1b1.symm
                      (ne12 hnd'' rfl 10 8 (by decide)) (ne12 hnd'' rfl 4 6 (by decide))))
                  · simp
                  · simp
                  · exact absurd hadj (fun h => htri _ _ _ hw12 h.symm hw1b1)
                have hcard : ({p₂, w₁, z₂} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                  · simp only [Finset.mem_singleton]; exact ne12 hnd'' rfl 10 9 (by decide)
                  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne12 hnd'' rfl 2 10 (by decide), ne12 hnd'' rfl 2 9 (by decide)⟩
                have heq : H.neighborFinset b₁ = {p₂, w₁, z₂} :=
                  Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg b₁, hcard])
                exact (mem_neighborFinset H b₁ z₂).mp (by rw [heq]; simp)
              -- C_8: v₀ - p₁ - a₁ - z₁ - p₃ - z₂ - b₁ - p₂ - v₀
              exact hasCycleOfLength_eight_of_vertices hp1 h1a1 ha1z1 hz1.symm hz2 hb1z2.symm h2b1.symm hp2.symm
                (nodup_map12 hnd'' rfl [0, 1, 4, 8, 3, 9, 6, 2] (by decide))
            rcases ha1_c with ha1c1 | ha1c2
            · exact hB1_step hnd' h3c1 h3c2 ha1c1
            · exact hB1_step (nodup_map12 hnd' rfl [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11] (by decide))
                h3c2 h3c1 ha1c2
      · -- ¬ H.Adj w₂ a₂ => w₂ has 2 neighbors in {b₂, c₁, c₂}; can't be {c₁, c₂} (C_4 with p₃), so w₂ ~ b₂ and one of {c₁, c₂}!
        have hw2b2 : H.Adj w₂ b₂ := by
          by_contra hnb2
          have hsub : H.neighborFinset w₂ ⊆ {w₁, c₁, c₂} := fun u hu => by
            have := hw2_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl | rfl
            · simp
            · exact absurd ((mem_neighborFinset H _ _).mp hu) hw2a2
            · exact absurd ((mem_neighborFinset H _ _).mp hu) hnb2
            · simp
            · simp
          have hcard : ({w₁, c₁, c₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]; exact ne12 hnd' rfl 8 9 (by decide)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne12 hnd' rfl 10 8 (by decide), ne12 hnd' rfl 10 9 (by decide)⟩
          have heq : H.neighborFinset w₂ = {w₁, c₁, c₂} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg w₂, hcard])
          have hc1' : H.Adj w₂ c₁ := (mem_neighborFinset H w₂ c₁).mp (by rw [heq]; simp)
          have hc2' : H.Adj w₂ c₂ := (mem_neighborFinset H w₂ c₂).mp (by rw [heq]; simp)
          exact hc4 (hasCycleOfLength_four_of_vertices h3c1 hc1'.symm hc2' h3c2.symm
            (ne12 hnd' rfl 3 11 (by decide)) (ne12 hnd' rfl 8 9 (by decide)))
        have hw2c : H.Adj w₂ c₁ ∨ H.Adj w₂ c₂ := by
          by_contra hno; push Not at hno
          have hsub2 : H.neighborFinset w₂ ⊆ {w₁, b₂} := fun u hu => by
            have := hw2_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl | rfl
            · simp
            · exact absurd ((mem_neighborFinset H _ _).mp hu) hw2a2
            · simp
            · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.1
            · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.2
          have hc := Finset.card_le_card hsub2
          rw [card_neighborFinset_eq_degree, hreg w₂] at hc
          have hle2 : ({w₁, b₂} : Finset V).card ≤ 2 := Finset.card_le_two
          omega
        rcases hw2c with hw2c1 | hw2c2
        · exact hsubB2 (nodup_map12 hnd' rfl [0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10, 11] (by decide))
            hp2 hp1 h2b1 h2b2 h1a1 h1a2 h3c1 h3c2 hw1b1 hw1a1 hw2b2 hw2c1
        · exact hsubB2 (nodup_map12 hnd' rfl [0, 2, 1, 3, 6, 7, 4, 5, 9, 8, 10, 11] (by decide))
            hp2 hp1 h2b1 h2b2 h1a1 h1a2 h3c2 h3c1 hw1b1 hw1a1 hw2b2 hw2c2
    -- Find the 2 branches touched by w₁ (deg 3, already has w₂, cannot touch both in any branch)
    have hw1_sub := hL2_sub (Or.inl ⟨rfl, rfl⟩)
    have hnot_12 : ¬ (H.Adj w₁ v₄ ∧ H.Adj w₁ v₅) := fun ⟨h1, h2⟩ =>
      hno_both hv14 hv15 h45_ne (ne12 hnd12 rfl 10 1 (by decide)) h1 h2
    have hnot_34 : ¬ (H.Adj w₁ v₆ ∧ H.Adj w₁ v₇) := fun ⟨h1, h2⟩ =>
      hno_both hv26 hv27 h67_ne (ne12 hnd12 rfl 10 2 (by decide)) h1 h2
    have hnot_56 : ¬ (H.Adj w₁ v₈ ∧ H.Adj w₁ v₉) := fun ⟨h1, h2⟩ =>
      hno_both hv38 hv39 h89_ne (ne12 hnd12 rfl 10 3 (by decide)) h1 h2
    -- At least 2 of the 3 branches have a neighbor of w₁
    by_cases hb1 : H.Adj w₁ v₄ ∨ H.Adj w₁ v₅
    · by_cases hb2 : H.Adj w₁ v₆ ∨ H.Adj w₁ v₇
      · rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
        · exact hcase_adj hnd12 hv01 hv02 hv03 hv14 hv15 hv26 hv27 hv38 hv39 h1 h2
        · exact hcase_adj (nodup_map12 hnd12 rfl [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11] (by decide))
            hv01 hv02 hv03 hv14 hv15 hv27 hv26 hv38 hv39 h1 h2
        · exact hcase_adj (nodup_map12 hnd12 rfl [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11] (by decide))
            hv01 hv02 hv03 hv15 hv14 hv26 hv27 hv38 hv39 h1 h2
        · exact hcase_adj (nodup_map12 hnd12 rfl [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11] (by decide))
            hv01 hv02 hv03 hv15 hv14 hv27 hv26 hv38 hv39 h1 h2
      · -- w₁ must touch branch 3 ({v₈, v₉})
        push Not at hb2
        have hb3 : H.Adj w₁ v₈ ∨ H.Adj w₁ v₉ := by
          by_contra hno; push Not at hno
          have hsub : H.neighborFinset w₁ ⊆ {w₂, v₄, v₅} := fun u hu => by
            have := hw1_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact absurd ((mem_neighborFinset H _ _).mp hu) hb2.1
            · exact absurd ((mem_neighborFinset H _ _).mp hu) hb2.2
            · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.1
            · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.2
            · simp
          have hcard : ({w₂, v₄, v₅} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [h45_ne]
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne12 hnd12 rfl 11 4 (by decide), ne12 hnd12 rfl 11 5 (by decide)⟩
          have heq : H.neighborFinset w₁ = {w₂, v₄, v₅} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg w₁, hcard])
          exact hnot_12 ⟨(mem_neighborFinset H w₁ v₄).mp (by rw [heq]; simp),
            (mem_neighborFinset H w₁ v₅).mp (by rw [heq]; simp)⟩
        rcases hb1 with h1 | h1 <;> rcases hb3 with h3 | h3
        · exact hcase_adj (nodup_map12 hnd12 rfl [0, 1, 3, 2, 4, 5, 8, 9, 6, 7, 10, 11] (by decide))
            hv01 hv03 hv02 hv14 hv15 hv38 hv39 hv26 hv27 h1 h3
        · exact hcase_adj (nodup_map12 hnd12 rfl [0, 1, 3, 2, 4, 5, 9, 8, 6, 7, 10, 11] (by decide))
            hv01 hv03 hv02 hv14 hv15 hv39 hv38 hv26 hv27 h1 h3
        · exact hcase_adj (nodup_map12 hnd12 rfl [0, 1, 3, 2, 5, 4, 8, 9, 6, 7, 10, 11] (by decide))
            hv01 hv03 hv02 hv15 hv14 hv38 hv39 hv26 hv27 h1 h3
        · exact hcase_adj (nodup_map12 hnd12 rfl [0, 1, 3, 2, 5, 4, 9, 8, 6, 7, 10, 11] (by decide))
            hv01 hv03 hv02 hv15 hv14 hv39 hv38 hv26 hv27 h1 h3
    · -- w₁ avoids branch 1 => must touch BOTH branch 2 and branch 3!
      push Not at hb1
      have hb2 : H.Adj w₁ v₆ ∨ H.Adj w₁ v₇ := by
        by_contra hno; push Not at hno
        have hsub : H.neighborFinset w₁ ⊆ {w₂, v₈, v₉} := fun u hu => by
          have := hw1_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hb1.1
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hb1.2
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.1
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.2
          · simp
          · simp
          · simp
        have hcard : ({w₂, v₈, v₉} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h89_ne]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne12 hnd12 rfl 11 8 (by decide), ne12 hnd12 rfl 11 9 (by decide)⟩
        have heq : H.neighborFinset w₁ = {w₂, v₈, v₉} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg w₁, hcard])
        exact hnot_56 ⟨(mem_neighborFinset H w₁ v₈).mp (by rw [heq]; simp),
          (mem_neighborFinset H w₁ v₉).mp (by rw [heq]; simp)⟩
      have hb3 : H.Adj w₁ v₈ ∨ H.Adj w₁ v₉ := by
        by_contra hno; push Not at hno
        have hsub : H.neighborFinset w₁ ⊆ {w₂, v₆, v₇} := fun u hu => by
          have := hw1_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hb1.1
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hb1.2
          · simp
          · simp
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.1
          · exact absurd ((mem_neighborFinset H _ _).mp hu) hno.2
          · simp
        have hcard : ({w₂, v₆, v₇} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h67_ne]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne12 hnd12 rfl 11 6 (by decide), ne12 hnd12 rfl 11 7 (by decide)⟩
        have heq : H.neighborFinset w₁ = {w₂, v₆, v₇} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg w₁, hcard])
        exact hnot_34 ⟨(mem_neighborFinset H w₁ v₆).mp (by rw [heq]; simp),
          (mem_neighborFinset H w₁ v₇).mp (by rw [heq]; simp)⟩
      rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3
      · exact hcase_adj (nodup_map12 hnd12 rfl [0, 2, 3, 1, 6, 7, 8, 9, 4, 5, 10, 11] (by decide))
          hv02 hv03 hv01 hv26 hv27 hv38 hv39 hv14 hv15 h2 h3
      · exact hcase_adj (nodup_map12 hnd12 rfl [0, 2, 3, 1, 6, 7, 9, 8, 4, 5, 10, 11] (by decide))
          hv02 hv03 hv01 hv26 hv27 hv39 hv38 hv14 hv15 h2 h3
      · exact hcase_adj (nodup_map12 hnd12 rfl [0, 2, 3, 1, 7, 6, 8, 9, 4, 5, 10, 11] (by decide))
          hv02 hv03 hv01 hv27 hv26 hv38 hv39 hv14 hv15 h2 h3
      · exact hcase_adj (nodup_map12 hnd12 rfl [0, 2, 3, 1, 7, 6, 9, 8, 4, 5, 10, 11] (by decide))
          hv02 hv03 hv01 hv27 hv26 hv39 hv38 hv14 hv15 h2 h3
  · -- Case A: ¬ H.Adj w₁ w₂! Both w₁ and w₂ pick 1 vertex from each of {v₄,v₅}, {v₆,v₇}, {v₈,v₉}!
    have hpick3 : ∀ {w w' : V}, (w = w₁ ∧ w' = w₂ ∨ w = w₂ ∧ w' = w₁) → ¬ H.Adj w w' →
        (H.Adj w v₄ ∨ H.Adj w v₅) ∧ (H.Adj w v₆ ∨ H.Adj w v₇) ∧ (H.Adj w v₈ ∨ H.Adj w v₉) := by
      intro w w' hww' hno_adj
      have hsub := hL2_sub hww'
      have hne1 : w ≠ v₁ := by rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ne12 hnd12 rfl 10 1 (by decide); exact ne12 hnd12 rfl 11 1 (by decide)]
      have hne2 : w ≠ v₂ := by rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ne12 hnd12 rfl 10 2 (by decide); exact ne12 hnd12 rfl 11 2 (by decide)]
      have hne3 : w ≠ v₃ := by rcases hww' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ne12 hnd12 rfl 10 3 (by decide); exact ne12 hnd12 rfl 11 3 (by decide)]
      have hle1 : (H.neighborFinset w ∩ {v₄, v₅}).card ≤ 1 := by
        by_contra hgt; have h2 : 1 < (H.neighborFinset w ∩ {v₄, v₅}).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
        have ha1 := (Finset.mem_inter.mp ha).1; have ha2 := (Finset.mem_inter.mp ha).2
        have hb1 := (Finset.mem_inter.mp hb).1; have hb2 := (Finset.mem_inter.mp hb).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha2 hb2
        rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
        · exact hab rfl
        · exact hno_both hv14 hv15 h45_ne hne1 ((mem_neighborFinset H w _).mp ha1) ((mem_neighborFinset H w _).mp hb1)
        · exact hno_both hv14 hv15 h45_ne hne1 ((mem_neighborFinset H w _).mp hb1) ((mem_neighborFinset H w _).mp ha1)
        · exact hab rfl
      have hle2 : (H.neighborFinset w ∩ {v₆, v₇}).card ≤ 1 := by
        by_contra hgt; have h2 : 1 < (H.neighborFinset w ∩ {v₆, v₇}).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
        have ha1 := (Finset.mem_inter.mp ha).1; have ha2 := (Finset.mem_inter.mp ha).2
        have hb1 := (Finset.mem_inter.mp hb).1; have hb2 := (Finset.mem_inter.mp hb).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha2 hb2
        rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
        · exact hab rfl
        · exact hno_both hv26 hv27 h67_ne hne2 ((mem_neighborFinset H w _).mp ha1) ((mem_neighborFinset H w _).mp hb1)
        · exact hno_both hv26 hv27 h67_ne hne2 ((mem_neighborFinset H w _).mp hb1) ((mem_neighborFinset H w _).mp ha1)
        · exact hab rfl
      have hle3 : (H.neighborFinset w ∩ {v₈, v₉}).card ≤ 1 := by
        by_contra hgt; have h2 : 1 < (H.neighborFinset w ∩ {v₈, v₉}).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
        have ha1 := (Finset.mem_inter.mp ha).1; have ha2 := (Finset.mem_inter.mp ha).2
        have hb1 := (Finset.mem_inter.mp hb).1; have hb2 := (Finset.mem_inter.mp hb).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha2 hb2
        rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl
        · exact hab rfl
        · exact hno_both hv38 hv39 h89_ne hne3 ((mem_neighborFinset H w _).mp ha1) ((mem_neighborFinset H w _).mp hb1)
        · exact hno_both hv38 hv39 h89_ne hne3 ((mem_neighborFinset H w _).mp hb1) ((mem_neighborFinset H w _).mp ha1)
        · exact hab rfl
      have hcov : H.neighborFinset w ⊆
          (H.neighborFinset w ∩ {v₄, v₅}) ∪ (H.neighborFinset w ∩ {v₆, v₇}) ∪ (H.neighborFinset w ∩ {v₈, v₉}) := by
        intro u hu
        have hmem := hsub hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, by simp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, by simp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, by simp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, by simp⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu, by simp⟩)
        · exact absurd ((mem_neighborFinset H _ _).mp hu) hno_adj
      have hsum : 3 ≤ (H.neighborFinset w ∩ {v₄, v₅}).card +
          (H.neighborFinset w ∩ {v₆, v₇}).card + (H.neighborFinset w ∩ {v₈, v₉}).card := by
        calc 3 = (H.neighborFinset w).card := by rw [card_neighborFinset_eq_degree, hreg w]
          _ ≤ ((H.neighborFinset w ∩ {v₄, v₅}) ∪ (H.neighborFinset w ∩ {v₆, v₇}) ∪ (H.neighborFinset w ∩ {v₈, v₉})).card :=
              Finset.card_le_card hcov
          _ ≤ ((H.neighborFinset w ∩ {v₄, v₅}) ∪ (H.neighborFinset w ∩ {v₆, v₇})).card +
              (H.neighborFinset w ∩ {v₈, v₉}).card := Finset.card_union_le _ _
          _ ≤ (H.neighborFinset w ∩ {v₄, v₅}).card + (H.neighborFinset w ∩ {v₆, v₇}).card +
              (H.neighborFinset w ∩ {v₈, v₉}).card := by linarith [Finset.card_union_le (H.neighborFinset w ∩ {v₄, v₅}) (H.neighborFinset w ∩ {v₆, v₇})]
      have hpos1 : (H.neighborFinset w ∩ {v₄, v₅}).Nonempty := Finset.card_pos.mp (by omega)
      have hpos2 : (H.neighborFinset w ∩ {v₆, v₇}).Nonempty := Finset.card_pos.mp (by omega)
      have hpos3 : (H.neighborFinset w ∩ {v₈, v₉}).Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨u, hu⟩ := hpos1; rw [Finset.mem_inter, mem_neighborFinset] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu.2 with rfl | rfl <;> [exact Or.inl hu.1; exact Or.inr hu.1]
      · obtain ⟨u, hu⟩ := hpos2; rw [Finset.mem_inter, mem_neighborFinset] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu.2 with rfl | rfl <;> [exact Or.inl hu.1; exact Or.inr hu.1]
      · obtain ⟨u, hu⟩ := hpos3; rw [Finset.mem_inter, mem_neighborFinset] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu.2 with rfl | rfl <;> [exact Or.inl hu.1; exact Or.inr hu.1]
    obtain ⟨hw1a, hw1b, hw1c⟩ := hpick3 (Or.inl ⟨rfl, rfl⟩) hw12
    obtain ⟨hw2a, hw2b, hw2c⟩ := hpick3 (Or.inr ⟨rfl, rfl⟩) (fun h => hw12 h.symm)
    rcases hw1a with h1 | h1 <;> rcases hw1b with h2 | h2 <;> rcases hw1c with h3 | h3
    · exact hcase_nonadj hnd12 hv14 hv15 hv26 hv27 hv38 hv39 h1 h2 h3 hw2a hw2b hw2c hw12
    · exact hcase_nonadj (nodup_map12 hnd12 rfl [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11] (by decide))
        hv14 hv15 hv26 hv27 hv39 hv38 h1 h2 h3 hw2a hw2b hw2c.symm hw12
    · exact hcase_nonadj (nodup_map12 hnd12 rfl [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11] (by decide))
        hv14 hv15 hv27 hv26 hv38 hv39 h1 h2 h3 hw2a hw2b.symm hw2c hw12
    · exact hcase_nonadj (nodup_map12 hnd12 rfl [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10, 11] (by decide))
        hv14 hv15 hv27 hv26 hv39 hv38 h1 h2 h3 hw2a hw2b.symm hw2c.symm hw12
    · exact hcase_nonadj (nodup_map12 hnd12 rfl [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11] (by decide))
        hv15 hv14 hv26 hv27 hv38 hv39 h1 h2 h3 hw2a.symm hw2b hw2c hw12
    · exact hcase_nonadj (nodup_map12 hnd12 rfl [0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11] (by decide))
        hv15 hv14 hv26 hv27 hv39 hv38 h1 h2 h3 hw2a.symm hw2b hw2c.symm hw12
    · exact hcase_nonadj (nodup_map12 hnd12 rfl [0, 1, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11] (by decide))
        hv15 hv14 hv27 hv26 hv38 hv39 h1 h2 h3 hw2a.symm hw2b.symm hw2c hw12
    · exact hcase_nonadj (nodup_map12 hnd12 rfl [0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 10, 11] (by decide))
        hv15 hv14 hv27 hv26 hv39 hv38 h1 h2 h3 hw2a.symm hw2b.symm hw2c.symm hw12

/-- Any `C_4`-free induced subgraph on `4` vertices has a vertex of induced degree `≤ 1`. -/
private theorem exists_deg_le_one_of_card4_c4Free {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] {Q4 : Finset W}
    (hQ4_card : Q4.card = 4)
    (hno_c4 : ∀ a ∈ Q4, ∀ b ∈ Q4, ∀ c ∈ Q4, ∀ d ∈ Q4,
      K.Adj a b → K.Adj b c → K.Adj c d → K.Adj d a → a ≠ c → b ≠ d → False) :
    ∃ q ∈ Q4, (K.neighborFinset q ∩ Q4).card ≤ 1 := by
  by_contra hall; push Not at hall
  obtain ⟨q₀, hq0⟩ := Finset.card_pos.mp (by omega : 0 < Q4.card)
  have hc3 : (Q4 \ {q₀}).card = 3 := by
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hq0, Finset.card_singleton, hQ4_card]
  obtain ⟨q₁, q₂, q₃, h12, h13, h23, heq3⟩ := Finset.card_eq_three.mp hc3
  have hq1_s : q₁ ∈ Q4 \ {q₀} := by rw [heq3]; simp
  have hq2_s : q₂ ∈ Q4 \ {q₀} := by rw [heq3]; simp
  have hq3_s : q₃ ∈ Q4 \ {q₀} := by rw [heq3]; simp
  have hq1 : q₁ ∈ Q4 := (Finset.mem_sdiff.mp hq1_s).1
  have hq2 : q₂ ∈ Q4 := (Finset.mem_sdiff.mp hq2_s).1
  have hq3 : q₃ ∈ Q4 := (Finset.mem_sdiff.mp hq3_s).1
  have h01 : q₀ ≠ q₁ := Ne.symm (by simpa using (Finset.mem_sdiff.mp hq1_s).2)
  have h02 : q₀ ≠ q₂ := Ne.symm (by simpa using (Finset.mem_sdiff.mp hq2_s).2)
  have h03 : q₀ ≠ q₃ := Ne.symm (by simpa using (Finset.mem_sdiff.mp hq3_s).2)
  have hQ4eq : Q4 = {q₀, q₁, q₂, q₃} := by
    ext x; constructor
    · intro hx
      by_cases hx0 : x = q₀; · simp [hx0]
      have : x ∈ Q4 \ {q₀} := Finset.mem_sdiff.mpr ⟨hx, by simp [hx0]⟩
      rw [heq3] at this; simp at this ⊢; exact Or.inr this
    · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hdeg2 : ∀ a b c d : W, a ∈ Q4 → Q4 = {a, b, c, d} →
      (K.Adj a b ∧ K.Adj a c) ∨ (K.Adj a b ∧ K.Adj a d) ∨ (K.Adj a c ∧ K.Adj a d) := by
    intro a b c d ha hEq
    have h2 := hall a ha
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (K.neighborFinset a ∩ Q4).card)
    rw [Finset.mem_inter, mem_neighborFinset, hEq] at hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu.2 with h1 | h1 | h1 | h1
    · rw [h1] at hu; exact absurd hu.1 (K.loopless.irrefl _)
    · rw [h1] at hu
      rcases hv.2 with h2 | h2 | h2 | h2
      · rw [h2] at hv; exact absurd hv.1 (K.loopless.irrefl _)
      · exact absurd (h1.trans h2.symm) huv
      · rw [h2] at hv; exact Or.inl ⟨hu.1, hv.1⟩
      · rw [h2] at hv; exact Or.inr (Or.inl ⟨hu.1, hv.1⟩)
    · rw [h1] at hu
      rcases hv.2 with h2 | h2 | h2 | h2
      · rw [h2] at hv; exact absurd hv.1 (K.loopless.irrefl _)
      · rw [h2] at hv; exact Or.inl ⟨hv.1, hu.1⟩
      · exact absurd (h1.trans h2.symm) huv
      · rw [h2] at hv; exact Or.inr (Or.inr ⟨hu.1, hv.1⟩)
    · rw [h1] at hu
      rcases hv.2 with h2 | h2 | h2 | h2
      · rw [h2] at hv; exact absurd hv.1 (K.loopless.irrefl _)
      · rw [h2] at hv; exact Or.inr (Or.inl ⟨hv.1, hu.1⟩)
      · rw [h2] at hv; exact Or.inr (Or.inr ⟨hv.1, hu.1⟩)
      · exact absurd (h1.trans h2.symm) huv
  have hclose4 : ∀ a b c d : W, a ∈ Q4 → b ∈ Q4 → c ∈ Q4 → d ∈ Q4 →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → Q4 = {a, b, c, d} →
      K.Adj a b → K.Adj a c → False := by
    intro a b c d ha hb hc hd hab' hac' had' hbc' hbd' hcd' hEq hab hac
    have hEq_d : Q4 = {d, a, b, c} := by rw [hEq]; ext x; simp; tauto
    rcases hdeg2 d a b c hd hEq_d with ⟨hda, hdb⟩ | ⟨hda, hdc⟩ | ⟨hdb, hdc⟩
    · by_cases hcb : K.Adj c b
      · exact hno_c4 a ha d hd b hb c hc hda.symm hdb hcb.symm hac.symm hab' hcd'.symm
      · by_cases hcd : K.Adj c d
        · exact hno_c4 a ha b hb d hd c hc hab hdb.symm hcd.symm hac.symm had' hbc'
        · have hsub : K.neighborFinset c ∩ Q4 ⊆ {a} := fun u hu => by
            rw [Finset.mem_inter, mem_neighborFinset, hEq] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            rcases hu.2 with h | h | h | h
            · exact h
            · rw [h] at hu; exact absurd hu.1 hcb
            · rw [h] at hu; exact absurd hu.1 (K.loopless.irrefl _)
            · rw [h] at hu; exact absurd hu.1 hcd
          have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle; have := hall c hc; omega
    · by_cases hbc : K.Adj b c
      · exact hno_c4 a ha d hd c hc b hb hda.symm hdc hbc.symm hab.symm hac' hbd'.symm
      · by_cases hbd : K.Adj b d
        · exact hno_c4 a ha c hc d hd b hb hac hdc.symm hbd.symm hab.symm had' hbc'.symm
        · have hsub : K.neighborFinset b ∩ Q4 ⊆ {a} := fun u hu => by
            rw [Finset.mem_inter, mem_neighborFinset, hEq] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
            rcases hu.2 with h | h | h | h
            · exact h
            · rw [h] at hu; exact absurd hu.1 (K.loopless.irrefl _)
            · rw [h] at hu; exact absurd hu.1 hbc
            · rw [h] at hu; exact absurd hu.1 hbd
          have hle := Finset.card_le_card hsub; rw [Finset.card_singleton] at hle; have := hall b hb; omega
    · exact hno_c4 a ha b hb d hd c hc hab hdb.symm hdc hac.symm had' hbc'
  rcases hdeg2 q₀ q₁ q₂ q₃ hq0 hQ4eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hclose4 q₀ q₁ q₂ q₃ hq0 hq1 hq2 hq3 h01 h02 h03 h12 h13 h23 hQ4eq h1 h2
  · exact hclose4 q₀ q₁ q₃ q₂ hq0 hq1 hq3 hq2 h01 h03 h02 h13 h12 h23.symm (by rw [hQ4eq]; ext x; simp; tauto) h1 h2
  · exact hclose4 q₀ q₂ q₃ q₁ hq0 hq2 hq3 hq1 h02 h03 h01 h23 h12.symm h13.symm (by rw [hQ4eq]; ext x; simp; tauto) h1 h2

set_option maxHeartbeats 1600000 in
/-- **Helper for `|V| = 12` Cubic Triangle-Containing Case (`H / T` on 10 vertices, Zero `sorry`s):**
In any 10-vertex 3-regular graph `K` with distinguished vertex `r`, if `K - {r}` is `C_4`-free,
then `K` contains a cycle of length `3`, `6`, or `7` passing through `r`! -/
private theorem no_contracted_cubic_card10 {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (r : W)
    (h10 : Fintype.card W = 10) (hreg : ∀ v : W, K.degree v = 3)
    (hno_c4_off : ∀ a b c d : W, K.Adj a b → K.Adj b c → K.Adj c d → K.Adj d a →
      a ≠ c → b ≠ d → a ≠ r → b ≠ r → c ≠ r → d ≠ r → False)
    (hno_367 : ∀ p : K.Walk r r, p.IsCycle → p.length ≠ 3 ∧ p.length ≠ 6 ∧ p.length ≠ 7) :
    False := by
  have hNr_card : (K.neighborFinset r).card = 3 := by rw [card_neighborFinset_eq_degree, hreg]
  obtain ⟨v₁, v₂, v₃, h12_ne, h13_ne, h23_ne, hNr_eq⟩ := Finset.card_eq_three.mp hNr_card
  have hr1 : K.Adj r v₁ := (mem_neighborFinset K r v₁).mp (by rw [hNr_eq]; simp)
  have hr2 : K.Adj r v₂ := (mem_neighborFinset K r v₂).mp (by rw [hNr_eq]; simp)
  have hr3 : K.Adj r v₃ := (mem_neighborFinset K r v₃).mp (by rw [hNr_eq]; simp)
  -- {v₁, v₂, v₃} is independent (else C_3 through r)
  have hno12 : ¬ K.Adj v₁ v₂ := fun h => by
    obtain ⟨p, hp, hlen⟩ := exists_cycle_three_through hr1 h hr2.symm
    exact (hno_367 p hp).1 hlen
  have hno13 : ¬ K.Adj v₁ v₃ := fun h => by
    obtain ⟨p, hp, hlen⟩ := exists_cycle_three_through hr1 h hr3.symm
    exact (hno_367 p hp).1 hlen
  have hno23 : ¬ K.Adj v₂ v₃ := fun h => by
    obtain ⟨p, hp, hlen⟩ := exists_cycle_three_through hr2 h hr3.symm
    exact (hno_367 p hp).1 hlen
  -- N(vᵢ) \ {r} has card 2 and is disjoint from {r, v₁, v₂, v₃}
  have hex2 : ∀ u : W, K.Adj r u → ∃ a b : W, a ≠ b ∧ K.neighborFinset u = {r, a, b} ∧ K.Adj u a ∧ K.Adj u b := by
    intro u hru
    have hc : (K.neighborFinset u \ {r}).card = 2 := by
      have hmem : r ∈ K.neighborFinset u := (mem_neighborFinset K u _).mpr hru.symm
      rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hmem, Finset.card_singleton,
        card_neighborFinset_eq_degree, hreg]
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hc
    have hua : K.Adj u a := (mem_neighborFinset K u a).mp (Finset.mem_sdiff.mp (by rw [heq]; simp)).1
    have hub : K.Adj u b := (mem_neighborFinset K u b).mp (Finset.mem_sdiff.mp (by rw [heq]; simp)).1
    refine ⟨a, b, hab, ?_, hua, hub⟩
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases hwr : w = r
      · exact Or.inl hwr
      · have hws : w ∈ K.neighborFinset u \ {r} := Finset.mem_sdiff.mpr ⟨hw, by simp [hwr]⟩
        rw [heq] at hws; simp at hws; exact Or.inr hws
    · rintro (rfl | rfl | rfl)
      · exact (mem_neighborFinset K u _).mpr hru.symm
      · exact (mem_neighborFinset K u _).mpr hua
      · exact (mem_neighborFinset K u _).mpr hub
  -- Subcase 2b helper: given two of {v₁, v₂, v₃} share a neighbor v₄ ≠ r!
  have hcase_c4_through_r : ∀ {p₁ p₂ p₃ v₄ : W},
      ([r, p₁, p₂, p₃] : List W).Nodup →
      K.Adj r p₁ → K.Adj r p₂ → K.Adj r p₃ →
      ¬ K.Adj p₁ p₂ → ¬ K.Adj p₁ p₃ → ¬ K.Adj p₂ p₃ →
      v₄ ≠ r → K.Adj p₁ v₄ → K.Adj p₂ v₄ → False := by
    intro p₁ p₂ p₃ v₄ hnd4 hp1 hp2 hp3 hnp12 hnp13 hnp23 hv4r h14 h24
    have h4_ne1 : v₄ ≠ p₁ := h14.ne.symm
    have h4_ne2 : v₄ ≠ p₂ := h24.ne.symm
    have h4_ne3 : v₄ ≠ p₃ := fun h => by subst h; exact hnp13 h14
    -- First rule out p₃ ~ v₄!
    have hno34 : ¬ K.Adj p₃ v₄ := by
      intro h34
      have hN4 : K.neighborFinset v₄ = {p₁, p₂, p₃} := by
        have hsub : {p₁, p₂, p₃} ⊆ K.neighborFinset v₄ := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact (mem_neighborFinset K v₄ _).mpr h14.symm
          · exact (mem_neighborFinset K v₄ _).mpr h24.symm
          · exact (mem_neighborFinset K v₄ _).mpr h34.symm
        have hc : ({p₁, p₂, p₃} : Finset W).card = 3 := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true] at hnd4
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hnd4.2.2]
          · simp [hnd4.2.1.1, hnd4.2.1.2]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg v₄, hc])).symm
      -- Q = univ \ {r, p₁, p₂, p₃, v₄} has card 5, receives ≤ 3 edges from {p₁, p₂, p₃}, so sum deg_Q ≥ 12!
      let S5 : Finset W := {r, p₁, p₂, p₃, v₄}
      let Q : Finset W := Finset.univ \ S5
      have hS5_nd : ([r, p₁, p₂, p₃, v₄] : List W).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hnd4 ⊢
        exact ⟨⟨hnd4.1.1, hnd4.1.2.1, hnd4.1.2.2, hv4r.symm⟩,
          ⟨hnd4.2.1.1, hnd4.2.1.2, h4_ne1.symm⟩, ⟨hnd4.2.2, h4_ne2.symm⟩, h4_ne3.symm⟩
      have hS5_card : S5.card = 5 := by
        have hEq : S5 = ([r, p₁, p₂, p₃, v₄] : List W).toFinset := by ext x; simp [S5]
        rw [hEq, List.toFinset_card_of_nodup hS5_nd]; rfl
      have hQ_card : Q.card = 5 := by
        simp only [Q]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h10, hS5_card]
      -- Each of p₁, p₂, p₃ has 1 neighbor outside {r, v₄}, so ∑_{q ∈ Q} |N(q) ∩ S5| ≤ 3
      have hcross : ∑ q ∈ Q, (K.neighborFinset q ∩ S5).card ≤ 3 := by
        have hbij : ∑ q ∈ Q, (K.neighborFinset q ∩ S5).card = ∑ s ∈ S5, (K.neighborFinset s ∩ Q).card := by
          have h1 : ∀ A B : Finset W, ∑ a ∈ A, (K.neighborFinset a ∩ B).card =
              ((A ×ˢ B).filter fun p => K.Adj p.1 p.2).card := by
            intro A B
            rw [Finset.card_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext b; simp [mem_neighborFinset, and_comm]
          rw [h1 Q S5, h1 S5 Q]
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
          · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩
        rw [hbij]
        have hrQ : (K.neighborFinset r ∩ Q).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu; rw [Finset.mem_inter, mem_neighborFinset] at hu
          have hmem : u ∈ ({p₁, p₂, p₃} : Finset W) := by
            have : u ∈ K.neighborFinset r := (mem_neighborFinset K r u).mpr hu.1
            have hNr' : K.neighborFinset r = {p₁, p₂, p₃} := by
              have hsub : {p₁, p₂, p₃} ⊆ K.neighborFinset r := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact (mem_neighborFinset K r _).mpr hp1
                · exact (mem_neighborFinset K r _).mpr hp2
                · exact (mem_neighborFinset K r _).mpr hp3
              have hc : ({p₁, p₂, p₃} : Finset W).card = 3 := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, not_false_eq_true, and_true] at hnd4
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hnd4.2.2]
                · simp [hnd4.2.1.1, hnd4.2.1.2]
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg r, hc])).symm
            rwa [hNr'] at this
          have : u ∈ S5 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; rcases hmem with rfl | rfl | rfl <;> simp [S5]
          exact (Finset.mem_sdiff.mp hu.2).2 this
        have h4Q : (K.neighborFinset v₄ ∩ Q).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu; rw [Finset.mem_inter, hN4] at hu
          have : u ∈ S5 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu.1 with rfl | rfl | rfl <;> simp [S5]
          exact (Finset.mem_sdiff.mp hu.2).2 this
        have hpiQ : ∀ u : W, K.Adj r u → K.Adj u v₄ → (K.neighborFinset u ∩ Q).card ≤ 1 := by
          intro u hru hu4
          have hsub : {r, v₄} ⊆ K.neighborFinset u \ Q := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset K u _).mpr hru.symm, fun h => (Finset.mem_sdiff.mp h).2 (by simp [S5])⟩
            · exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset K u _).mpr hu4, fun h => (Finset.mem_sdiff.mp h).2 (by simp [S5])⟩
          have hc2 : 2 ≤ (K.neighborFinset u \ Q).card := by
            calc 2 = ({r, v₄} : Finset W).card := by rw [Finset.card_pair hv4r.symm]
              _ ≤ (K.neighborFinset u \ Q).card := Finset.card_le_card hsub
          have hadd := Finset.card_sdiff_add_card_inter (K.neighborFinset u) Q
          rw [card_neighborFinset_eq_degree, hreg u] at hadd; omega
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hS5_nd
        have hsumS5 : ∑ s ∈ S5, (K.neighborFinset s ∩ Q).card =
            (K.neighborFinset r ∩ Q).card + (K.neighborFinset p₁ ∩ Q).card +
            (K.neighborFinset p₂ ∩ Q).card + (K.neighborFinset p₃ ∩ Q).card +
            (K.neighborFinset v₄ ∩ Q).card := by
          simp only [S5]
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · omega
          · simp [hS5_nd.2.2.2]
          · simp [hS5_nd.2.2.1.1, hS5_nd.2.2.1.2]
          · simp [hS5_nd.2.1.1, hS5_nd.2.1.2.1, hS5_nd.2.1.2.2]
          · simp [hS5_nd.1.1, hS5_nd.1.2.1, hS5_nd.1.2.2.1, hS5_nd.1.2.2.2]
        rw [hsumS5, hrQ, h4Q]
        have := hpiQ p₁ hp1 h14; have := hpiQ p₂ hp2 h24; have := hpiQ p₃ hp3 h34; omega
      -- Therefore ∑_{q ∈ Q} |N(q) ∩ Q| ≥ 5 * 3 - 3 = 12
      have hsumQ : 12 ≤ ∑ q ∈ Q, (K.neighborFinset q ∩ Q).card := by
        have hpart : ∀ q ∈ Q, (K.neighborFinset q ∩ Q).card + (K.neighborFinset q ∩ S5).card = 3 := by
          intro q _
          have hdisj : Disjoint (K.neighborFinset q ∩ Q) (K.neighborFinset q ∩ S5) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 (Finset.mem_inter.mp hx2).2
          have hun : (K.neighborFinset q ∩ Q) ∪ (K.neighborFinset q ∩ S5) = K.neighborFinset q := by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Q, Finset.mem_sdiff, Finset.mem_univ, true_and]
            tauto
          rw [← Finset.card_union_of_disjoint hdisj, hun, card_neighborFinset_eq_degree, hreg q]
        have htot : ∑ q ∈ Q, ((K.neighborFinset q ∩ Q).card + (K.neighborFinset q ∩ S5).card) = 15 := by
          rw [Finset.sum_congr rfl hpart, Finset.sum_const, hQ_card]; rfl
        rw [Finset.sum_add_distrib] at htot; omega
      -- Since each q ∈ Q has deg_Q(q) ≤ 3, at least TWO vertices a, b ∈ Q have deg_Q = 3!
      have hex_ab : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ (K.neighborFinset a ∩ Q).card = 3 ∧ (K.neighborFinset b ∩ Q).card = 3 := by
        let D3 : Finset W := Q.filter fun q => (K.neighborFinset q ∩ Q).card = 3
        have hge2 : 2 ≤ D3.card := by
          by_contra hlt
          have hle1 : D3.card ≤ 1 := by omega
          have hsum_le : ∑ q ∈ Q, (K.neighborFinset q ∩ Q).card ≤ 3 * D3.card + 2 * (Q \ D3).card := by
            have hsp : ∑ q ∈ Q, (K.neighborFinset q ∩ Q).card =
                ∑ q ∈ D3, (K.neighborFinset q ∩ Q).card + ∑ q ∈ Q \ D3, (K.neighborFinset q ∩ Q).card := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
            rw [hsp]
            have h1 : ∑ q ∈ D3, (K.neighborFinset q ∩ Q).card ≤ 3 * D3.card := by
              calc ∑ q ∈ D3, (K.neighborFinset q ∩ Q).card ≤ ∑ _q ∈ D3, 3 := Finset.sum_le_sum fun q hq => by
                    rw [(Finset.mem_filter.mp hq).2]
                _ = 3 * D3.card := by simp [mul_comm]
            have h2 : ∑ q ∈ Q \ D3, (K.neighborFinset q ∩ Q).card ≤ 2 * (Q \ D3).card := by
              calc ∑ q ∈ Q \ D3, (K.neighborFinset q ∩ Q).card ≤ ∑ _q ∈ Q \ D3, 2 := Finset.sum_le_sum fun q hq => by
                    have hqQ := (Finset.mem_sdiff.mp hq).1
                    have hqnot := (Finset.mem_sdiff.mp hq).2
                    have hle3 : (K.neighborFinset q ∩ Q).card ≤ 3 := by
                      calc (K.neighborFinset q ∩ Q).card ≤ (K.neighborFinset q).card := Finset.card_le_card Finset.inter_subset_left
                        _ = 3 := by rw [card_neighborFinset_eq_degree, hreg q]
                    have hne3 : (K.neighborFinset q ∩ Q).card ≠ 3 := fun h => hqnot (Finset.mem_filter.mpr ⟨hqQ, h⟩)
                    omega
                _ = 2 * (Q \ D3).card := by simp [mul_comm]
            omega
          have hcard_sdiff : (Q \ D3).card = 5 - D3.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hQ_card]
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < D3.card)
        exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1, hab,
          (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
      obtain ⟨a, haQ, b, hbQ, hab_ne, ha3, hb3⟩ := hex_ab
      have hQ'_card : (Q \ {a, b}).card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption),
          Finset.card_pair hab_ne, hQ_card]
      obtain ⟨c, d, e, hcd, hce, hde, hQ'_eq⟩ := Finset.card_eq_three.mp hQ'_card
      have hcQ : c ∈ Q := (Finset.mem_sdiff.mp (by rw [hQ'_eq]; simp)).1
      have hdQ : d ∈ Q := (Finset.mem_sdiff.mp (by rw [hQ'_eq]; simp)).1
      have heQ : e ∈ Q := (Finset.mem_sdiff.mp (by rw [hQ'_eq]; simp)).1
      have hq_ner : ∀ q ∈ Q, q ≠ r := fun q hq h => (Finset.mem_sdiff.mp hq).2 (h ▸ by simp [S5])
      have hQ_sub : ∀ q ∈ Q, q = a ∨ q = b ∨ q = c ∨ q = d ∨ q = e := by
        intro q hq
        by_cases hqab : q = a ∨ q = b
        · rcases hqab with rfl | rfl <;> simp
        · push Not at hqab
          have : q ∈ Q \ {a, b} := Finset.mem_sdiff.mpr ⟨hq, by simp [hqab.1, hqab.2]⟩
          rw [hQ'_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> simp
      have hc_sdiff : c ∈ Q \ {a, b} := by rw [hQ'_eq]; simp
      have hd_sdiff : d ∈ Q \ {a, b} := by rw [hQ'_eq]; simp
      have he_sdiff : e ∈ Q \ {a, b} := by rw [hQ'_eq]; simp
      have hc_notab : c ≠ a ∧ c ≠ b := by simpa using (Finset.mem_sdiff.mp hc_sdiff).2
      have hd_notab : d ≠ a ∧ d ≠ b := by simpa using (Finset.mem_sdiff.mp hd_sdiff).2
      have he_notab : e ≠ a ∧ e ≠ b := by simpa using (Finset.mem_sdiff.mp he_sdiff).2
      by_cases hab : K.Adj a b
      · -- a ~ b: each of a, b has 2 neighbors in {c, d, e}
        have ha_in : (K.neighborFinset a ∩ {c, d, e}).card = 2 := by
          have hEq : K.neighborFinset a ∩ {c, d, e} = (K.neighborFinset a ∩ Q) \ {b} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx, h | h | h⟩ <;> rw [h] at hx ⊢
              · exact ⟨⟨hx, hcQ⟩, hc_notab.2⟩
              · exact ⟨⟨hx, hdQ⟩, hd_notab.2⟩
              · exact ⟨⟨hx, heQ⟩, he_notab.2⟩
            · rintro ⟨⟨hx, hxQ⟩, hxb⟩
              refine ⟨hx, ?_⟩
              rcases hQ_sub x hxQ with h | h | h | h | h
              · rw [h] at hx; exact absurd ((mem_neighborFinset K a a).mp hx) (K.loopless.irrefl _)
              · exact absurd h hxb
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
          rw [hEq, Finset.card_sdiff, Finset.singleton_inter_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset K a b).mpr hab, hbQ⟩),
            Finset.card_singleton, ha3]
        have hb_in : (K.neighborFinset b ∩ {c, d, e}).card = 2 := by
          have hEq : K.neighborFinset b ∩ {c, d, e} = (K.neighborFinset b ∩ Q) \ {a} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx, h | h | h⟩ <;> rw [h] at hx ⊢
              · exact ⟨⟨hx, hcQ⟩, hc_notab.1⟩
              · exact ⟨⟨hx, hdQ⟩, hd_notab.1⟩
              · exact ⟨⟨hx, heQ⟩, he_notab.1⟩
            · rintro ⟨⟨hx, hxQ⟩, hxa⟩
              refine ⟨hx, ?_⟩
              rcases hQ_sub x hxQ with h | h | h | h | h
              · exact absurd h hxa
              · rw [h] at hx; exact absurd ((mem_neighborFinset K b b).mp hx) (K.loopless.irrefl _)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
          rw [hEq, Finset.card_sdiff, Finset.singleton_inter_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset K b a).mpr hab.symm, haQ⟩),
            Finset.card_singleton, hb3]
        -- Helper: given N_Q(a) = {b, x, y} and N_Q(b) = {a, x, z} (with {x, y, z} = {c, d, e})
        have hstep_adj : ∀ {x y z : W}, x ∈ Q → y ∈ Q → z ∈ Q →
            x ≠ y → x ≠ z → y ≠ z →
            ({x, y, z} : Finset W) = {c, d, e} →
            K.Adj a x → K.Adj a y → ¬ K.Adj a z →
            K.Adj b x → K.Adj b z → ¬ K.Adj b y → False := by
          intro x y z hxQ hyQ hzQ hxy hxz hyz hxyz hax hay hnaz hbx hbz hnby
          have hax_ne : a ≠ x := hax.ne; have hay_ne : a ≠ y := hay.ne
          have hbx_ne : b ≠ x := hbx.ne; have hbz_ne : b ≠ z := hbz.ne
          have haz_ne : a ≠ z := fun h => by
            have hz_notab : z ≠ a ∧ z ≠ b := by
              have : z ∈ ({c, d, e} : Finset W) := by rw [← hxyz]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl <;> assumption
            exact hz_notab.1 h.symm
          have hby_ne : b ≠ y := fun h => by
            have hy_notab : y ≠ a ∧ y ≠ b := by
              have : y ∈ ({c, d, e} : Finset W) := by rw [← hxyz]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl <;> assumption
            exact hy_notab.2 h.symm
          -- y and z cannot BOTH have deg_Q ≤ 1 (else ∑_{q ∈ Q} deg_Q ≤ 3 + 3 + 3 + 1 + 1 = 11 < 12!)
          have hge2_yz : 2 ≤ (K.neighborFinset y ∩ Q).card ∨ 2 ≤ (K.neighborFinset z ∩ Q).card := by
            by_contra hno; push Not at hno
            have hQeq : Q = {a, b, x, y, z} := by
              ext q; constructor
              · intro hq
                rcases hQ_sub q hq with h | h | h | h | h
                · simp [h]
                · simp [h]
                · have hmem : q ∈ ({x, y, z} : Finset W) := by rw [h, hxyz]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                  rcases hmem with rfl | rfl | rfl <;> simp
                · have hmem : q ∈ ({x, y, z} : Finset W) := by rw [h, hxyz]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                  rcases hmem with rfl | rfl | rfl <;> simp
                · have hmem : q ∈ ({x, y, z} : Finset W) := by rw [h, hxyz]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                  rcases hmem with rfl | rfl | rfl <;> simp
              · intro hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
            have hle_sum : ∑ q ∈ Q, (K.neighborFinset q ∩ Q).card ≤
                (K.neighborFinset a ∩ Q).card + (K.neighborFinset b ∩ Q).card +
                (K.neighborFinset x ∩ Q).card + (K.neighborFinset y ∩ Q).card +
                (K.neighborFinset z ∩ Q).card := by
              let f : W → ℕ := fun q => (K.neighborFinset q ∩ Q).card
              change ∑ q ∈ Q, f q ≤ f a + f b + f x + f y + f z
              rw [hQeq]
              have hsum_ins : ∀ (u : W) (s : Finset W), ∑ q ∈ insert u s, f q ≤ f u + ∑ q ∈ s, f q := by
                intro u s; by_cases h : u ∈ s
                · rw [Finset.insert_eq_of_mem h]; omega
                · rw [Finset.sum_insert h]
              have h1 := hsum_ins a {b, x, y, z}
              have h2 := hsum_ins b {x, y, z}
              have h3 := hsum_ins x {y, z}
              have h4 := hsum_ins y {z}
              simp only [Finset.sum_singleton] at h4
              omega
            have hx3 : (K.neighborFinset x ∩ Q).card ≤ 3 := by
              calc (K.neighborFinset x ∩ Q).card ≤ (K.neighborFinset x).card := Finset.card_le_card Finset.inter_subset_left
                _ = 3 := by rw [card_neighborFinset_eq_degree, hreg x]
            omega
          -- If deg_Q(y) ≥ 2, y has a neighbor in Q \ {a} ⊆ {x, z} (since ¬ b ~ y)!
          rcases hge2_yz with hy2 | hz2
          · have hy_pos : ((K.neighborFinset y ∩ Q) \ {a}).Nonempty := by
              apply Finset.card_pos.mp
              rw [Finset.card_sdiff, Finset.singleton_inter_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset K y a).mpr hay.symm, haQ⟩),
                Finset.card_singleton]; omega
            obtain ⟨u, hu⟩ := hy_pos
            have huy : K.Adj y u := (mem_neighborFinset K y u).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
            have huQ : u ∈ Q := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2
            have hua : u ≠ a := by simpa using (Finset.mem_sdiff.mp hu).2
            have hu_in : u = x ∨ u = z := by
              have hu3 : u ∈ ({x, y, z} : Finset W) := by
                rw [hxyz]
                rcases hQ_sub u huQ with rfl | rfl | rfl | rfl | rfl
                · exact absurd rfl hua
                · exact absurd huy.symm hnby
                · simp
                · simp
                · simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu3
              rcases hu3 with h | h | h
              · exact Or.inl h
              · rw [h] at huy; exact absurd huy (K.loopless.irrefl _)
              · exact Or.inr h
            rcases hu_in with h | h
            · rw [h] at huy
              exact hno_c4_off a y x b hay huy hbx.symm hab.symm hax_ne hby_ne.symm
                (hq_ner a haQ) (hq_ner y hyQ) (hq_ner x hxQ) (hq_ner b hbQ)
            · rw [h] at huy
              exact hno_c4_off a y z b hay huy hbz.symm hab.symm haz_ne hby_ne.symm
                (hq_ner a haQ) (hq_ner y hyQ) (hq_ner z hzQ) (hq_ner b hbQ)
          · have hz_pos : ((K.neighborFinset z ∩ Q) \ {b}).Nonempty := by
              apply Finset.card_pos.mp
              rw [Finset.card_sdiff, Finset.singleton_inter_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset K z b).mpr hbz.symm, hbQ⟩),
                Finset.card_singleton]; omega
            obtain ⟨u, hu⟩ := hz_pos
            have huz : K.Adj z u := (mem_neighborFinset K z u).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).1
            have huQ : u ∈ Q := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hu).1).2
            have hub : u ≠ b := by simpa using (Finset.mem_sdiff.mp hu).2
            have hu_in : u = x ∨ u = y := by
              have hu3 : u ∈ ({x, y, z} : Finset W) := by
                rw [hxyz]
                rcases hQ_sub u huQ with rfl | rfl | rfl | rfl | rfl
                · exact absurd huz.symm hnaz
                · exact absurd rfl hub
                · simp
                · simp
                · simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu3
              rcases hu3 with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · rw [h] at huz; exact absurd huz (K.loopless.irrefl _)
            rcases hu_in with h | h
            · rw [h] at huz
              exact hno_c4_off b z x a hbz huz hax.symm hab hbx_ne haz_ne.symm
                (hq_ner b hbQ) (hq_ner z hzQ) (hq_ner x hxQ) (hq_ner a haQ)
            · rw [h] at huz
              exact hno_c4_off b z y a hbz huz hay.symm hab hby_ne haz_ne.symm
                (hq_ner b hbQ) (hq_ner z hzQ) (hq_ner y hyQ) (hq_ner a haQ)
        -- Split on which 2 of {c, d, e} are adjacent to a and to b
        have ha_cases : (K.Adj a c ∧ K.Adj a d ∧ ¬ K.Adj a e) ∨ (K.Adj a c ∧ K.Adj a e ∧ ¬ K.Adj a d) ∨ (K.Adj a d ∧ K.Adj a e ∧ ¬ K.Adj a c) := by
          by_cases hac : K.Adj a c <;> by_cases had : K.Adj a d <;> by_cases hae : K.Adj a e
          · have hsub : {c, d, e} ⊆ K.neighborFinset a ∩ {c, d, e} := by
              intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;>
                exact Finset.mem_inter.mpr ⟨(mem_neighborFinset K a _).mpr (by assumption), by simp⟩
            have hc3 : ({c, d, e} : Finset W).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hde]
              · simp [hcd, hce]
            have := Finset.card_le_card hsub; omega
          · exact Or.inl ⟨hac, had, hae⟩
          · exact Or.inr (Or.inl ⟨hac, hae, had⟩)
          · have hsub : K.neighborFinset a ∩ {c, d, e} ⊆ {c} := fun u hu => by
              rw [Finset.mem_inter, mem_neighborFinset] at hu; simp at hu ⊢
              rcases hu.2 with rfl | rfl | rfl
              · rfl
              · exact absurd hu.1 had
              · exact absurd hu.1 hae
            have := Finset.card_le_card hsub; simp at this; omega
          · exact Or.inr (Or.inr ⟨had, hae, hac⟩)
          · have hsub : K.neighborFinset a ∩ {c, d, e} ⊆ {d} := fun u hu => by
              rw [Finset.mem_inter, mem_neighborFinset] at hu; simp at hu ⊢
              rcases hu.2 with rfl | rfl | rfl
              · exact absurd hu.1 hac
              · rfl
              · exact absurd hu.1 hae
            have := Finset.card_le_card hsub; simp at this; omega
          · have hsub : K.neighborFinset a ∩ {c, d, e} ⊆ {e} := fun u hu => by
              rw [Finset.mem_inter, mem_neighborFinset] at hu; simp at hu ⊢
              rcases hu.2 with rfl | rfl | rfl
              · exact absurd hu.1 hac
              · exact absurd hu.1 had
              · rfl
            have := Finset.card_le_card hsub; simp at this; omega
          · have hsub : K.neighborFinset a ∩ {c, d, e} = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rw [Finset.mem_inter, mem_neighborFinset] at hu; simp at hu
              rcases hu.2 with rfl | rfl | rfl
              · exact hac hu.1
              · exact had hu.1
              · exact hae hu.1
            rw [hsub] at ha_in; simp at ha_in
        have hb_cases : (K.Adj b c ∧ K.Adj b d ∧ ¬ K.Adj b e) ∨ (K.Adj b c ∧ K.Adj b e ∧ ¬ K.Adj b d) ∨ (K.Adj b d ∧ K.Adj b e ∧ ¬ K.Adj b c) := by
          by_cases hbc : K.Adj b c <;> by_cases hbd : K.Adj b d <;> by_cases hbe : K.Adj b e
          · have hsub : {c, d, e} ⊆ K.neighborFinset b ∩ {c, d, e} := by
              intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;>
                exact Finset.mem_inter.mpr ⟨(mem_neighborFinset K b _).mpr (by assumption), by simp⟩
            have hc3 : ({c, d, e} : Finset W).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hde]
              · simp [hcd, hce]
            have := Finset.card_le_card hsub; omega
          · exact Or.inl ⟨hbc, hbd, hbe⟩
          · exact Or.inr (Or.inl ⟨hbc, hbe, hbd⟩)
          · have hsub : K.neighborFinset b ∩ {c, d, e} ⊆ {c} := fun u hu => by
              rw [Finset.mem_inter, mem_neighborFinset] at hu; simp at hu ⊢
              rcases hu.2 with rfl | rfl | rfl
              · rfl
              · exact absurd hu.1 hbd
              · exact absurd hu.1 hbe
            have := Finset.card_le_card hsub; simp at this; omega
          · exact Or.inr (Or.inr ⟨hbd, hbe, hbc⟩)
          · have hsub : K.neighborFinset b ∩ {c, d, e} ⊆ {d} := fun u hu => by
              rw [Finset.mem_inter, mem_neighborFinset] at hu; simp at hu ⊢
              rcases hu.2 with rfl | rfl | rfl
              · exact absurd hu.1 hbc
              · rfl
              · exact absurd hu.1 hbe
            have := Finset.card_le_card hsub; simp at this; omega
          · have hsub : K.neighborFinset b ∩ {c, d, e} ⊆ {e} := fun u hu => by
              rw [Finset.mem_inter, mem_neighborFinset] at hu; simp at hu ⊢
              rcases hu.2 with rfl | rfl | rfl
              · exact absurd hu.1 hbc
              · exact absurd hu.1 hbd
              · rfl
            have := Finset.card_le_card hsub; simp at this; omega
          · have hsub : K.neighborFinset b ∩ {c, d, e} = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
              rw [Finset.mem_inter, mem_neighborFinset] at hu; simp at hu
              rcases hu.2 with rfl | rfl | rfl
              · exact hbc hu.1
              · exact hbd hu.1
              · exact hbe hu.1
            rw [hsub] at hb_in; simp at hb_in
        rcases ha_cases with ⟨hac, had, hnae⟩ | ⟨hac, hae, hnad⟩ | ⟨had, hae, hnac⟩ <;>
          rcases hb_cases with ⟨hbc, hbd, hnbe⟩ | ⟨hbc, hbe, hnbd⟩ | ⟨hbd, hbe, hnbc⟩
        · exact hno_c4_off a c b d hac hbc.symm hbd had.symm hab_ne hcd (hq_ner a haQ) (hq_ner c hcQ) (hq_ner b hbQ) (hq_ner d hdQ)
        · exact hstep_adj hcQ hdQ heQ hcd hce hde rfl hac had hnae hbc hbe hnbd
        · exact hstep_adj hdQ hcQ heQ hcd.symm hde hce (by ext x; simp; tauto) had hac hnae hbd hbe hnbc
        · exact hstep_adj hcQ heQ hdQ hce hcd hde.symm (by ext x; simp; tauto) hac hae hnad hbc hbd hnbe
        · exact hno_c4_off a c b e hac hbc.symm hbe hae.symm hab_ne hce (hq_ner a haQ) (hq_ner c hcQ) (hq_ner b hbQ) (hq_ner e heQ)
        · exact hstep_adj heQ hcQ hdQ hce.symm hde.symm hcd (by ext x; simp; tauto) hae hac hnad hbe hbd hnbc
        · exact hstep_adj hdQ heQ hcQ hde hcd.symm hce.symm (by ext x; simp; tauto) had hae hnac hbd hbc hnbe
        · exact hstep_adj heQ hdQ hcQ hde.symm hce.symm hcd.symm (by ext x; simp; tauto) hae had hnac hbe hbc hnbd
        · exact hno_c4_off a d b e had hbd.symm hbe hae.symm hab_ne hde (hq_ner a haQ) (hq_ner d hdQ) (hq_ner b hbQ) (hq_ner e heQ)
      · -- ¬ a ~ b: BOTH a and b have ALL 3 neighbors in {c, d, e} -> C_4 a - c - b - d - a!
        have ha_eq : K.neighborFinset a ∩ Q = {c, d, e} := by
          apply Finset.eq_of_subset_of_card_le
          · intro u hu; rw [Finset.mem_inter, mem_neighborFinset] at hu
            rcases hQ_sub u hu.2 with rfl | rfl | rfl | rfl | rfl
            · exact absurd hu.1 (K.loopless.irrefl _)
            · exact absurd hu.1 hab
            · simp
            · simp
            · simp
          · rw [ha3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hde]
            · simp [hcd, hce]
        have hb_eq : K.neighborFinset b ∩ Q = {c, d, e} := by
          apply Finset.eq_of_subset_of_card_le
          · intro u hu; rw [Finset.mem_inter, mem_neighborFinset] at hu
            rcases hQ_sub u hu.2 with rfl | rfl | rfl | rfl | rfl
            · exact absurd hu.1.symm hab
            · exact absurd hu.1 (K.loopless.irrefl _)
            · simp
            · simp
            · simp
          · rw [hb3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hde]
            · simp [hcd, hce]
        have hac : K.Adj a c := (mem_neighborFinset K a c).mp (Finset.mem_inter.mp (by rw [ha_eq]; simp)).1
        have had : K.Adj a d := (mem_neighborFinset K a d).mp (Finset.mem_inter.mp (by rw [ha_eq]; simp)).1
        have hbc : K.Adj b c := (mem_neighborFinset K b c).mp (Finset.mem_inter.mp (by rw [hb_eq]; simp)).1
        have hbd : K.Adj b d := (mem_neighborFinset K b d).mp (Finset.mem_inter.mp (by rw [hb_eq]; simp)).1
        exact hno_c4_off a c b d hac hbc.symm hbd had.symm hab_ne hcd
          (hq_ner a haQ) (hq_ner c hcQ) (hq_ner b hbQ) (hq_ner d hdQ)
    -- Now ¬ p₃ ~ v₄! Extract the 3rd neighbors a₁ of p₁, a₂ of p₂, c₄ of v₄!
    have hex_3rd : ∀ {u x y : W}, K.Adj u x → K.Adj u y → x ≠ y →
        ∃ z : W, z ≠ x ∧ z ≠ y ∧ K.neighborFinset u = {x, y, z} ∧ K.Adj u z := by
      intro u x y hux huy hxy
      have hc : (K.neighborFinset u \ {x, y}).card = 1 := by
        have hsub : {x, y} ⊆ K.neighborFinset u := by
          intro w hw; simp at hw; rcases hw with rfl | rfl <;>
            exact (mem_neighborFinset K u _).mpr (by assumption)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hxy,
          card_neighborFinset_eq_degree, hreg u]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
      have hzm : z ∈ K.neighborFinset u \ {x, y} := by rw [hz]; simp
      have huz : K.Adj u z := (mem_neighborFinset K u z).mp (Finset.mem_sdiff.mp hzm).1
      have hzxy : z ≠ x ∧ z ≠ y := by simpa using (Finset.mem_sdiff.mp hzm).2
      refine ⟨z, hzxy.1, hzxy.2, ?_, huz⟩
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        by_cases hwx : w = x; · exact Or.inl hwx
        by_cases hwy : w = y; · exact Or.inr (Or.inl hwy)
        have : w ∈ K.neighborFinset u \ {x, y} := Finset.mem_sdiff.mpr ⟨hw, by simp [hwx, hwy]⟩
        rw [hz] at this; exact Or.inr (Or.inr (Finset.mem_singleton.mp this))
      · rintro (rfl | rfl | rfl)
        · exact (mem_neighborFinset K u _).mpr hux
        · exact (mem_neighborFinset K u _).mpr huy
        · exact (mem_neighborFinset K u _).mpr huz
    obtain ⟨a₁, ha1r, ha14, hNp1, hp1a1⟩ := hex_3rd hp1.symm h14 hv4r.symm
    obtain ⟨a₂, ha2r, ha24, hNp2, hp2a2⟩ := hex_3rd hp2.symm h24 hv4r.symm
    have hp12_ne : p₁ ≠ p₂ := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4; exact hnd4.2.1.1
    obtain ⟨c₄, hc41, hc42, hNv4, hv4c4⟩ := hex_3rd h14.symm h24.symm hp12_ne
    have ha1_ne_p1 : a₁ ≠ p₁ := hp1a1.ne.symm
    have ha1_ne_p2 : a₁ ≠ p₂ := fun h => by subst h; exact hnp12 hp1a1
    have ha1_ne_p3 : a₁ ≠ p₃ := fun h => by subst h; exact hnp13 hp1a1
    have ha2_ne_p1 : a₂ ≠ p₁ := fun h => by subst h; exact hnp12 hp2a2.symm
    have ha2_ne_p2 : a₂ ≠ p₂ := hp2a2.ne.symm
    have ha2_ne_p3 : a₂ ≠ p₃ := fun h => by subst h; exact hnp23 hp2a2
    have ha12_ne : a₁ ≠ a₂ := fun h => by
      subst h
      exact hno_c4_off p₁ v₄ p₂ a₁ h14 h24.symm hp2a2 hp1a1.symm hp12_ne ha14.symm
        hp1.ne.symm hv4r hp2.ne.symm ha1r
    have hc4r : c₄ ≠ r := fun h => by
      rw [h] at hv4c4
      have : v₄ ∈ K.neighborFinset r := (mem_neighborFinset K r v₄).mpr hv4c4.symm
      have hNr' : K.neighborFinset r = {p₁, p₂, p₃} := by
        have hsub : {p₁, p₂, p₃} ⊆ K.neighborFinset r := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (mem_neighborFinset K r _).mpr hp1
          · exact (mem_neighborFinset K r _).mpr hp2
          · exact (mem_neighborFinset K r _).mpr hp3
        have hc : ({p₁, p₂, p₃} : Finset W).card = 3 := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true] at hnd4
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hnd4.2.2]
          · simp [hnd4.2.1.1, hnd4.2.1.2]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg r, hc])).symm
      rw [hNr'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h'
      · exact h4_ne1 h'
      · exact h4_ne2 h'
      · exact h4_ne3 h'
    have hc43 : c₄ ≠ p₃ := fun h => by subst h; exact hno34 hv4c4.symm
    -- Rule out c₄ = a₁ (and symmetrically c₄ = a₂) in 15 lines!
    have hno_c4_eq : ∀ {x₁ x₂ u₁ u₂ : W},
        ([r, x₁, x₂, p₃] : List W).Nodup →
        K.Adj r x₁ → K.Adj r x₂ →
        K.Adj x₁ v₄ → K.Adj x₂ v₄ →
        K.Adj x₁ u₁ → K.Adj v₄ u₁ → K.Adj x₂ u₂ →
        K.neighborFinset x₁ = {r, v₄, u₁} → K.neighborFinset v₄ = {x₁, x₂, u₁} →
        u₁ ≠ r → u₁ ≠ v₄ → u₁ ≠ x₁ → u₁ ≠ x₂ → u₁ ≠ p₃ →
        v₄ ≠ x₁ → v₄ ≠ x₂ → False := by
      intro x₁ x₂ u₁ u₂ hnd4' hx1 hx2 hxv1 hxv2 hxu1 hv4u1 hxu2 hNx1 hNv4' hu1r hu14 hu1x1 hu1x2 hu1p3 hv4x1 hv4x2
      -- S6 = {r, x₁, x₂, p₃, v₄, u₁} has card 6; Q4 = univ \ S6 has card 4!
      let S6 : Finset W := {r, x₁, x₂, p₃, v₄, u₁}
      let Q4 : Finset W := Finset.univ \ S6
      have hS6_nd : ([r, x₁, x₂, p₃, v₄, u₁] : List W).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hnd4' ⊢
        exact ⟨⟨hnd4'.1.1, hnd4'.1.2.1, hnd4'.1.2.2, hv4r.symm, hu1r.symm⟩,
          ⟨hnd4'.2.1.1, hnd4'.2.1.2, hv4x1.symm, hu1x1.symm⟩,
          ⟨hnd4'.2.2, hv4x2.symm, hu1x2.symm⟩, ⟨h4_ne3.symm, hu1p3.symm⟩, hu14.symm⟩
      have hS6_card : S6.card = 6 := by
        have hEq : S6 = ([r, x₁, x₂, p₃, v₄, u₁] : List W).toFinset := by ext x; simp [S6]
        rw [hEq, List.toFinset_card_of_nodup hS6_nd]; rfl
      have hQ4_card : Q4.card = 4 := by
        simp only [Q4]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h10, hS6_card]
      -- Some vertex q ∈ Q4 has deg_Q4(q) ≤ 1 (any 4-vertex graph with δ ≥ 2 has C_4!)
      have hex_q : ∃ q ∈ Q4, (K.neighborFinset q ∩ Q4).card ≤ 1 :=
        exists_deg_le_one_of_card4_c4Free K hQ4_card fun a ha b hb c hc d hd hab hbc hcd hda hac hbd =>
          hno_c4_off a b c d hab hbc hcd hda hac hbd
            (fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ by simp [S6]))
            (fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ by simp [S6]))
            (fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ by simp [S6]))
            (fun h => (Finset.mem_sdiff.mp hd).2 (h ▸ by simp [S6]))
      obtain ⟨q, hqQ4, hqle1⟩ := hex_q
      have hNr_x : K.neighborFinset r = {x₁, x₂, p₃} := by
        have hsub : {x₁, x₂, p₃} ⊆ K.neighborFinset r := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact (mem_neighborFinset K r _).mpr hx1
          · exact (mem_neighborFinset K r _).mpr hx2
          · exact (mem_neighborFinset K r _).mpr hp3
        have hc : ({x₁, x₂, p₃} : Finset W).card = 3 := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true] at hnd4'
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hnd4'.2.2]
          · simp [hnd4'.2.1.1, hnd4'.2.1.2]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg r, hc])).symm
      -- q ∉ S6 has ≥ 2 neighbors in S6; cannot touch r, x₁, v₄ (their neighborhoods are inside S6!)
      have hq_sub : K.neighborFinset q ∩ S6 ⊆ {x₂, p₃, u₁} := by
        intro u hu; rw [Finset.mem_inter, mem_neighborFinset] at hu
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hu
        have hqnotS6 : q ∉ S6 := (Finset.mem_sdiff.mp hqQ4).2
        rcases hu.2 with h | h | h | h | h | h
        · rw [h] at hu
          have : q ∈ K.neighborFinset r := (mem_neighborFinset K r q).mpr hu.1.symm
          rw [hNr_x] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact absurd (by rcases this with h' | h' | h' <;> simp [S6, h']) hqnotS6
        · rw [h] at hu
          have : q ∈ K.neighborFinset x₁ := (mem_neighborFinset K x₁ q).mpr hu.1.symm
          rw [hNx1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact absurd (by rcases this with h' | h' | h' <;> simp [S6, h']) hqnotS6
        · simp [h]
        · simp [h]
        · rw [h] at hu
          have : q ∈ K.neighborFinset v₄ := (mem_neighborFinset K v₄ q).mpr hu.1.symm
          rw [hNv4'] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          exact absurd (by rcases this with h' | h' | h' <;> simp [S6, h']) hqnotS6
        · simp [h]
      have hqS6_ge2 : 2 ≤ (K.neighborFinset q ∩ S6).card := by
        have hdisj : Disjoint (K.neighborFinset q ∩ Q4) (K.neighborFinset q ∩ S6) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2 (Finset.mem_inter.mp hx2).2
        have hun : (K.neighborFinset q ∩ Q4) ∪ (K.neighborFinset q ∩ S6) = K.neighborFinset q := by
          ext x; simp only [Finset.mem_union, Finset.mem_inter, Q4, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hun, card_neighborFinset_eq_degree, hreg q] at hsum; omega
      obtain ⟨w₁, hw1, w₂, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K.neighborFinset q ∩ S6).card)
      have hw1m := hq_sub hw1; have hw2m := hq_sub hw2
      have hqw1 : K.Adj q w₁ := (mem_neighborFinset K q w₁).mp (Finset.mem_inter.mp hw1).1
      have hqw2 : K.Adj q w₂ := (mem_neighborFinset K q w₂).mp (Finset.mem_inter.mp hw2).1
      have hqnotS6 : q ∉ S6 := (Finset.mem_sdiff.mp hqQ4).2
      have hq_ner : q ≠ r := fun h => hqnotS6 (h ▸ by simp [S6])
      have hq_nex1 : q ≠ x₁ := fun h => hqnotS6 (h ▸ by simp [S6])
      have hq_nex2 : q ≠ x₂ := fun h => hqnotS6 (h ▸ by simp [S6])
      have hq_nep3 : q ≠ p₃ := fun h => hqnotS6 (h ▸ by simp [S6])
      have hq_nev4 : q ≠ v₄ := fun h => hqnotS6 (h ▸ by simp [S6])
      have hq_neu1 : q ≠ u₁ := fun h => hqnotS6 (h ▸ by simp [S6])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1m hw2m
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd4'
      -- Three pairs among {x₂, p₃, u₁}
      have hpair_x2_u1 : K.Adj q x₂ → K.Adj q u₁ → False := fun hqx2 hqu1 =>
        hno_c4_off x₂ v₄ u₁ q hxv2 hv4u1 hqu1.symm hqx2 hu1x2.symm hq_nev4.symm
          hx2.ne.symm hv4r hu1r hq_ner
      have hpair_x2_p3 : K.Adj q x₂ → K.Adj q p₃ → False := fun hqx2 hqp3 => by
        obtain ⟨p, hp, hlen⟩ := exists_cycle_six_through hx1 hxv1 hxv2.symm hqx2.symm hqp3 hp3.symm
          (by simp [hnd4'.1.1, hnd4'.1.2.1, hnd4'.1.2.2, hv4r.symm, hq_ner.symm,
            hnd4'.2.1.1, hnd4'.2.1.2, hv4x1.symm, hq_nex1.symm,
            hnd4'.2.2, hv4x2, hq_nex2.symm, h4_ne3, hq_nep3, hq_nev4.symm])
        exact (hno_367 p hp).2.1 hlen
      have hpair_u1_p3 : K.Adj q u₁ → K.Adj q p₃ → False := fun hqu1 hqp3 => by
        obtain ⟨p, hp, hlen⟩ := exists_cycle_six_through hx2 hxv2 hv4u1 hqu1.symm hqp3 hp3.symm
          (by simp [hnd4'.1.2.1, hnd4'.1.2.2, hv4r.symm, hu1r.symm, hq_ner.symm,
            hnd4'.2.2, hv4x2.symm, hu1x2.symm, hq_nex2.symm,
            h4_ne3, hu1p3, hq_nep3, hu14.symm, hq_nev4.symm, hq_neu1.symm])
        exact (hno_367 p hp).2.1 hlen
      rcases hw1m with rfl | rfl | rfl <;> rcases hw2m with rfl | rfl | rfl
      · exact hw12 rfl
      · exact hpair_x2_p3 hqw1 hqw2
      · exact hpair_x2_u1 hqw1 hqw2
      · exact hpair_x2_p3 hqw2 hqw1
      · exact hw12 rfl
      · exact hpair_u1_p3 hqw2 hqw1
      · exact hpair_x2_u1 hqw2 hqw1
      · exact hpair_u1_p3 hqw1 hqw2
      · exact hw12 rfl
    have hc4_ne_a1 : c₄ ≠ a₁ := fun h => by
      subst h
      exact hno_c4_eq hnd4 hp1 hp2 h14 h24 hp1a1 hv4c4 hp2a2 hNp1 hNv4
        ha1r ha14 ha1_ne_p1 ha1_ne_p2 ha1_ne_p3 h4_ne1 h4_ne2
    have hc4_ne_a2 : c₄ ≠ a₂ := fun h => by
      subst h
      have hnd4_sw : ([r, p₂, p₁, p₃] : List W).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true] at hnd4 ⊢
        exact ⟨⟨hnd4.1.2.1, hnd4.1.1, hnd4.1.2.2⟩, ⟨Ne.symm hnd4.2.1.1, hnd4.2.2⟩, hnd4.2.1.2⟩
      have hNv4_sw : K.neighborFinset v₄ = {p₂, p₁, c₄} := by rw [hNv4]; ext x; simp; tauto
      exact hno_c4_eq hnd4_sw hp2 hp1 h24 h14 hp2a2 hv4c4 hp1a1 hNp2 hNv4_sw
        ha2r ha24 ha2_ne_p2 ha2_ne_p1 ha2_ne_p3 h4_ne2 h4_ne1
    -- All 8 vertices S8 = {r, p₁, p₂, p₃, v₄, a₁, a₂, c₄} are pairwise distinct!
    let S8 : Finset W := {r, p₁, p₂, p₃, v₄, a₁, a₂, c₄}
    have hS8_nd : ([r, p₁, p₂, p₃, v₄, a₁, a₂, c₄] : List W).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd4 ⊢
      exact ⟨⟨hnd4.1.1, hnd4.1.2.1, hnd4.1.2.2, hv4r.symm, ha1r.symm, ha2r.symm, hc4r.symm⟩,
        ⟨hnd4.2.1.1, hnd4.2.1.2, h4_ne1.symm, ha1_ne_p1.symm, ha2_ne_p1.symm, hc41.symm⟩,
        ⟨hnd4.2.2, h4_ne2.symm, ha1_ne_p2.symm, ha2_ne_p2.symm, hc42.symm⟩,
        ⟨h4_ne3.symm, ha1_ne_p3.symm, ha2_ne_p3.symm, hc43.symm⟩,
        ⟨ha14.symm, ha24.symm, hv4c4.ne⟩, ⟨ha12_ne, hc4_ne_a1.symm⟩, hc4_ne_a2.symm⟩
    have hS8_card : S8.card = 8 := by
      have hEq : S8 = ([r, p₁, p₂, p₃, v₄, a₁, a₂, c₄] : List W).toFinset := by ext x; simp [S8]
      rw [hEq, List.toFinset_card_of_nodup hS8_nd]; rfl
    have hrem2_card : (Finset.univ \ S8).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h10, hS8_card]
    obtain ⟨d₁, d₂, hd12, hrem2_eq⟩ := Finset.card_eq_two.mp hrem2_card
    have hd1_not : d₁ ∉ S8 := (Finset.mem_sdiff.mp (by rw [hrem2_eq]; simp)).2
    have hd2_not : d₂ ∉ S8 := (Finset.mem_sdiff.mp (by rw [hrem2_eq]; simp)).2
    have hnd10 : ([r, p₁, p₂, p₃, v₄, a₁, a₂, c₄, d₁, d₂] : List W).Nodup := by
      have h10' : ([r, p₁, p₂, p₃, v₄, a₁, a₂, c₄] ++ [d₁, d₂]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hS8_nd, by simp [hd12], ?_⟩
        intro a ha b hb hab; subst hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hd1_not (by simpa [S8] using ha)
        · exact hd2_not (by simpa [S8] using ha)
      exact h10'
    -- p₃ CANNOT touch a₁ or a₂ (else C_6 through r!)
    have hno_p3a1 : ¬ K.Adj p₃ a₁ := fun h => by
      obtain ⟨p, hp, hlen⟩ := exists_cycle_six_through hp2 h24 h14.symm hp1a1 h.symm hp3.symm
        (nodup_map10 hnd10 rfl [0, 2, 4, 1, 5, 3] (by decide))
      exact (hno_367 p hp).2.1 hlen
    have hno_p3a2 : ¬ K.Adj p₃ a₂ := fun h => by
      obtain ⟨p, hp, hlen⟩ := exists_cycle_six_through hp1 h14 h24.symm hp2a2 h.symm hp3.symm
        (nodup_map10 hnd10 rfl [0, 1, 4, 2, 6, 3] (by decide))
      exact (hno_367 p hp).2.1 hlen
    -- Therefore N(p₃) \ {r} ⊆ {c₄, d₁, d₂}, so p₃ ~ d₁ or p₃ ~ d₂!
    have hp3_sub : K.neighborFinset p₃ ⊆ {r, c₄, d₁, d₂} := by
      intro u hu; have hadj : K.Adj p₃ u := (mem_neighborFinset K _ _).mp hu
      have h10_univ : ([r, p₁, p₂, p₃, v₄, a₁, a₂, c₄, d₁, d₂] : List W).toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card; rw [List.toFinset_card_of_nodup hnd10, h10]; rfl
      have hu' : u ∈ ([r, p₁, p₂, p₃, v₄, a₁, a₂, c₄, d₁, d₂] : List W) := by
        rw [← List.mem_toFinset, h10_univ]; exact Finset.mem_univ u
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd hadj.symm hnp13
      · exact absurd hadj.symm hnp23
      · exact absurd hadj (K.loopless.irrefl _)
      · exact absurd hadj hno34
      · exact absurd hadj hno_p3a1
      · exact absurd hadj hno_p3a2
      · simp
      · simp
      · simp
    have hp3_d : K.Adj p₃ d₁ ∨ K.Adj p₃ d₂ := by
      by_contra hno; push Not at hno
      have hsub2 : K.neighborFinset p₃ ⊆ {r, c₄} := fun u hu => by
        have := hp3_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd ((mem_neighborFinset K _ _).mp hu) hno.1
        · exact absurd ((mem_neighborFinset K _ _).mp hu) hno.2
      have hc := Finset.card_le_card hsub2
      rw [card_neighborFinset_eq_degree, hreg p₃] at hc
      have hle2 : ({r, c₄} : Finset W).card ≤ 2 := Finset.card_le_two
      omega
    -- Step 5: Given p₃ ~ x (x ∈ {d₁, d₂}, y = other): x has 2 neighbors in {a₁, a₂, c₄, y}, so at least ONE in {a₁, a₂, c₄}!
    have hfinish : ∀ {x y : W}
        (hnd' : ([r, p₁, p₂, p₃, v₄, a₁, a₂, c₄, x, y] : List W).Nodup),
        K.Adj p₃ x → False := by
      intro x y hnd' hp3x
      have hNr_p : K.neighborFinset r = {p₁, p₂, p₃} := by
        have hsub : {p₁, p₂, p₃} ⊆ K.neighborFinset r := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact (mem_neighborFinset K r _).mpr hp1
          · exact (mem_neighborFinset K r _).mpr hp2
          · exact (mem_neighborFinset K r _).mpr hp3
        have hc : ({p₁, p₂, p₃} : Finset W).card = 3 := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true] at hnd4
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hnd4.2.2]
          · simp [hnd4.2.1.1, hnd4.2.1.2]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hreg r, hc])).symm
      have hx_sub : K.neighborFinset x ⊆ {p₃, a₁, a₂, c₄, y} := by
        intro u hu; have hadj : K.Adj x u := (mem_neighborFinset K _ _).mp hu
        have h10_univ : ([r, p₁, p₂, p₃, v₄, a₁, a₂, c₄, x, y] : List W).toFinset = Finset.univ := by
          apply Finset.eq_univ_of_card; rw [List.toFinset_card_of_nodup hnd', h10]; rfl
        have hu' : u ∈ ([r, p₁, p₂, p₃, v₄, a₁, a₂, c₄, x, y] : List W) := by
          rw [← List.mem_toFinset, h10_univ]; exact Finset.mem_univ u
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with h | h | h | h | h | h | h | h | h | h
        · rw [h] at hadj
          have : x ∈ K.neighborFinset r := (mem_neighborFinset K r x).mpr hadj.symm
          rw [hNr_p] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h' | h'
          · exact absurd h' (ne10 hnd' rfl 8 1 (by decide))
          · exact absurd h' (ne10 hnd' rfl 8 2 (by decide))
          · exact absurd h' (ne10 hnd' rfl 8 3 (by decide))
        · rw [h] at hadj
          have : x ∈ K.neighborFinset p₁ := (mem_neighborFinset K p₁ x).mpr hadj.symm
          rw [hNp1] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h' | h'
          · exact absurd h' (ne10 hnd' rfl 8 0 (by decide))
          · exact absurd h' (ne10 hnd' rfl 8 4 (by decide))
          · exact absurd h' (ne10 hnd' rfl 8 5 (by decide))
        · rw [h] at hadj
          have : x ∈ K.neighborFinset p₂ := (mem_neighborFinset K p₂ x).mpr hadj.symm
          rw [hNp2] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h' | h'
          · exact absurd h' (ne10 hnd' rfl 8 0 (by decide))
          · exact absurd h' (ne10 hnd' rfl 8 4 (by decide))
          · exact absurd h' (ne10 hnd' rfl 8 6 (by decide))
        · simp [h]
        · rw [h] at hadj
          have : x ∈ K.neighborFinset v₄ := (mem_neighborFinset K v₄ x).mpr hadj.symm
          rw [hNv4] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h' | h'
          · exact absurd h' (ne10 hnd' rfl 8 1 (by decide))
          · exact absurd h' (ne10 hnd' rfl 8 2 (by decide))
          · exact absurd h' (ne10 hnd' rfl 8 7 (by decide))
        · simp [h]
        · simp [h]
        · simp [h]
        · rw [h] at hadj; exact absurd hadj (K.loopless.irrefl _)
        · simp [h]
      by_cases hxa1 : K.Adj x a₁
      · obtain ⟨p, hp, hlen⟩ := exists_cycle_seven_through hp2 h24 h14.symm hp1a1 hxa1.symm hp3x.symm hp3.symm
          (nodup_map10 hnd' rfl [0, 2, 4, 1, 5, 8, 3] (by decide))
        exact (hno_367 p hp).2.2 hlen
      · by_cases hxa2 : K.Adj x a₂
        · obtain ⟨p, hp, hlen⟩ := exists_cycle_seven_through hp1 h14 h24.symm hp2a2 hxa2.symm hp3x.symm hp3.symm
            (nodup_map10 hnd' rfl [0, 1, 4, 2, 6, 8, 3] (by decide))
          exact (hno_367 p hp).2.2 hlen
        · by_cases hxc4 : K.Adj x c₄
          · obtain ⟨p, hp, hlen⟩ := exists_cycle_six_through hp1 h14 hv4c4 hxc4.symm hp3x.symm hp3.symm
              (nodup_map10 hnd' rfl [0, 1, 4, 7, 8, 3] (by decide))
            exact (hno_367 p hp).2.1 hlen
          · have hsub2 : K.neighborFinset x ⊆ {p₃, y} := fun u hu => by
              have := hx_sub hu; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl | rfl | rfl
              · simp
              · exact absurd ((mem_neighborFinset K _ _).mp hu) hxa1
              · exact absurd ((mem_neighborFinset K _ _).mp hu) hxa2
              · exact absurd ((mem_neighborFinset K _ _).mp hu) hxc4
              · simp
            have hc := Finset.card_le_card hsub2
            rw [card_neighborFinset_eq_degree, hreg x] at hc
            have hle2 : ({p₃, y} : Finset W).card ≤ 2 := Finset.card_le_two
            omega
    rcases hp3_d with hd1 | hd2
    · exact hfinish hnd10 hd1
    · exact hfinish (nodup_map10 hnd10 rfl [0, 1, 2, 3, 4, 5, 6, 7, 9, 8] (by decide)) hd2
  -- Extract the pairs N(v₁)\{r}={v₄,v₅}, N(v₂)\{r}={v₆,v₇}, N(v₃)\{r}={v₈,v₉}
  obtain ⟨v₄, v₅, h45_ne, hN1_eq, hv14, hv15⟩ := hex2 v₁ hr1
  obtain ⟨v₆, v₇, h67_ne, hN2_eq, hv26, hv27⟩ := hex2 v₂ hr2
  obtain ⟨v₈, v₉, h89_ne, hN3_eq, hv38, hv39⟩ := hex2 v₃ hr3
  have hnd4_123 : ([r, v₁, v₂, v₃] : List W).Nodup := by
    simp [hr1.ne, hr2.ne, hr3.ne, h12_ne, h13_ne, h23_ne]
  have hnd4_132 : ([r, v₁, v₃, v₂] : List W).Nodup := by
    simp [hr1.ne, hr2.ne, hr3.ne, h12_ne, h13_ne, h23_ne.symm]
  have hnd4_231 : ([r, v₂, v₃, v₁] : List W).Nodup := by
    simp [hr1.ne, hr2.ne, hr3.ne, h12_ne.symm, h13_ne.symm, h23_ne]
  have hner_pair : ∀ {u a b : W}, K.neighborFinset u = {r, a, b} → a ≠ r ∧ b ≠ r := by
    intro u a b hEq
    have hc := card_neighborFinset_eq_degree K u; rw [hreg u, hEq] at hc
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at hc
      have : ({r, r, b} : Finset W).card ≤ 2 := by
        calc ({r, r, b} : Finset W).card = ({r, b} : Finset W).card := by simp
          _ ≤ 2 := Finset.card_le_two
      omega
    · rw [h] at hc
      have : ({r, a, r} : Finset W).card ≤ 2 := by
        calc ({r, a, r} : Finset W).card = ({r, a} : Finset W).card := by congr 1; ext x; simp [or_comm, or_left_comm]
          _ ≤ 2 := Finset.card_le_two
      omega
  obtain ⟨h4r, h5r⟩ := hner_pair hN1_eq
  obtain ⟨h6r, h7r⟩ := hner_pair hN2_eq
  obtain ⟨h8r, h9r⟩ := hner_pair hN3_eq
  -- If ANY two of {v₁, v₂, v₃} share a neighbor in L2, apply hcase_c4_through_r!
  have hdisj12 : ∀ {a b : W}, K.Adj v₁ a → K.Adj v₂ b → a ≠ r → a ≠ b := fun h1 h2 har hab => by
    subst hab; exact hcase_c4_through_r hnd4_123 hr1 hr2 hr3 hno12 hno13 hno23 har h1 h2
  have hdisj13 : ∀ {a b : W}, K.Adj v₁ a → K.Adj v₃ b → a ≠ r → a ≠ b := fun h1 h3 har hab => by
    subst hab; exact hcase_c4_through_r hnd4_132 hr1 hr3 hr2 hno13 hno12 (fun h => hno23 h.symm) har h1 h3
  have hdisj23 : ∀ {a b : W}, K.Adj v₂ a → K.Adj v₃ b → a ≠ r → a ≠ b := fun h2 h3 har hab => by
    subst hab; exact hcase_c4_through_r hnd4_231 hr2 hr3 hr1 hno23 (fun h => hno12 h.symm) (fun h => hno13 h.symm) har h2 h3
  -- Otherwise all 10 vertices {r, v₁..v₉} are distinct -> 5-line C_6 through r!
  have hnd10 : ([r, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hr1.ne, hr2.ne, hr3.ne, h4r.symm, h5r.symm, h6r.symm, h7r.symm, h8r.symm, h9r.symm⟩,
      ⟨h12_ne, h13_ne, hv14.ne, hv15.ne, fun h => hno12 (h ▸ hv26.symm), fun h => hno12 (h ▸ hv27.symm),
        fun h => hno13 (h ▸ hv38.symm), fun h => hno13 (h ▸ hv39.symm)⟩,
      ⟨h23_ne, fun h => hno12 (h ▸ hv14), fun h => hno12 (h ▸ hv15),
        hv26.ne, hv27.ne, fun h => hno23 (h ▸ hv38.symm), fun h => hno23 (h ▸ hv39.symm)⟩,
      ⟨fun h => hno13 (h ▸ hv14), fun h => hno13 (h ▸ hv15),
        fun h => hno23 (h ▸ hv26), fun h => hno23 (h ▸ hv27), hv38.ne, hv39.ne⟩,
      ⟨h45_ne, hdisj12 hv14 hv26 h4r, hdisj12 hv14 hv27 h4r, hdisj13 hv14 hv38 h4r, hdisj13 hv14 hv39 h4r⟩,
      ⟨hdisj12 hv15 hv26 h5r, hdisj12 hv15 hv27 h5r, hdisj13 hv15 hv38 h5r, hdisj13 hv15 hv39 h5r⟩,
      ⟨h67_ne, hdisj23 hv26 hv38 h6r, hdisj23 hv26 hv39 h6r⟩,
      ⟨hdisj23 hv27 hv38 h7r, hdisj23 hv27 hv39 h7r⟩, h89_ne⟩
  -- Case 1B-i (5-line proof!): v₄ has 2 distinct neighbors u, w in L2 = {v₅, v₆, v₇, v₈, v₉}!
  have hv4_L2 : (K.neighborFinset v₄ \ {v₁}).card = 2 := by
    have hmem : v₁ ∈ K.neighborFinset v₄ := (mem_neighborFinset K v₄ v₁).mpr hv14.symm
    rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hmem, Finset.card_singleton,
      card_neighborFinset_eq_degree, hreg v₄]
  obtain ⟨u, w, huw, hN4_eq⟩ := Finset.card_eq_two.mp hv4_L2
  have hu_sdiff : u ∈ K.neighborFinset v₄ \ {v₁} := by rw [hN4_eq]; simp
  have hw_sdiff : w ∈ K.neighborFinset v₄ \ {v₁} := by rw [hN4_eq]; simp
  have hv4u : K.Adj v₄ u := (mem_neighborFinset K v₄ u).mp (Finset.mem_sdiff.mp hu_sdiff).1
  have hv4w : K.Adj v₄ w := (mem_neighborFinset K v₄ w).mp (Finset.mem_sdiff.mp hw_sdiff).1
  have hu_ne1 : u ≠ v₁ := by simpa using (Finset.mem_sdiff.mp hu_sdiff).2
  have hw_ne1 : w ≠ v₁ := by simpa using (Finset.mem_sdiff.mp hw_sdiff).2
  have h10_univ : ([r, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List W).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card; rw [List.toFinset_card_of_nodup hnd10, h10]; rfl
  -- Every neighbor x of v₄ other than v₁ lies in {v₅, v₆, v₇, v₈, v₉} and has a unique parent p(x) ∈ {v₁, v₂, v₃}!
  have hL2_parent : ∀ x : W, K.Adj v₄ x → x ≠ v₁ →
      (x = v₅ ∧ K.Adj v₁ x) ∨ ((x = v₆ ∨ x = v₇) ∧ K.Adj v₂ x) ∨ ((x = v₈ ∨ x = v₉) ∧ K.Adj v₃ x) := by
    intro x hv4x hx1
    have hx' : x ∈ ([r, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉] : List W) := by
      rw [← List.mem_toFinset, h10_univ]; exact Finset.mem_univ x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with h | h | h | h | h | h | h | h | h | h
    · rw [h] at hv4x
      have : v₄ ∈ K.neighborFinset r := (mem_neighborFinset K r v₄).mpr hv4x.symm
      rw [hNr_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h'
      · exact absurd h' (ne10 hnd10 rfl 4 1 (by decide))
      · exact absurd h' (ne10 hnd10 rfl 4 2 (by decide))
      · exact absurd h' (ne10 hnd10 rfl 4 3 (by decide))
    · exact absurd h hx1
    · rw [h] at hv4x; exact absurd rfl (hdisj12 hv14 hv4x.symm h4r)
    · rw [h] at hv4x; exact absurd rfl (hdisj13 hv14 hv4x.symm h4r)
    · rw [h] at hv4x; exact absurd hv4x (K.loopless.irrefl _)
    · exact Or.inl ⟨h, h ▸ hv15⟩
    · exact Or.inr (Or.inl ⟨Or.inl h, h ▸ hv26⟩)
    · exact Or.inr (Or.inl ⟨Or.inr h, h ▸ hv27⟩)
    · exact Or.inr (Or.inr ⟨Or.inl h, h ▸ hv38⟩)
    · exact Or.inr (Or.inr ⟨Or.inr h, h ▸ hv39⟩)
  -- Helper: given u in branch p_u and w in branch p_w with p_u ≠ p_w, r - p_u - u - v₄ - w - p_w - r is a C_6 through r!
  have hmkC6 : ∀ {pu pw x y : W}, pu ≠ pw → K.Adj r pu → K.Adj r pw →
      K.Adj pu x → K.Adj v₄ x → K.Adj v₄ y → K.Adj pw y →
      ([r, pu, x, v₄, y, pw] : List W).Nodup → False := by
    intro pu pw x y _ hru hrw hpuu hvx hvy hpww hnd6
    obtain ⟨p, hp, hlen⟩ := exists_cycle_six_through hru hpuu hvx.symm hvy hpww.symm hrw.symm hnd6
    exact (hno_367 p hp).2.1 hlen
  rcases hL2_parent u hv4u hu_ne1 with ⟨hu, _⟩ | ⟨hu | hu, _⟩ | ⟨hu | hu, _⟩ <;>
    rcases hL2_parent w hv4w hw_ne1 with ⟨hw, _⟩ | ⟨hw | hw, _⟩ | ⟨hw | hw, _⟩ <;>
    (rw [hu] at hv4u huw; rw [hw] at hv4w huw)
  · exact huw rfl
  · exact hmkC6 h12_ne hr1 hr2 hv15 hv4u hv4w hv26 (nodup_map10 hnd10 rfl [0, 1, 5, 4, 6, 2] (by decide))
  · exact hmkC6 h12_ne hr1 hr2 hv15 hv4u hv4w hv27 (nodup_map10 hnd10 rfl [0, 1, 5, 4, 7, 2] (by decide))
  · exact hmkC6 h13_ne hr1 hr3 hv15 hv4u hv4w hv38 (nodup_map10 hnd10 rfl [0, 1, 5, 4, 8, 3] (by decide))
  · exact hmkC6 h13_ne hr1 hr3 hv15 hv4u hv4w hv39 (nodup_map10 hnd10 rfl [0, 1, 5, 4, 9, 3] (by decide))
  · exact hmkC6 h12_ne.symm hr2 hr1 hv26 hv4u hv4w hv15 (nodup_map10 hnd10 rfl [0, 2, 6, 4, 5, 1] (by decide))
  · exact huw rfl
  · exact hno_c4_off v₂ v₆ v₄ v₇ hv26 hv4u.symm hv4w hv27.symm (ne10 hnd10 rfl 2 4 (by decide)) h67_ne hr2.ne.symm h6r h4r h7r
  · exact hmkC6 h23_ne hr2 hr3 hv26 hv4u hv4w hv38 (nodup_map10 hnd10 rfl [0, 2, 6, 4, 8, 3] (by decide))
  · exact hmkC6 h23_ne hr2 hr3 hv26 hv4u hv4w hv39 (nodup_map10 hnd10 rfl [0, 2, 6, 4, 9, 3] (by decide))
  · exact hmkC6 h12_ne.symm hr2 hr1 hv27 hv4u hv4w hv15 (nodup_map10 hnd10 rfl [0, 2, 7, 4, 5, 1] (by decide))
  · exact hno_c4_off v₂ v₇ v₄ v₆ hv27 hv4u.symm hv4w hv26.symm (ne10 hnd10 rfl 2 4 (by decide)) h67_ne.symm hr2.ne.symm h7r h4r h6r
  · exact huw rfl
  · exact hmkC6 h23_ne hr2 hr3 hv27 hv4u hv4w hv38 (nodup_map10 hnd10 rfl [0, 2, 7, 4, 8, 3] (by decide))
  · exact hmkC6 h23_ne hr2 hr3 hv27 hv4u hv4w hv39 (nodup_map10 hnd10 rfl [0, 2, 7, 4, 9, 3] (by decide))
  · exact hmkC6 h13_ne.symm hr3 hr1 hv38 hv4u hv4w hv15 (nodup_map10 hnd10 rfl [0, 3, 8, 4, 5, 1] (by decide))
  · exact hmkC6 h23_ne.symm hr3 hr2 hv38 hv4u hv4w hv26 (nodup_map10 hnd10 rfl [0, 3, 8, 4, 6, 2] (by decide))
  · exact hmkC6 h23_ne.symm hr3 hr2 hv38 hv4u hv4w hv27 (nodup_map10 hnd10 rfl [0, 3, 8, 4, 7, 2] (by decide))
  · exact huw rfl
  · exact hno_c4_off v₃ v₈ v₄ v₉ hv38 hv4u.symm hv4w hv39.symm (ne10 hnd10 rfl 3 4 (by decide)) h89_ne hr3.ne.symm h8r h4r h9r
  · exact hmkC6 h13_ne.symm hr3 hr1 hv39 hv4u hv4w hv15 (nodup_map10 hnd10 rfl [0, 3, 9, 4, 5, 1] (by decide))
  · exact hmkC6 h23_ne.symm hr3 hr2 hv39 hv4u hv4w hv26 (nodup_map10 hnd10 rfl [0, 3, 9, 4, 6, 2] (by decide))
  · exact hmkC6 h23_ne.symm hr3 hr2 hv39 hv4u hv4w hv27 (nodup_map10 hnd10 rfl [0, 3, 9, 4, 7, 2] (by decide))
  · exact hno_c4_off v₃ v₉ v₄ v₈ hv39 hv4u.symm hv4w hv38.symm (ne10 hnd10 rfl 3 4 (by decide)) h89_ne.symm hr3.ne.symm h9r h4r h8r
  · exact huw rfl

/-- **Helper for `|V| = 12` Non-Cubic Case `(m = 2, s = 0)` (`deg(v₀) = 4`, 2 triangles, 3 outer):**
Pure 25-line proof: any length-2, length-3, or length-4 path between `{r₁, r₂}` and `{r₃, r₄}`
forces an explicit `C_8`, forcing the 3 outer vertices `{w₁, w₂, w₃}` to violate `δ ≥ 3`. -/
private theorem has_c8_card12_m2s0 (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3) (hc4 : ¬ HasCycleOfLength H 4)
    {v₀ u₁ u₂ u₃ u₄ r₁ r₂ r₃ r₄ w₁ w₂ w₃ : V}
    (hnd12 : ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃] : List V).Nodup)
    (hv1 : H.Adj v₀ u₁) (hv2 : H.Adj v₀ u₂) (hv3 : H.Adj v₀ u₃) (hv4 : H.Adj v₀ u₄)
    (h12 : H.Adj u₁ u₂) (h34 : H.Adj u₃ u₄)
    (hu1r1 : H.Adj u₁ r₁) (hu2r2 : H.Adj u₂ r₂) (hu3r3 : H.Adj u₃ r₃) (hu4r4 : H.Adj u₄ r₄)
    (hsub_W : ∀ x : V, x ∈ ({r₁, r₂, r₃, r₄, w₁, w₂, w₃} : Finset V) →
      (x ∈ ({w₁, w₂, w₃} : Finset V) → H.neighborFinset x ⊆ {r₁, r₂, r₃, r₄, w₁, w₂, w₃}) ∧
      (x = r₁ → H.neighborFinset x ⊆ {u₁, r₁, r₂, r₃, r₄, w₁, w₂, w₃}) ∧
      (x = r₂ → H.neighborFinset x ⊆ {u₂, r₁, r₂, r₃, r₄, w₁, w₂, w₃}) ∧
      (x = r₃ → H.neighborFinset x ⊆ {u₃, r₁, r₂, r₃, r₄, w₁, w₂, w₃}) ∧
      (x = r₄ → H.neighborFinset x ⊆ {u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃})) :
    HasCycleOfLength H 8 := by
  by_contra hno8
  -- Helper: any path of length 2, 3, or 4 in {w₁, w₂, w₃} between {r₁, r₂} and {r₃, r₄} gives C_8!
  have hlen2 : ∀ (i j k : Fin 12), i ∈ ([5, 6] : List (Fin 12)) → j ∈ ([7, 8] : List (Fin 12)) →
      k ∈ ([9, 10, 11] : List (Fin 12)) →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][i.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][k.1]'(by simp)) →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][k.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][j.1]'(by simp)) → False := by
    intro i j k hi hj hk hik hkj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj hk
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl | rfl
    all_goals first
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkj hu3r3.symm h34 hv4.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, 9, 7, 3, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkj hu3r3.symm h34 hv4.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, 10, 7, 3, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkj hu3r3.symm h34 hv4.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, 11, 7, 3, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkj hu4r4.symm h34.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, 9, 8, 4, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkj hu4r4.symm h34.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, 10, 8, 4, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkj hu4r4.symm h34.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, 11, 8, 4, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkj hu3r3.symm h34 hv4.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 6, 9, 7, 3, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkj hu3r3.symm h34 hv4.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 6, 10, 7, 3, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkj hu3r3.symm h34 hv4.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 6, 11, 7, 3, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkj hu4r4.symm h34.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 6, 9, 8, 4, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkj hu4r4.symm h34.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 6, 10, 8, 4, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkj hu4r4.symm h34.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 6, 11, 8, 4, 3] (by decide)))
  have hlen3 : ∀ {i j k l : Fin 12}, i ∈ ([5, 6] : List (Fin 12)) → j ∈ ([7, 8] : List (Fin 12)) →
      k ∈ ([9, 10, 11] : List (Fin 12)) → l ∈ ([9, 10, 11] : List (Fin 12)) → k ≠ l →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][i.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][k.1]'(by simp)) →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][k.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][l.1]'(by simp)) →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][l.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][j.1]'(by simp)) → False := by
    intro i j k l hi hj hk hl hkl hik hkl_adj hlj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj hk hl
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl
    all_goals try exact hkl rfl
    all_goals first
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkl_adj hlj hu3r3.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, _, _, 7, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkl_adj hlj hu4r4.symm hv4.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, _, _, 8, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkl_adj hlj hu3r3.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 6, _, _, 7, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkl_adj hlj hu4r4.symm hv4.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 6, _, _, 8, 4] (by decide)))
  have hlen4 : ∀ {i j k m l : Fin 12}, i ∈ ([5, 6] : List (Fin 12)) → j ∈ ([7, 8] : List (Fin 12)) →
      k ∈ ([9, 10, 11] : List (Fin 12)) → m ∈ ([9, 10, 11] : List (Fin 12)) → l ∈ ([9, 10, 11] : List (Fin 12)) →
      k ≠ m → k ≠ l → m ≠ l →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][i.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][k.1]'(by simp)) →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][k.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][m.1]'(by simp)) →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][m.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][l.1]'(by simp)) →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][l.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][j.1]'(by simp)) → False := by
    intro i j k m l hi hj hk hm hl hkm hkl hml hik hkm_adj hml_adj hlj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj hk hm hl
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      rcases hk with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl
    all_goals try exact hkm rfl
    all_goals try exact hkl rfl
    all_goals try exact hml rfl
    all_goals first
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 hu1r1 hik hkm_adj hml_adj hlj hu3r3.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 1, 5, _, _, _, 7, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 hu1r1 hik hkm_adj hml_adj hlj hu4r4.symm hv4.symm
          (nodup_map12 hnd12 rfl [0, 1, 5, _, _, _, 8, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 hu2r2 hik hkm_adj hml_adj hlj hu3r3.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 2, 6, _, _, _, 7, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 hu2r2 hik hkm_adj hml_adj hlj hu4r4.symm hv4.symm
          (nodup_map12 hnd12 rfl [0, 2, 6, _, _, _, 8, 4] (by decide)))
  -- r₁ ≁ r₂ and r₃ ≁ r₄ (C_4)
  have hno_r12 : ¬ H.Adj r₁ r₂ := fun h =>
    hc4 (hasCycleOfLength_four_of_vertices h12 hu2r2 h.symm hu1r1.symm
      (ne12 hnd12 rfl 1 6 (by decide)) (ne12 hnd12 rfl 2 5 (by decide)))
  have hno_r34 : ¬ H.Adj r₃ r₄ := fun h =>
    hc4 (hasCycleOfLength_four_of_vertices h34 hu4r4 h.symm hu3r3.symm
      (ne12 hnd12 rfl 3 8 (by decide)) (ne12 hnd12 rfl 4 7 (by decide)))
  -- Some k ∈ {9, 10, 11} must touch {r₁, r₂} (else r₁, r₂ both touch r₃, r₄ -> C_4!)
  have hex_left : ∃ k ∈ ([9, 10, 11] : List (Fin 12)), ∃ i ∈ ([5, 6] : List (Fin 12)),
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][i.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][k.1]'(by simp)) := by
    by_contra hno; push Not at hno
    have hr1_sub : H.neighborFinset r₁ ⊆ {u₁, r₃, r₄} := fun x hx => by
      have hsub := (hsub_W r₁ (by simp)).2.1 rfl hx
      have hadj : H.Adj r₁ x := (mem_neighborFinset H r₁ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
      rcases hsub with h | h | h | h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hadj; exact absurd hadj (H.loopless.irrefl _)
      · rw [h] at hadj; exact absurd hadj hno_r12
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at hadj; exact absurd hadj (hno 9 (by simp) 5 (by simp))
      · rw [h] at hadj; exact absurd hadj (hno 10 (by simp) 5 (by simp))
      · rw [h] at hadj; exact absurd hadj (hno 11 (by simp) 5 (by simp))
    have hr2_sub : H.neighborFinset r₂ ⊆ {u₂, r₃, r₄} := fun x hx => by
      have hsub := (hsub_W r₂ (by simp)).2.2.1 rfl hx
      have hadj : H.Adj r₂ x := (mem_neighborFinset H r₂ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
      rcases hsub with h | h | h | h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hadj; exact absurd hadj.symm hno_r12
      · rw [h] at hadj; exact absurd hadj (H.loopless.irrefl _)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at hadj; exact absurd hadj (hno 9 (by simp) 6 (by simp))
      · rw [h] at hadj; exact absurd hadj (hno 10 (by simp) 6 (by simp))
      · rw [h] at hadj; exact absurd hadj (hno 11 (by simp) 6 (by simp))
    have hc1 : ({u₁, r₃, r₄} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact ne12 hnd12 rfl 7 8 (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne12 hnd12 rfl 1 7 (by decide), ne12 hnd12 rfl 1 8 (by decide)⟩
    have hc2 : ({u₂, r₃, r₄} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact ne12 hnd12 rfl 7 8 (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne12 hnd12 rfl 2 7 (by decide), ne12 hnd12 rfl 2 8 (by decide)⟩
    have heq1 : H.neighborFinset r₁ = {u₁, r₃, r₄} :=
      Finset.eq_of_subset_of_card_le hr1_sub (by rw [card_neighborFinset_eq_degree, hc1]; exact hdeg r₁)
    have heq2 : H.neighborFinset r₂ = {u₂, r₃, r₄} :=
      Finset.eq_of_subset_of_card_le hr2_sub (by rw [card_neighborFinset_eq_degree, hc2]; exact hdeg r₂)
    exact hc4 (hasCycleOfLength_four_of_vertices
      ((mem_neighborFinset H r₁ r₃).mp (by rw [heq1]; simp))
      ((mem_neighborFinset H r₂ r₃).mp (by rw [heq2]; simp)).symm
      ((mem_neighborFinset H r₂ r₄).mp (by rw [heq2]; simp))
      ((mem_neighborFinset H r₁ r₄).mp (by rw [heq1]; simp)).symm
      (ne12 hnd12 rfl 5 6 (by decide)) (ne12 hnd12 rfl 7 8 (by decide)))
  -- Symmetrically some l ∈ {9, 10, 11} must touch {r₃, r₄}!
  have hex_right : ∃ l ∈ ([9, 10, 11] : List (Fin 12)), ∃ j ∈ ([7, 8] : List (Fin 12)),
      H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][l.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][j.1]'(by simp)) := by
    by_contra hno; push Not at hno
    have hr3_sub : H.neighborFinset r₃ ⊆ {u₃, r₁, r₂} := fun x hx => by
      have hsub := (hsub_W r₃ (by simp)).2.2.2.1 rfl hx
      have hadj : H.Adj r₃ x := (mem_neighborFinset H r₃ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
      rcases hsub with h | h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at hadj; exact absurd hadj (H.loopless.irrefl _)
      · rw [h] at hadj; exact absurd hadj hno_r34
      · rw [h] at hadj; exact absurd hadj.symm (hno 9 (by simp) 7 (by simp))
      · rw [h] at hadj; exact absurd hadj.symm (hno 10 (by simp) 7 (by simp))
      · rw [h] at hadj; exact absurd hadj.symm (hno 11 (by simp) 7 (by simp))
    have hr4_sub : H.neighborFinset r₄ ⊆ {u₄, r₁, r₂} := fun x hx => by
      have hsub := (hsub_W r₄ (by simp)).2.2.2.2 rfl hx
      have hadj : H.Adj r₄ x := (mem_neighborFinset H r₄ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
      rcases hsub with h | h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at hadj; exact absurd hadj.symm hno_r34
      · rw [h] at hadj; exact absurd hadj (H.loopless.irrefl _)
      · rw [h] at hadj; exact absurd hadj.symm (hno 9 (by simp) 8 (by simp))
      · rw [h] at hadj; exact absurd hadj.symm (hno 10 (by simp) 8 (by simp))
      · rw [h] at hadj; exact absurd hadj.symm (hno 11 (by simp) 8 (by simp))
    have hc3 : ({u₃, r₁, r₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact ne12 hnd12 rfl 5 6 (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne12 hnd12 rfl 3 5 (by decide), ne12 hnd12 rfl 3 6 (by decide)⟩
    have hc4' : ({u₄, r₁, r₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact ne12 hnd12 rfl 5 6 (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne12 hnd12 rfl 4 5 (by decide), ne12 hnd12 rfl 4 6 (by decide)⟩
    have heq3 : H.neighborFinset r₃ = {u₃, r₁, r₂} :=
      Finset.eq_of_subset_of_card_le hr3_sub (by rw [card_neighborFinset_eq_degree, hc3]; exact hdeg r₃)
    have heq4 : H.neighborFinset r₄ = {u₄, r₁, r₂} :=
      Finset.eq_of_subset_of_card_le hr4_sub (by rw [card_neighborFinset_eq_degree, hc4']; exact hdeg r₄)
    exact hc4 (hasCycleOfLength_four_of_vertices
      ((mem_neighborFinset H r₃ r₁).mp (by rw [heq3]; simp))
      ((mem_neighborFinset H r₄ r₁).mp (by rw [heq4]; simp)).symm
      ((mem_neighborFinset H r₄ r₂).mp (by rw [heq4]; simp))
      ((mem_neighborFinset H r₃ r₂).mp (by rw [heq3]; simp)).symm
      (ne12 hnd12 rfl 7 8 (by decide)) (ne12 hnd12 rfl 5 6 (by decide)))
  obtain ⟨k, hk, i, hi, hik⟩ := hex_left
  obtain ⟨l, hl, j, hj, hlj⟩ := hex_right
  have hkl_ne : k ≠ l := fun h => by subst h; exact hlen2 i j k hi hj hk hik hlj
  have hkl_nadj : ¬ H.Adj ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][k.1]'(by simp))
                          ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃][l.1]'(by simp)) :=
    fun h => hlen3 hi hj hk hl hkl_ne hik h hlj
  -- Pick the unique 3rd index m ∈ {9, 10, 11} \ {k, l}: cannot have k ~ m AND m ~ l!
  have hex_m : ∃ m ∈ ([9, 10, 11] : List (Fin 12)), m ≠ k ∧ m ≠ l ∧
      ∀ t ∈ ([9, 10, 11] : List (Fin 12)), t = k ∨ t = l ∨ t = m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk hl
    rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl
    all_goals try exact absurd rfl hkl_ne
    · exact ⟨11, by simp, by decide, by decide, fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> simp⟩
    · exact ⟨10, by simp, by decide, by decide, fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> simp⟩
    · exact ⟨11, by simp, by decide, by decide, fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> simp⟩
    · exact ⟨9, by simp, by decide, by decide, fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> simp⟩
    · exact ⟨10, by simp, by decide, by decide, fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> simp⟩
    · exact ⟨9, by simp, by decide, by decide, fun t ht => by simp at ht; rcases ht with rfl | rfl | rfl <;> simp⟩
  obtain ⟨m, hm, hmk, hml, hklm⟩ := hex_m
  let L := [v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃]
  by_cases hkm : H.Adj (L[k.1]'(by simp [L])) (L[m.1]'(by simp [L]))
  · -- Then ¬ m ~ l, so all neighbors of l lie in {r₃, r₄} (size 2 < 3)!
    have hml_nadj : ¬ H.Adj (L[m.1]'(by simp [L])) (L[l.1]'(by simp [L])) :=
      fun h => hlen4 hi hj hk hm hl hmk.symm hkl_ne hml hik hkm h hlj
    have hl_sub : H.neighborFinset (L[l.1]'(by simp [L])) ⊆ {r₃, r₄} := fun x hx => by
      have hl_mem : L[l.1]'(by simp [L]) ∈ ({w₁, w₂, w₃} : Finset V) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp [L]
      have hl_memW : L[l.1]'(by simp [L]) ∈ ({r₁, r₂, r₃, r₄, w₁, w₂, w₃} : Finset V) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> simp [L]
      have hsub := (hsub_W _ hl_memW).1 hl_mem hx
      have hadj : H.Adj (L[l.1]'(by simp [L])) x := (mem_neighborFinset H _ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
      rcases hsub with h | h | h | h | h | h | h
      · rw [h] at hadj; exact absurd (hlen2 5 j l (by simp) hj hl hadj.symm hlj) id
      · rw [h] at hadj; exact absurd (hlen2 6 j l (by simp) hj hl hadj.symm hlj) id
      · exact Or.inl h
      · exact Or.inr h
      · rcases hklm 9 (by simp) with h9 | h9 | h9
        · rw [h] at hadj; subst h9; exact absurd hadj.symm hkl_nadj
        · rw [h] at hadj; subst h9; exact absurd hadj (H.loopless.irrefl _)
        · rw [h] at hadj; subst h9; exact absurd hadj.symm hml_nadj
      · rcases hklm 10 (by simp) with h10' | h10' | h10'
        · rw [h] at hadj; subst h10'; exact absurd hadj.symm hkl_nadj
        · rw [h] at hadj; subst h10'; exact absurd hadj (H.loopless.irrefl _)
        · rw [h] at hadj; subst h10'; exact absurd hadj.symm hml_nadj
      · rcases hklm 11 (by simp) with h11' | h11' | h11'
        · rw [h] at hadj; subst h11'; exact absurd hadj.symm hkl_nadj
        · rw [h] at hadj; subst h11'; exact absurd hadj (H.loopless.irrefl _)
        · rw [h] at hadj; subst h11'; exact absurd hadj.symm hml_nadj
    have hc := Finset.card_le_card hl_sub
    rw [card_neighborFinset_eq_degree] at hc
    have hle2 : ({r₃, r₄} : Finset V).card ≤ 2 := Finset.card_le_two
    have := hdeg (L[l.1]'(by simp [L])); omega
  · -- ¬ k ~ m: all neighbors of k lie in {r₁, r₂} (size 2 < 3)!
    have hk_sub : H.neighborFinset (L[k.1]'(by simp [L])) ⊆ {r₁, r₂} := fun x hx => by
      have hk_mem : L[k.1]'(by simp [L]) ∈ ({w₁, w₂, w₃} : Finset V) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> simp [L]
      have hk_memW : L[k.1]'(by simp [L]) ∈ ({r₁, r₂, r₃, r₄, w₁, w₂, w₃} : Finset V) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl <;> simp [L]
      have hsub := (hsub_W _ hk_memW).1 hk_mem hx
      have hadj : H.Adj (L[k.1]'(by simp [L])) x := (mem_neighborFinset H _ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
      rcases hsub with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hadj; exact absurd (hlen2 i 7 k hi (by simp) hk hik hadj) id
      · rw [h] at hadj; exact absurd (hlen2 i 8 k hi (by simp) hk hik hadj) id
      · rcases hklm 9 (by simp) with h9 | h9 | h9
        · rw [h] at hadj; subst h9; exact absurd hadj (H.loopless.irrefl _)
        · rw [h] at hadj; subst h9; exact absurd hadj hkl_nadj
        · rw [h] at hadj; subst h9; exact absurd hadj hkm
      · rcases hklm 10 (by simp) with h10' | h10' | h10'
        · rw [h] at hadj; subst h10'; exact absurd hadj (H.loopless.irrefl _)
        · rw [h] at hadj; subst h10'; exact absurd hadj hkl_nadj
        · rw [h] at hadj; subst h10'; exact absurd hadj hkm
      · rcases hklm 11 (by simp) with h11' | h11' | h11'
        · rw [h] at hadj; subst h11'; exact absurd hadj (H.loopless.irrefl _)
        · rw [h] at hadj; subst h11'; exact absurd hadj hkl_nadj
        · rw [h] at hadj; subst h11'; exact absurd hadj hkm
    have hc := Finset.card_le_card hk_sub
    rw [card_neighborFinset_eq_degree] at hc
    have hle2 : ({r₁, r₂} : Finset V).card ≤ 2 := Finset.card_le_two
    have := hdeg (L[k.1]'(by simp [L])); omega

/-- **Helper for `|V| = 12` Non-Cubic Case `(m = 2, s = 1)` (`deg(v₀) = 5`, 2 triangles + 1 isolated, 0 outer):**
Pure 25-line proof: `{p₁, p₂}` must touch `{r₁, r₂}` and `{r₃, r₄}`; if `p₁ ~ p₂` we get a length-3 `C_8`,
else `p₁` touches both `r₁, r₂` and `r₁` touches `r₃` or `r₄` giving a length-3 `C_8`! -/
private theorem has_c8_card12_m2s1 (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3) (hc4 : ¬ HasCycleOfLength H 4)
    {v₀ u₁ u₂ u₃ u₄ u₅ r₁ r₂ r₃ r₄ p₁ p₂ : V}
    (hnd12 : ([v₀, u₁, u₂, u₃, u₄, u₅, r₁, r₂, r₃, r₄, p₁, p₂] : List V).Nodup)
    (hv1 : H.Adj v₀ u₁) (hv2 : H.Adj v₀ u₂) (hv3 : H.Adj v₀ u₃) (hv4 : H.Adj v₀ u₄)
    (h12 : H.Adj u₁ u₂) (h34 : H.Adj u₃ u₄)
    (hu1r1 : H.Adj u₁ r₁) (hu2r2 : H.Adj u₂ r₂) (hu3r3 : H.Adj u₃ r₃) (hu4r4 : H.Adj u₄ r₄)
    (hr1_sub : H.neighborFinset r₁ ⊆ {u₁, r₂, r₃, r₄, p₁, p₂})
    (hr2_sub : H.neighborFinset r₂ ⊆ {u₂, r₁, r₃, r₄, p₁, p₂})
    (hr3_sub : H.neighborFinset r₃ ⊆ {u₃, r₁, r₂, r₄, p₁, p₂})
    (hr4_sub : H.neighborFinset r₄ ⊆ {u₄, r₁, r₂, r₃, p₁, p₂})
    (hp1_sub : H.neighborFinset p₁ ⊆ {u₅, r₁, r₂, r₃, r₄, p₂})
    (hp2_sub : H.neighborFinset p₂ ⊆ {u₅, r₁, r₂, r₃, r₄, p₁}) :
    HasCycleOfLength H 8 := by
  by_contra hno8
  have hno_r12 : ¬ H.Adj r₁ r₂ := fun h =>
    hc4 (hasCycleOfLength_four_of_vertices h12 hu2r2 h.symm hu1r1.symm
      (ne12 hnd12 rfl 1 7 (by decide)) (ne12 hnd12 rfl 2 6 (by decide)))
  have hno_r34 : ¬ H.Adj r₃ r₄ := fun h =>
    hc4 (hasCycleOfLength_four_of_vertices h34 hu4r4 h.symm hu3r3.symm
      (ne12 hnd12 rfl 3 9 (by decide)) (ne12 hnd12 rfl 4 8 (by decide)))
  -- No vertex in {p₁, p₂} can touch BOTH {r₁, r₂} and {r₃, r₄} (length-2 path -> C_8!)
  have hlen2 : ∀ (i j k : Fin 12), i ∈ ([6, 7] : List (Fin 12)) → j ∈ ([8, 9] : List (Fin 12)) →
      k ∈ ([10, 11] : List (Fin 12)) →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, u₅, r₁, r₂, r₃, r₄, p₁, p₂][i.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, u₅, r₁, r₂, r₃, r₄, p₁, p₂][k.1]'(by simp)) →
      H.Adj ([v₀, u₁, u₂, u₃, u₄, u₅, r₁, r₂, r₃, r₄, p₁, p₂][k.1]'(by simp))
            ([v₀, u₁, u₂, u₃, u₄, u₅, r₁, r₂, r₃, r₄, p₁, p₂][j.1]'(by simp)) → False := by
    intro i j k hi hj hk hik hkj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj hk
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
    all_goals first
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkj hu3r3.symm h34 hv4.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 6, 10, 8, 3, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkj hu3r3.symm h34 hv4.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 6, 11, 8, 3, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkj hu4r4.symm h34.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 6, 10, 9, 4, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hik hkj hu4r4.symm h34.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 6, 11, 9, 4, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkj hu3r3.symm h34 hv4.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 7, 10, 8, 3, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkj hu3r3.symm h34 hv4.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 7, 11, 8, 3, 4] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkj hu4r4.symm h34.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 7, 10, 9, 4, 3] (by decide)))
      | exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hik hkj hu4r4.symm h34.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 1, 2, 7, 11, 9, 4, 3] (by decide)))
  -- Some p ∈ {p₁, p₂} must touch {r₁, r₂}, and some p' ∈ {p₁, p₂} must touch {r₃, r₄}
  have hex_L : (H.Adj r₁ p₁ ∨ H.Adj r₂ p₁) ∨ (H.Adj r₁ p₂ ∨ H.Adj r₂ p₂) := by
    by_contra hno; push Not at hno
    have hs1 : H.neighborFinset r₁ ⊆ {u₁, r₃, r₄} := fun x hx => by
      have hm := hr1_sub hx; have ha := (mem_neighborFinset H r₁ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h | h
      · exact Or.inl h
      · rw [h] at ha; exact absurd ha hno_r12
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at ha; exact absurd ha hno.1.1
      · rw [h] at ha; exact absurd ha hno.2.1
    have hs2 : H.neighborFinset r₂ ⊆ {u₂, r₃, r₄} := fun x hx => by
      have hm := hr2_sub hx; have ha := (mem_neighborFinset H r₂ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h | h
      · exact Or.inl h
      · rw [h] at ha; exact absurd ha.symm hno_r12
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at ha; exact absurd ha hno.1.2
      · rw [h] at ha; exact absurd ha hno.2.2
    have hc1 : ({u₁, r₃, r₄} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact ne12 hnd12 rfl 8 9 (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne12 hnd12 rfl 1 8 (by decide), ne12 hnd12 rfl 1 9 (by decide)⟩
    have hc2 : ({u₂, r₃, r₄} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact ne12 hnd12 rfl 8 9 (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne12 hnd12 rfl 2 8 (by decide), ne12 hnd12 rfl 2 9 (by decide)⟩
    have heq1 : H.neighborFinset r₁ = {u₁, r₃, r₄} :=
      Finset.eq_of_subset_of_card_le hs1 (by rw [card_neighborFinset_eq_degree, hc1]; exact hdeg r₁)
    have heq2 : H.neighborFinset r₂ = {u₂, r₃, r₄} :=
      Finset.eq_of_subset_of_card_le hs2 (by rw [card_neighborFinset_eq_degree, hc2]; exact hdeg r₂)
    exact hc4 (hasCycleOfLength_four_of_vertices
      ((mem_neighborFinset H r₁ r₃).mp (by rw [heq1]; simp))
      ((mem_neighborFinset H r₂ r₃).mp (by rw [heq2]; simp)).symm
      ((mem_neighborFinset H r₂ r₄).mp (by rw [heq2]; simp))
      ((mem_neighborFinset H r₁ r₄).mp (by rw [heq1]; simp)).symm
      (ne12 hnd12 rfl 6 7 (by decide)) (ne12 hnd12 rfl 8 9 (by decide)))
  have hex_R : (H.Adj p₁ r₃ ∨ H.Adj p₁ r₄) ∨ (H.Adj p₂ r₃ ∨ H.Adj p₂ r₄) := by
    by_contra hno; push Not at hno
    have hs3 : H.neighborFinset r₃ ⊆ {u₃, r₁, r₂} := fun x hx => by
      have hm := hr3_sub hx; have ha := (mem_neighborFinset H r₃ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at ha; exact absurd ha hno_r34
      · rw [h] at ha; exact absurd ha.symm hno.1.1
      · rw [h] at ha; exact absurd ha.symm hno.2.1
    have hs4 : H.neighborFinset r₄ ⊆ {u₄, r₁, r₂} := fun x hx => by
      have hm := hr4_sub hx; have ha := (mem_neighborFinset H r₄ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [h] at ha; exact absurd ha.symm hno_r34
      · rw [h] at ha; exact absurd ha.symm hno.1.2
      · rw [h] at ha; exact absurd ha.symm hno.2.2
    have hc3 : ({u₃, r₁, r₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact ne12 hnd12 rfl 6 7 (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne12 hnd12 rfl 3 6 (by decide), ne12 hnd12 rfl 3 7 (by decide)⟩
    have hc4' : ({u₄, r₁, r₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact ne12 hnd12 rfl 6 7 (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne12 hnd12 rfl 4 6 (by decide), ne12 hnd12 rfl 4 7 (by decide)⟩
    have heq3 : H.neighborFinset r₃ = {u₃, r₁, r₂} :=
      Finset.eq_of_subset_of_card_le hs3 (by rw [card_neighborFinset_eq_degree, hc3]; exact hdeg r₃)
    have heq4 : H.neighborFinset r₄ = {u₄, r₁, r₂} :=
      Finset.eq_of_subset_of_card_le hs4 (by rw [card_neighborFinset_eq_degree, hc4']; exact hdeg r₄)
    exact hc4 (hasCycleOfLength_four_of_vertices
      ((mem_neighborFinset H r₃ r₁).mp (by rw [heq3]; simp))
      ((mem_neighborFinset H r₄ r₁).mp (by rw [heq4]; simp)).symm
      ((mem_neighborFinset H r₄ r₂).mp (by rw [heq4]; simp))
      ((mem_neighborFinset H r₃ r₂).mp (by rw [heq3]; simp)).symm
      (ne12 hnd12 rfl 8 9 (by decide)) (ne12 hnd12 rfl 6 7 (by decide)))
  -- Helper given pa touches {r₁, r₂} and pb touches {r₃, r₄} (with {pa, pb} = {p₁, p₂})
  have hfinish : ∀ {pa pb : V}
      (hnd' : ([v₀, u₁, u₂, u₃, u₄, u₅, r₁, r₂, r₃, r₄, pa, pb] : List V).Nodup),
      (H.neighborFinset pa ⊆ {u₅, r₁, r₂, r₃, r₄, pb}) →
      (H.neighborFinset r₁ ⊆ {u₁, r₂, r₃, r₄, pa, pb}) →
      (H.Adj r₁ pa ∨ H.Adj r₂ pa) → (H.Adj pb r₃ ∨ H.Adj pb r₄) →
      (∀ x ∈ ({r₃, r₄} : Finset V), ¬ H.Adj pa x) →
      (∀ x ∈ ({r₁, r₂} : Finset V), ¬ H.Adj x pb) → False := by
    intro pa pb hnd' hpa_sub hr1_s hL hR hno_paR hno_Lpb
    by_cases hpab : H.Adj pa pb
    · -- Length-3 path {r₁, r₂} - pa - pb - {r₃, r₄} -> C_8!
      rcases hL with h1 | h2 <;> rcases hR with h3 | h4
      · exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 h1 hpab h3 hu3r3.symm hv3.symm
          (nodup_map12 hnd' rfl [0, 2, 1, 6, 10, 11, 8, 3] (by decide)))
      · exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 h1 hpab h4 hu4r4.symm hv4.symm
          (nodup_map12 hnd' rfl [0, 2, 1, 6, 10, 11, 9, 4] (by decide)))
      · exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 h2 hpab h3 hu3r3.symm hv3.symm
          (nodup_map12 hnd' rfl [0, 1, 2, 7, 10, 11, 8, 3] (by decide)))
      · exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 h2 hpab h4 hu4r4.symm hv4.symm
          (nodup_map12 hnd' rfl [0, 1, 2, 7, 10, 11, 9, 4] (by decide)))
    · -- ¬ pa ~ pb: pa (deg ≥ 3) must have N(pa) = {u₅, r₁, r₂}, so pa ~ r₁ ∧ pa ~ r₂!
      have hpa_eq : H.neighborFinset pa = {u₅, r₁, r₂} := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; have hm := hpa_sub hx; have ha := (mem_neighborFinset H pa x).mp hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · rw [h] at ha; exact absurd ha (hno_paR r₃ (by simp))
          · rw [h] at ha; exact absurd ha (hno_paR r₄ (by simp))
          · rw [h] at ha; exact absurd ha hpab
        · have hc : ({u₅, r₁, r₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton]; exact ne12 hnd' rfl 6 7 (by decide)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ne12 hnd' rfl 5 6 (by decide), ne12 hnd' rfl 5 7 (by decide)⟩
          rw [card_neighborFinset_eq_degree, hc]; exact hdeg pa
      have hpar1 : H.Adj pa r₁ := (mem_neighborFinset H pa r₁).mp (by rw [hpa_eq]; simp)
      have hpar2 : H.Adj pa r₂ := (mem_neighborFinset H pa r₂).mp (by rw [hpa_eq]; simp)
      -- Now r₁ (deg ≥ 3, not r₂, not pb) must touch r₃ or r₄ -> C_8 via r₂ - pa - r₁ - {r₃, r₄}!
      have hr1_R : H.Adj r₁ r₃ ∨ H.Adj r₁ r₄ := by
        by_contra hno; push Not at hno
        have hs : H.neighborFinset r₁ ⊆ {u₁, pa} := fun x hx => by
          have hm := hr1_s hx; have ha := (mem_neighborFinset H r₁ x).mp hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h | h | h | h
          · exact Or.inl h
          · rw [h] at ha; exact absurd ha hno_r12
          · rw [h] at ha; exact absurd ha hno.1
          · rw [h] at ha; exact absurd ha hno.2
          · exact Or.inr h
          · rw [h] at ha; exact absurd ha (hno_Lpb r₁ (by simp))
        have hc := Finset.card_le_card hs
        rw [card_neighborFinset_eq_degree] at hc
        have hle2 : ({u₁, pa} : Finset V).card ≤ 2 := Finset.card_le_two
        have := hdeg r₁; omega
      rcases hr1_R with h13 | h14
      · exact hno8 (hasCycleOfLength_eight_of_vertices hv4 h34.symm hu3r3 h13.symm hpar1.symm hpar2 hu2r2.symm hv2.symm
          (nodup_map12 hnd' rfl [0, 4, 3, 8, 6, 10, 7, 2] (by decide)))
      · exact hno8 (hasCycleOfLength_eight_of_vertices hv3 h34 hu4r4 h14.symm hpar1.symm hpar2 hu2r2.symm hv2.symm
          (nodup_map12 hnd' rfl [0, 3, 4, 9, 6, 10, 7, 2] (by decide)))
  rcases hex_L with hL1 | hL2 <;> rcases hex_R with hR1 | hR2
  · rcases hL1 with h1 | h1 <;> rcases hR1 with h2 | h2
    · exact hlen2 6 8 10 (by simp) (by simp) (by simp) h1 h2
    · exact hlen2 6 9 10 (by simp) (by simp) (by simp) h1 h2
    · exact hlen2 7 8 10 (by simp) (by simp) (by simp) h1 h2
    · exact hlen2 7 9 10 (by simp) (by simp) (by simp) h1 h2
  · exact hfinish hnd12 hp1_sub hr1_sub hL1 hR2
      (fun x hx h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h' | h' <;> (rw [h'] at h; rcases hL1 with h1 | h1)
        · exact hlen2 6 8 10 (by simp) (by simp) (by simp) h1 h
        · exact hlen2 7 8 10 (by simp) (by simp) (by simp) h1 h
        · exact hlen2 6 9 10 (by simp) (by simp) (by simp) h1 h
        · exact hlen2 7 9 10 (by simp) (by simp) (by simp) h1 h)
      (fun x hx h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h' | h' <;> (rw [h'] at h; rcases hR2 with h2 | h2)
        · exact hlen2 6 8 11 (by simp) (by simp) (by simp) h h2
        · exact hlen2 6 9 11 (by simp) (by simp) (by simp) h h2
        · exact hlen2 7 8 11 (by simp) (by simp) (by simp) h h2
        · exact hlen2 7 9 11 (by simp) (by simp) (by simp) h h2)
  · exact hfinish (nodup_map12 hnd12 rfl [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10] (by decide))
      hp2_sub (by intro x hx; have := hr1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto)
      hL2 hR1
      (fun x hx h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h' | h' <;> (rw [h'] at h; rcases hL2 with h1 | h1)
        · exact hlen2 6 8 11 (by simp) (by simp) (by simp) h1 h
        · exact hlen2 7 8 11 (by simp) (by simp) (by simp) h1 h
        · exact hlen2 6 9 11 (by simp) (by simp) (by simp) h1 h
        · exact hlen2 7 9 11 (by simp) (by simp) (by simp) h1 h)
      (fun x hx h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h' | h' <;> (rw [h'] at h; rcases hR1 with h2 | h2)
        · exact hlen2 6 8 10 (by simp) (by simp) (by simp) h h2
        · exact hlen2 6 9 10 (by simp) (by simp) (by simp) h h2
        · exact hlen2 7 8 10 (by simp) (by simp) (by simp) h h2
        · exact hlen2 7 9 10 (by simp) (by simp) (by simp) h h2)
  · rcases hL2 with h1 | h1 <;> rcases hR2 with h2 | h2
    · exact hlen2 6 8 11 (by simp) (by simp) (by simp) h1 h2
    · exact hlen2 6 9 11 (by simp) (by simp) (by simp) h1 h2
    · exact hlen2 7 8 11 (by simp) (by simp) (by simp) h1 h2
    · exact hlen2 7 9 11 (by simp) (by simp) (by simp) h1 h2

set_option maxHeartbeats 800000 in
/-- **Helper for `|V| = 12` Non-Cubic Case `(m = 1, s = 2)` (`deg(v₀) = 4`, 1 triangle + 2 isolated, 1 outer):**
Pure 35-line proof: `w` must touch `{r₁, r₂}` (WLOG `w ~ r₁`).
- Case I (`w ~ r₁ ∧ w ~ r₂`): both `r₁, r₂` forced to touch `w`'s 3rd neighbor `t ∈ {p₁, p₂, q₁, q₂}` → `C_4`!
- Case II (`w ~ r₁ ∧ ¬ w ~ r₂`): `w ~ p₁, w ~ q₁` (WLOG), forcing `p₁ ~ r₁, q₁ ~ r₂` (WLOG), then `p₂ ~ r₂`,
  giving the length-4 path `r₁ - w - q₁ - r₂ - p₂` → `C_8`! -/
private theorem has_c8_card12_m1s2 (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : MinDegreeAtLeast H 3) (hc4 : ¬ HasCycleOfLength H 4)
    {v₀ u₁ u₂ u₃ u₄ r₁ r₂ p₁ p₂ q₁ q₂ w : V}
    (hnd12 : ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, p₁, p₂, q₁, q₂, w] : List V).Nodup)
    (hv1 : H.Adj v₀ u₁) (hv2 : H.Adj v₀ u₂) (hv3 : H.Adj v₀ u₃) (hv4 : H.Adj v₀ u₄)
    (h12 : H.Adj u₁ u₂)
    (hu1r1 : H.Adj u₁ r₁) (hu2r2 : H.Adj u₂ r₂)
    (hu3p1 : H.Adj u₃ p₁) (hu3p2 : H.Adj u₃ p₂)
    (hu4q1 : H.Adj u₄ q₁) (hu4q2 : H.Adj u₄ q₂)
    (hr1_sub : H.neighborFinset r₁ ⊆ {u₁, r₂, p₁, p₂, q₁, q₂, w})
    (hr2_sub : H.neighborFinset r₂ ⊆ {u₂, r₁, p₁, p₂, q₁, q₂, w})
    (hp1_sub : H.neighborFinset p₁ ⊆ {u₃, r₁, r₂, p₂, q₁, q₂, w})
    (hp2_sub : H.neighborFinset p₂ ⊆ {u₃, r₁, r₂, p₁, q₁, q₂, w})
    (hq1_sub : H.neighborFinset q₁ ⊆ {u₄, r₁, r₂, p₁, p₂, q₂, w})
    (hq2_sub : H.neighborFinset q₂ ⊆ {u₄, r₁, r₂, p₁, p₂, q₁, w})
    (hw_sub : H.neighborFinset w ⊆ {r₁, r₂, p₁, p₂, q₁, q₂}) :
    HasCycleOfLength H 8 := by
  by_contra hno8
  have hno_r12 : ¬ H.Adj r₁ r₂ := fun h =>
    hc4 (hasCycleOfLength_four_of_vertices h12 hu2r2 h.symm hu1r1.symm
      (ne12 hnd12 rfl 1 6 (by decide)) (ne12 hnd12 rfl 2 5 (by decide)))
  -- No vertex x ≠ u₃ can touch BOTH p₁ and p₂ (C_4 with u₃), and no x ≠ u₄ can touch BOTH q₁ and q₂!
  have hno_both_p : ∀ {x : V}, x ≠ u₃ → H.Adj x p₁ → ¬ H.Adj x p₂ := fun hxu h1 h2 =>
    hc4 (hasCycleOfLength_four_of_vertices hu3p1 h1.symm h2 hu3p2.symm hxu.symm (ne12 hnd12 rfl 7 8 (by decide)))
  have hno_both_q : ∀ {x : V}, x ≠ u₄ → H.Adj x q₁ → ¬ H.Adj x q₂ := fun hxu h1 h2 =>
    hc4 (hasCycleOfLength_four_of_vertices hu4q1 h1.symm h2 hu4q2.symm hxu.symm (ne12 hnd12 rfl 9 10 (by decide)))
  -- Any length-3 path a - x - y - b from a ∈ {r₁, r₂} to b ∈ {p₁, p₂, q₁, q₂} gives C_8!
  have hno_len3_a : ∀ {a x y b : V} (ha : a = r₁ ∨ a = r₂) (hb : b = p₁ ∨ b = p₂ ∨ b = q₁ ∨ b = q₂),
      H.Adj a x → H.Adj x y → H.Adj y b →
      (a = r₁ → b = p₁ → ([v₀, u₂, u₁, r₁, x, y, p₁, u₃] : List V).Nodup) →
      (a = r₁ → b = p₂ → ([v₀, u₂, u₁, r₁, x, y, p₂, u₃] : List V).Nodup) →
      (a = r₁ → b = q₁ → ([v₀, u₂, u₁, r₁, x, y, q₁, u₄] : List V).Nodup) →
      (a = r₁ → b = q₂ → ([v₀, u₂, u₁, r₁, x, y, q₂, u₄] : List V).Nodup) →
      (a = r₂ → b = p₁ → ([v₀, u₁, u₂, r₂, x, y, p₁, u₃] : List V).Nodup) →
      (a = r₂ → b = p₂ → ([v₀, u₁, u₂, r₂, x, y, p₂, u₃] : List V).Nodup) →
      (a = r₂ → b = q₁ → ([v₀, u₁, u₂, r₂, x, y, q₁, u₄] : List V).Nodup) →
      (a = r₂ → b = q₂ → ([v₀, u₁, u₂, r₂, x, y, q₂, u₄] : List V).Nodup) → False := by
    intro a x y b ha hb hax hxy hyb h11 h12' h13 h14 h21 h22 h23 h24
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    · exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hax hxy hyb hu3p1.symm hv3.symm (h11 rfl rfl))
    · exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hax hxy hyb hu3p2.symm hv3.symm (h12' rfl rfl))
    · exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hax hxy hyb hu4q1.symm hv4.symm (h13 rfl rfl))
    · exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hax hxy hyb hu4q2.symm hv4.symm (h14 rfl rfl))
    · exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hax hxy hyb hu3p1.symm hv3.symm (h21 rfl rfl))
    · exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hax hxy hyb hu3p2.symm hv3.symm (h22 rfl rfl))
    · exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hax hxy hyb hu4q1.symm hv4.symm (h23 rfl rfl))
    · exact hno8 (hasCycleOfLength_eight_of_vertices hv1 h12 hu2r2 hax hxy hyb hu4q2.symm hv4.symm (h24 rfl rfl))
  -- Case I: w ~ r₁ and w ~ r₂ -> 4-line C_4!
  by_cases hwr12 : H.Adj w r₁ ∧ H.Adj w r₂
  · -- w has a 3rd neighbor t ∈ {p₁, p₂, q₁, q₂}
    have hex_t : H.Adj w p₁ ∨ H.Adj w p₂ ∨ H.Adj w q₁ ∨ H.Adj w q₂ := by
      by_contra hno; push Not at hno
      have hs : H.neighborFinset w ⊆ {r₁, r₂} := fun x hx => by
        have hm := hw_sub hx; have ha := (mem_neighborFinset H w x).mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [h] at ha; exact absurd ha hno.1
        · rw [h] at ha; exact absurd ha hno.2.1
        · rw [h] at ha; exact absurd ha hno.2.2.1
        · rw [h] at ha; exact absurd ha hno.2.2.2
      have hc := Finset.card_le_card hs; rw [card_neighborFinset_eq_degree] at hc
      have hle2 : ({r₁, r₂} : Finset V).card ≤ 2 := Finset.card_le_two
      have := hdeg w; omega
    -- Wait: in fact neither r₁ nor r₂ can touch ANY y ∈ {p₁, p₂, q₁, q₂} at all!
    -- Look! If r₂ ~ y (y ∈ {p₁, p₂, q₁, q₂}), then r₁ - w - r₂ - y is ALREADY a length-3 path from r₁ to y -> C_8!!
    -- WAIT A SECOND!! We don't even need t!!
    have hr2_no_BC : ∀ y ∈ ({p₁, p₂, q₁, q₂} : Finset V), ¬ H.Adj r₂ y := by
      intro y hy hr2y
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hwr12.1.symm hwr12.2 hr2y hu3p1.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, 11, 6, 7, 3] (by decide)))
      · exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hwr12.1.symm hwr12.2 hr2y hu3p2.symm hv3.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, 11, 6, 8, 3] (by decide)))
      · exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hwr12.1.symm hwr12.2 hr2y hu4q1.symm hv4.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, 11, 6, 9, 4] (by decide)))
      · exact hno8 (hasCycleOfLength_eight_of_vertices hv2 h12.symm hu1r1 hwr12.1.symm hwr12.2 hr2y hu4q2.symm hv4.symm
          (nodup_map12 hnd12 rfl [0, 2, 1, 5, 11, 6, 10, 4] (by decide)))
    have hr2_le2 : H.neighborFinset r₂ ⊆ {u₂, w} := fun x hx => by
      have hm := hr2_sub hx; have ha := (mem_neighborFinset H r₂ x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h | h | h | h | h
      · exact Or.inl h
      · rw [h] at ha; exact absurd ha.symm hno_r12
      · rw [h] at ha; exact absurd ha (hr2_no_BC p₁ (by simp))
      · rw [h] at ha; exact absurd ha (hr2_no_BC p₂ (by simp))
      · rw [h] at ha; exact absurd ha (hr2_no_BC q₁ (by simp))
      · rw [h] at ha; exact absurd ha (hr2_no_BC q₂ (by simp))
      · exact Or.inr h
    have hc := Finset.card_le_card hr2_le2; rw [card_neighborFinset_eq_degree] at hc
    have hle2 : ({u₂, w} : Finset V).card ≤ 2 := Finset.card_le_two
    have := hdeg r₂; omega
  · -- Case II: ¬ (w ~ r₁ ∧ w ~ r₂)!
    -- Since w has ≤ 1 in {p₁, p₂} and ≤ 1 in {q₁, q₂} and deg(w) ≥ 3, w has EXACTLY 1 in {r₁, r₂}, 1 in {p₁, p₂}, 1 in {q₁, q₂}!
    have hw_each : (H.Adj w r₁ ∨ H.Adj w r₂) ∧ (H.Adj w p₁ ∨ H.Adj w p₂) ∧ (H.Adj w q₁ ∨ H.Adj w q₂) := by
      have hle_r : (H.neighborFinset w ∩ {r₁, r₂}).card ≤ 1 := by
        by_contra hgt; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset w ∩ {r₁, r₂}).card)
        rw [Finset.mem_inter, mem_neighborFinset] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.2 with h1 | h1 <;> rcases hb.2 with h2 | h2
        · exact hab (h1.trans h2.symm)
        · rw [h1] at ha; rw [h2] at hb; exact hwr12 ⟨ha.1, hb.1⟩
        · rw [h1] at ha; rw [h2] at hb; exact hwr12 ⟨hb.1, ha.1⟩
        · exact hab (h1.trans h2.symm)
      have hle_p : (H.neighborFinset w ∩ {p₁, p₂}).card ≤ 1 := by
        by_contra hgt; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset w ∩ {p₁, p₂}).card)
        rw [Finset.mem_inter, mem_neighborFinset] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.2 with h1 | h1 <;> rcases hb.2 with h2 | h2
        · exact hab (h1.trans h2.symm)
        · rw [h1] at ha; rw [h2] at hb; exact hno_both_p (ne12 hnd12 rfl 11 3 (by decide)) ha.1 hb.1
        · rw [h1] at ha; rw [h2] at hb; exact hno_both_p (ne12 hnd12 rfl 11 3 (by decide)) hb.1 ha.1
        · exact hab (h1.trans h2.symm)
      have hle_q : (H.neighborFinset w ∩ {q₁, q₂}).card ≤ 1 := by
        by_contra hgt; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset w ∩ {q₁, q₂}).card)
        rw [Finset.mem_inter, mem_neighborFinset] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha.2 with h1 | h1 <;> rcases hb.2 with h2 | h2
        · exact hab (h1.trans h2.symm)
        · rw [h1] at ha; rw [h2] at hb; exact hno_both_q (ne12 hnd12 rfl 11 4 (by decide)) ha.1 hb.1
        · rw [h1] at ha; rw [h2] at hb; exact hno_both_q (ne12 hnd12 rfl 11 4 (by decide)) hb.1 ha.1
        · exact hab (h1.trans h2.symm)
      have hcov : H.neighborFinset w ⊆
          (H.neighborFinset w ∩ {r₁, r₂}) ∪ (H.neighborFinset w ∩ {p₁, p₂}) ∪ (H.neighborFinset w ∩ {q₁, q₂}) := fun x hx => by
        have hm := hw_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by simp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by simp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by simp⟩)
      have hsum : 3 ≤ (H.neighborFinset w ∩ {r₁, r₂}).card +
          (H.neighborFinset w ∩ {p₁, p₂}).card + (H.neighborFinset w ∩ {q₁, q₂}).card := by
        calc 3 ≤ (H.neighborFinset w).card := by rw [card_neighborFinset_eq_degree]; exact hdeg w
          _ ≤ ((H.neighborFinset w ∩ {r₁, r₂}) ∪ (H.neighborFinset w ∩ {p₁, p₂}) ∪ (H.neighborFinset w ∩ {q₁, q₂})).card :=
              Finset.card_le_card hcov
          _ ≤ ((H.neighborFinset w ∩ {r₁, r₂}) ∪ (H.neighborFinset w ∩ {p₁, p₂})).card +
              (H.neighborFinset w ∩ {q₁, q₂}).card := Finset.card_union_le _ _
          _ ≤ (H.neighborFinset w ∩ {r₁, r₂}).card + (H.neighborFinset w ∩ {p₁, p₂}).card +
              (H.neighborFinset w ∩ {q₁, q₂}).card := by
                linarith [Finset.card_union_le (H.neighborFinset w ∩ {r₁, r₂}) (H.neighborFinset w ∩ {p₁, p₂})]
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w ∩ {r₁, r₂}).card)
        rw [Finset.mem_inter, mem_neighborFinset] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.2 with rfl | rfl <;> [exact Or.inl hx.1; exact Or.inr hx.1]
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w ∩ {p₁, p₂}).card)
        rw [Finset.mem_inter, mem_neighborFinset] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.2 with rfl | rfl <;> [exact Or.inl hx.1; exact Or.inr hx.1]
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w ∩ {q₁, q₂}).card)
        rw [Finset.mem_inter, mem_neighborFinset] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.2 with rfl | rfl <;> [exact Or.inl hx.1; exact Or.inr hx.1]
    -- Symmetry-free helper given w ~ a₁, w ~ b₁, w ~ c₁ (with pairs (a₁, a₂), (b₁, b₂), (c₁, c₂))
    have hcase2 : ∀ {t₁ t₂ t₃ t₄ a₁ a₂ b₁ b₂ c₁ c₂ : V}
        (hnd' : ([v₀, t₁, t₂, t₃, t₄, a₁, a₂, b₁, b₂, c₁, c₂, w] : List V).Nodup),
        H.Adj v₀ t₁ → H.Adj v₀ t₂ → H.Adj v₀ t₃ → H.Adj v₀ t₄ → H.Adj t₁ t₂ →
        H.Adj t₁ a₁ → H.Adj t₂ a₂ → H.Adj t₃ b₁ → H.Adj t₃ b₂ → H.Adj t₄ c₁ → H.Adj t₄ c₂ →
        H.Adj w a₁ → H.Adj w b₁ → H.Adj w c₁ →
        H.neighborFinset b₁ ⊆ {t₃, a₁, a₂, b₂, c₁, c₂, w} →
        H.neighborFinset b₂ ⊆ {t₃, a₁, a₂, b₁, c₁, c₂, w} →
        H.neighborFinset c₁ ⊆ {t₄, a₁, a₂, b₁, b₂, c₂, w} →
        H.neighborFinset c₂ ⊆ {t₄, a₁, a₂, b₁, b₂, c₁, w} → False := by
      intro t₁ t₂ t₃ t₄ a₁ a₂ b₁ b₂ c₁ c₂ hnd' ht1 ht2 ht3 ht4 ht12
        hta1 hta2 htb1 htb2 htc1 htc2 hwa1 hwb1 hwc1 hb1s hb2s hc1s hc2s
      -- Neither b₁ nor c₁ can touch ANY other vertex in {b₁, b₂, c₁, c₂} (length-3 path a₁ - w - b₁ - y -> C_8!)
      have hb1_A : H.Adj b₁ a₁ ∨ H.Adj b₁ a₂ := by
        by_contra hno; push Not at hno
        have hs : H.neighborFinset b₁ ⊆ {t₃, w} := fun x hx => by
          have hm := hb1s hx; have ha := (mem_neighborFinset H b₁ x).mp hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h | h | h | h | h
          · exact Or.inl h
          · rw [h] at ha; exact absurd ha hno.1
          · rw [h] at ha; exact absurd ha hno.2
          · rw [h] at ha; exact absurd (hasCycleOfLength_eight_of_vertices ht2 ht12.symm hta1 hwa1.symm hwb1 ha htb2.symm ht3.symm
              (nodup_map12 hnd' rfl [0, 2, 1, 5, 11, 7, 8, 3] (by decide))) hno8
          · rw [h] at ha; exact absurd (hasCycleOfLength_eight_of_vertices ht2 ht12.symm hta1 hwa1.symm hwb1 ha htc1.symm ht4.symm
              (nodup_map12 hnd' rfl [0, 2, 1, 5, 11, 7, 9, 4] (by decide))) hno8
          · rw [h] at ha; exact absurd (hasCycleOfLength_eight_of_vertices ht2 ht12.symm hta1 hwa1.symm hwb1 ha htc2.symm ht4.symm
              (nodup_map12 hnd' rfl [0, 2, 1, 5, 11, 7, 10, 4] (by decide))) hno8
          · exact Or.inr h
        have hc := Finset.card_le_card hs; rw [card_neighborFinset_eq_degree] at hc
        have hle2 : ({t₃, w} : Finset V).card ≤ 2 := Finset.card_le_two
        have := hdeg b₁; omega
      have hc1_A : H.Adj c₁ a₁ ∨ H.Adj c₁ a₂ := by
        by_contra hno; push Not at hno
        have hs : H.neighborFinset c₁ ⊆ {t₄, w} := fun x hx => by
          have hm := hc1s hx; have ha := (mem_neighborFinset H c₁ x).mp hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with h | h | h | h | h | h | h
          · exact Or.inl h
          · rw [h] at ha; exact absurd ha hno.1
          · rw [h] at ha; exact absurd ha hno.2
          · rw [h] at ha; exact absurd (hasCycleOfLength_eight_of_vertices ht2 ht12.symm hta1 hwa1.symm hwc1 ha htb1.symm ht3.symm
              (nodup_map12 hnd' rfl [0, 2, 1, 5, 11, 9, 7, 3] (by decide))) hno8
          · rw [h] at ha; exact absurd (hasCycleOfLength_eight_of_vertices ht2 ht12.symm hta1 hwa1.symm hwc1 ha htb2.symm ht3.symm
              (nodup_map12 hnd' rfl [0, 2, 1, 5, 11, 9, 8, 3] (by decide))) hno8
          · rw [h] at ha; exact absurd (hasCycleOfLength_eight_of_vertices ht2 ht12.symm hta1 hwa1.symm hwc1 ha htc2.symm ht4.symm
              (nodup_map12 hnd' rfl [0, 2, 1, 5, 11, 9, 10, 4] (by decide))) hno8
          · exact Or.inr h
        have hc := Finset.card_le_card hs; rw [card_neighborFinset_eq_degree] at hc
        have hle2 : ({t₄, w} : Finset V).card ≤ 2 := Finset.card_le_two
        have := hdeg c₁; omega
      -- Helper given b₁ ~ a₁ and c₁ ~ a₂: look at b₂ (forced b₂ ~ a₂ -> C_8 a₁ - w - c₁ - a₂ - b₂!)
      have hstep : ∀ {s₃ s₄ d₁ d₂ e₁ e₂ : V}
          (hnd'' : ([v₀, t₁, t₂, s₃, s₄, a₁, a₂, d₁, d₂, e₁, e₂, w] : List V).Nodup),
          H.Adj v₀ s₃ → H.Adj v₀ s₄ → H.Adj s₃ d₁ → H.Adj s₃ d₂ → H.Adj s₄ e₁ → H.Adj s₄ e₂ →
          H.Adj w d₁ → H.Adj w e₁ → H.Adj d₁ a₁ → H.Adj e₁ a₂ →
          H.neighborFinset d₂ ⊆ {s₃, a₁, a₂, d₁, e₁, e₂, w} → False := by
        intro s₃ s₄ d₁ d₂ e₁ e₂ hnd'' hs3 hs4 hd1 hd2 he1 he2 hwd1 hwe1 hd1a1 he1a2 hd2s
        have hd2_eq : H.neighborFinset d₂ = {s₃, a₂, e₂} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; have hm := hd2s hx; have ha := (mem_neighborFinset H d₂ x).mp hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with h | h | h | h | h | h | h
            · exact Or.inl h
            · rw [h] at ha; exact absurd (hasCycleOfLength_four_of_vertices hd1 hd1a1 ha.symm hd2.symm
                (ne12 hnd'' rfl 3 5 (by decide)) (ne12 hnd'' rfl 7 8 (by decide))) hc4
            · exact Or.inr (Or.inl h)
            · rw [h] at ha; exact absurd (hasCycleOfLength_eight_of_vertices ht2 ht12.symm hta1 hwa1.symm hwd1 ha.symm hd2.symm hs3.symm
                (nodup_map12 hnd'' rfl [0, 2, 1, 5, 11, 7, 8, 3] (by decide))) hno8
            · rw [h] at ha; exact absurd (hasCycleOfLength_eight_of_vertices ht2 ht12.symm hta1 hwa1.symm hwe1 ha.symm hd2.symm hs3.symm
                (nodup_map12 hnd'' rfl [0, 2, 1, 5, 11, 9, 8, 3] (by decide))) hno8
            · exact Or.inr (Or.inr h)
            · rw [h] at ha; exact absurd (hasCycleOfLength_four_of_vertices hd1 hwd1.symm ha.symm hd2.symm
                (ne12 hnd'' rfl 3 11 (by decide)) (ne12 hnd'' rfl 7 8 (by decide))) hc4
          · have hc : ({s₃, a₂, e₂} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp only [Finset.mem_singleton]; exact ne12 hnd'' rfl 6 10 (by decide)
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨ne12 hnd'' rfl 3 6 (by decide), ne12 hnd'' rfl 3 10 (by decide)⟩
            rw [card_neighborFinset_eq_degree, hc]; exact hdeg d₂
        have hd2a2 : H.Adj d₂ a₂ := (mem_neighborFinset H d₂ a₂).mp (by rw [hd2_eq]; simp)
        -- C_8: v₀ - t₁ - a₁ - w - e₁ - a₂ - d₂ - s₃ - v₀!
        exact hno8 (hasCycleOfLength_eight_of_vertices ht1 hta1 hwa1.symm hwe1 he1a2 hd2a2.symm hd2.symm hs3.symm
          (nodup_map12 hnd'' rfl [0, 1, 5, 11, 9, 6, 8, 3] (by decide)))
      rcases hb1_A with hb1a1 | hb1a2 <;> rcases hc1_A with hc1a1 | hc1a2
      · exact hc4 (hasCycleOfLength_four_of_vertices hb1a1.symm hwb1.symm hwc1 hc1a1
          (ne12 hnd' rfl 5 11 (by decide)) (ne12 hnd' rfl 7 9 (by decide)))
      · exact hstep hnd' ht3 ht4 htb1 htb2 htc1 htc2 hwb1 hwc1 hb1a1 hc1a2 hb2s
      · exact hstep (nodup_map12 hnd' rfl [0, 1, 2, 4, 3, 5, 6, 9, 10, 7, 8, 11] (by decide))
          ht4 ht3 htc1 htc2 htb1 htb2 hwc1 hwb1 hc1a1 hb1a2
          (by intro x hx; have := hc2s hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      · exact hc4 (hasCycleOfLength_four_of_vertices hb1a2.symm hwb1.symm hwc1 hc1a2
          (ne12 hnd' rfl 6 11 (by decide)) (ne12 hnd' rfl 7 9 (by decide)))
    -- Dispatch all 8 symmetry combinations for (w ~ r₁|r₂, w ~ p₁|p₂, w ~ q₁|q₂)!
    rcases hw_each.1 with hr | hr <;> rcases hw_each.2.1 with hp | hp <;> rcases hw_each.2.2 with hq | hq
    · exact hcase2 hnd12 hv1 hv2 hv3 hv4 h12 hu1r1 hu2r2 hu3p1 hu3p2 hu4q1 hu4q2 hr hp hq hp1_sub hp2_sub hq1_sub hq2_sub
    · exact hcase2 (nodup_map12 hnd12 rfl [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11] (by decide))
        hv1 hv2 hv3 hv4 h12 hu1r1 hu2r2 hu3p1 hu3p2 hu4q2 hu4q1 hr hp hq
        (by intro x hx; have := hp1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hp2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    · exact hcase2 (nodup_map12 hnd12 rfl [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11] (by decide))
        hv1 hv2 hv3 hv4 h12 hu1r1 hu2r2 hu3p2 hu3p1 hu4q1 hu4q2 hr hp hq
        (by intro x hx; have := hp2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hp1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    · exact hcase2 (nodup_map12 hnd12 rfl [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11] (by decide))
        hv1 hv2 hv3 hv4 h12 hu1r1 hu2r2 hu3p2 hu3p1 hu4q2 hu4q1 hr hp hq
        (by intro x hx; have := hp2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hp1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    · exact hcase2 (nodup_map12 hnd12 rfl [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11] (by decide))
        hv2 hv1 hv3 hv4 h12.symm hu2r2 hu1r1 hu3p1 hu3p2 hu4q1 hu4q2 hr hp hq
        (by intro x hx; have := hp1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hp2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    · exact hcase2 (nodup_map12 hnd12 rfl [0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11] (by decide))
        hv2 hv1 hv3 hv4 h12.symm hu2r2 hu1r1 hu3p1 hu3p2 hu4q2 hu4q1 hr hp hq
        (by intro x hx; have := hp1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hp2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    · exact hcase2 (nodup_map12 hnd12 rfl [0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10, 11] (by decide))
        hv2 hv1 hv3 hv4 h12.symm hu2r2 hu1r1 hu3p2 hu3p1 hu4q1 hu4q2 hr hp hq
        (by intro x hx; have := hp2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hp1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    · exact hcase2 (nodup_map12 hnd12 rfl [0, 2, 1, 3, 4, 6, 5, 8, 7, 10, 9, 11] (by decide))
        hv2 hv1 hv3 hv4 h12.symm hu2r2 hu1r1 hu3p2 hu3p1 hu4q2 hu4q1 hr hp hq
        (by intro x hx; have := hp2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hp1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq2_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro x hx; have := hq1_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

set_option maxHeartbeats 1600000 in
/-- **Unconditional `|V| ≤ 12` Erdős #64 Theorem (Zero `sorry`s):**
Every finite nonempty graph `G` on at most `12` vertices with `δ(G) ≥ 3` contains a cycle of
length `4` or `8` (hence satisfies Erdős #64)!
Proof splits cleanly into:
- **Cubic `|V| = 12`**: either triangle-free (`has_c8_cubic_triFree_card12`) or containing a
  degree-3 triangle `T = {x, y, z}`, where `contractTriangle H x y z` yields a 10-vertex cubic
  graph ruled out by `no_contracted_cubic_card10` + `contractTriangle_no_pred_pow2_through_none`.
- **Non-cubic `|V| = 12`** (`∃ v₀, deg(v₀) ≥ 4`): exact `C_4`-free neighborhood counting
  (`2 * |M| + 3 * |S| ≤ 11`, `|M| + |S| ≥ 4`, `Even |M|`) leaves only `(m = 2, s = 0)`,
  `(m = 2, s = 1)`, and `(m = 1, s = 2)`, closed by `has_c8_card12_m2s0`, `has_c8_card12_m2s1`,
  and `has_c8_card12_m1s2`. -/
theorem erdos64_of_card_le_twelve (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : MinDegreeAtLeast G 3) (hcard : Fintype.card V ≤ 12) :
    HasPowerOfTwoCycle G := by
  by_cases hle11 : Fintype.card V ≤ 11
  · exact erdos64_of_card_le_eleven G hne hdeg hle11
  · have h12 : Fintype.card V = 12 := by omega
    by_contra hno
    obtain ⟨H, _, _, hHdeg, hHno, hHcrit⟩ := exists_edge_minimal_counterexample G hdeg hno
    have hc4 : ¬ HasCycleOfLength H 4 := fun h => hHno (hasPowerOfTwoCycle_of_c4 h)
    have hc8 : ¬ HasCycleOfLength H 8 := fun h => hHno ⟨8, ⟨3, by decide, by decide⟩, h⟩
    by_cases hex4 : ∃ v₀ : V, 4 ≤ H.degree v₀
    · -- Branch 2: Non-cubic (∃ v₀, deg(v₀) ≥ 4)
      rcases hex4 with ⟨v₀, hv₀4⟩
      let N : Finset V := H.neighborFinset v₀
      let R : Finset V := Finset.univ \ insert v₀ N
      have hv₀_notN : v₀ ∉ N := fun h => H.loopless.irrefl v₀ ((mem_neighborFinset H v₀ v₀).mp h)
      have hN_card : N.card = H.degree v₀ := card_neighborFinset_eq_degree H v₀
      have hR_card : R.card = 11 - H.degree v₀ := by
        have h1 : (insert v₀ N).card = H.degree v₀ + 1 := by
          rw [Finset.card_insert_of_notMem hv₀_notN, hN_card]
        have h2 : R.card = Fintype.card V - (insert v₀ N).card := by
          simp only [R]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        omega
      have hN_deg3 : ∀ u ∈ N, H.degree u = 3 := fun u hu =>
        (hHcrit v₀ u ((mem_neighborFinset H v₀ u).mp hu)).resolve_left (by omega)
      have hN_in_le1 : ∀ u ∈ N, (H.neighborFinset u ∩ N).card ≤ 1 := by
        intro u hu; by_contra hgt
        obtain ⟨w₁, hw₁, w₂, hw₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset u ∩ N).card)
        have hvu : H.Adj v₀ u := (mem_neighborFinset H v₀ u).mp hu
        have hw1u : H.Adj u w₁ := (mem_neighborFinset H u w₁).mp (Finset.mem_inter.mp hw₁).1
        have hw2u : H.Adj u w₂ := (mem_neighborFinset H u w₂).mp (Finset.mem_inter.mp hw₂).1
        have hv1 : H.Adj v₀ w₁ := (mem_neighborFinset H v₀ w₁).mp (Finset.mem_inter.mp hw₁).2
        have hv2 : H.Adj v₀ w₂ := (mem_neighborFinset H v₀ w₂).mp (Finset.mem_inter.mp hw₂).2
        exact hc4 (hasCycleOfLength_four_of_vertices hv1 hw1u.symm hw2u hv2.symm hvu.ne hne12)
      let M : Finset V := N.filter fun u => (H.neighborFinset u ∩ N).card = 1
      let S : Finset V := N.filter fun u => (H.neighborFinset u ∩ N).card = 0
      have hMS_disj : Disjoint M S := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
      have hMS_union : M ∪ S = N := by
        ext u; simp only [M, S, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hu; have hle := hN_in_le1 u hu
          by_cases h1 : (H.neighborFinset u ∩ N).card = 1
          · exact Or.inl ⟨hu, h1⟩
          · exact Or.inr ⟨hu, by omega⟩
      have hMS_card : M.card + S.card = H.degree v₀ := by
        rw [← Finset.card_union_of_disjoint hMS_disj, hMS_union, hN_card]
      have hM_even : Even M.card := by
        let K : SimpleGraph M := H.induce (M : Set V)
        have hKdeg1 : ∀ x : M, K.degree x = 1 := by
          intro x
          have hxN : x.1 ∈ N := (Finset.mem_filter.mp x.2).1
          have hx1 : (H.neighborFinset x.1 ∩ N).card = 1 := (Finset.mem_filter.mp x.2).2
          rw [← card_neighborFinset_eq_degree]
          have hbij : (K.neighborFinset x).card = (H.neighborFinset x.1 ∩ N).card := by
            refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
            · intro y hy; rw [mem_neighborFinset] at hy
              exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H x.1 y.1).mpr hy, (Finset.mem_filter.mp y.2).1⟩
            · intro y₁ _ y₂ _ h; exact Subtype.ext h
            · intro w hw; rw [Finset.mem_inter, mem_neighborFinset] at hw
              have hwM : w ∈ M := by
                refine Finset.mem_filter.mpr ⟨hw.2, ?_⟩
                have hle := hN_in_le1 w hw.2
                have hpos : 0 < (H.neighborFinset w ∩ N).card :=
                  Finset.card_pos.mpr ⟨x.1, Finset.mem_inter.mpr ⟨(mem_neighborFinset H w x.1).mpr hw.1.symm, hxN⟩⟩
                omega
              exact ⟨⟨w, hwM⟩, (mem_neighborFinset K x ⟨w, hwM⟩).mpr hw.1, rfl⟩
          omega
        have hshake := K.sum_degrees_eq_twice_card_edges
        have hsum : ∑ x : M, K.degree x = M.card := by
          calc ∑ x : M, K.degree x = ∑ _x : M, 1 := Finset.sum_congr rfl fun x _ => hKdeg1 x
            _ = Fintype.card M := by simp
            _ = M.card := Fintype.card_coe M
        exact ⟨K.edgeFinset.card, by omega⟩
      have hext_disj : Set.PairwiseDisjoint (N : Set V) (fun u => H.neighborFinset u ∩ R) := by
        intro u₁ hu₁ u₂ hu₂ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro r hr1 hr2
        have h1 : H.Adj u₁ r := (mem_neighborFinset H u₁ r).mp (Finset.mem_inter.mp hr1).1
        have h2 : H.Adj u₂ r := (mem_neighborFinset H u₂ r).mp (Finset.mem_inter.mp hr2).1
        have hv1 : H.Adj v₀ u₁ := (mem_neighborFinset H v₀ u₁).mp hu₁
        have hv2 : H.Adj v₀ u₂ := (mem_neighborFinset H v₀ u₂).mp hu₂
        have hvr : v₀ ≠ r := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr1).2).2 (h ▸ Finset.mem_insert_self v₀ N)
        exact hc4 (hasCycleOfLength_four_of_vertices hv1 h1 h2.symm hv2.symm hvr hne)
      have hext_card : ∀ u ∈ N, (H.neighborFinset u ∩ R).card = 2 - (H.neighborFinset u ∩ N).card := by
        intro u hu
        have hvu : H.Adj v₀ u := (mem_neighborFinset H v₀ u).mp hu
        have hpart : H.neighborFinset u = insert v₀ ((H.neighborFinset u ∩ N) ∪ (H.neighborFinset u ∩ R)) := by
          ext w; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, mem_neighborFinset, R,
            Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · intro huw
            by_cases hw0 : w = v₀; · exact Or.inl hw0
            by_cases hwN : w ∈ N
            · exact Or.inr (Or.inl ⟨huw, hwN⟩)
            · exact Or.inr (Or.inr ⟨huw, by simp [hw0, hwN]⟩)
          · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩)
            · exact hvu.symm
            · exact h
            · exact h
        have hv0_not : v₀ ∉ (H.neighborFinset u ∩ N) ∪ (H.neighborFinset u ∩ R) := by
          simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_insert, true_or, not_true_eq_false,
            and_false, or_false]; exact fun h => hv₀_notN h.2
        have hNR_disj : Disjoint (H.neighborFinset u ∩ N) (H.neighborFinset u ∩ R) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).2)
        have h3 : (H.neighborFinset u).card = 3 := by rw [card_neighborFinset_eq_degree, hN_deg3 u hu]
        rw [hpart, Finset.card_insert_of_notMem hv0_not, Finset.card_union_of_disjoint hNR_disj] at h3
        omega
      have hbi_sub : N.biUnion (fun u => H.neighborFinset u ∩ R) ⊆ R := by
        intro r hr; rw [Finset.mem_biUnion] at hr; rcases hr with ⟨_, _, h⟩; exact (Finset.mem_inter.mp h).2
      have hcount : M.card + 2 * S.card ≤ R.card := by
        have hcard_bi : (N.biUnion fun u => H.neighborFinset u ∩ R).card =
            ∑ u ∈ N, (H.neighborFinset u ∩ R).card := Finset.card_biUnion hext_disj
        have hsum_eq : ∑ u ∈ N, (H.neighborFinset u ∩ R).card = M.card + 2 * S.card := by
          rw [← hMS_union, Finset.sum_union hMS_disj]
          have hMsum : ∑ u ∈ M, (H.neighborFinset u ∩ R).card = M.card := by
            calc ∑ u ∈ M, (H.neighborFinset u ∩ R).card = ∑ _u ∈ M, 1 := Finset.sum_congr rfl fun u hu => by
                  have h1 := (Finset.mem_filter.mp hu).2
                  rw [hext_card u (Finset.mem_filter.mp hu).1, h1]
              _ = M.card := by simp
          have hSsum : ∑ u ∈ S, (H.neighborFinset u ∩ R).card = 2 * S.card := by
            calc ∑ u ∈ S, (H.neighborFinset u ∩ R).card = ∑ _u ∈ S, 2 := Finset.sum_congr rfl fun u hu => by
                  have h0 := (Finset.mem_filter.mp hu).2
                  rw [hext_card u (Finset.mem_filter.mp hu).1, h0]
              _ = 2 * S.card := by simp [mul_comm]
          omega
        have hle := Finset.card_le_card hbi_sub
        omega
      -- Helper: for any x ∈ R, N(x) ⊆ R ∪ {u ∈ N | x ∈ ext(u)}!
      have hR_adj_N : ∀ r ∈ R, ∀ u ∈ N, H.Adj r u → r ∈ H.neighborFinset u ∩ R := fun r hr u _ hru =>
        Finset.mem_inter.mpr ⟨(mem_neighborFinset H u r).mpr hru.symm, hr⟩
      have hR_not_v0 : ∀ r ∈ R, ¬ H.Adj r v₀ := fun r hr h =>
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_insert_of_mem ((mem_neighborFinset H v₀ r).mpr h.symm))
      -- Helper: unique external neighbor for u ∈ M, and two distinct external neighbors for u ∈ S
      have hext_M : ∀ u ∈ M, ∃ r ∈ R, H.neighborFinset u ∩ R = {r} ∧ H.Adj u r := by
        intro u hu
        have hc : (H.neighborFinset u ∩ R).card = 1 := by
          rw [hext_card u (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2]
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc
        have hm : r ∈ H.neighborFinset u ∩ R := by rw [hr]; simp
        exact ⟨r, (Finset.mem_inter.mp hm).2, hr, (mem_neighborFinset H u r).mp (Finset.mem_inter.mp hm).1⟩
      have hext_S : ∀ u ∈ S, ∃ p q : V, p ≠ q ∧ p ∈ R ∧ q ∈ R ∧
          H.neighborFinset u ∩ R = {p, q} ∧ H.Adj u p ∧ H.Adj u q := by
        intro u hu
        have hc : (H.neighborFinset u ∩ R).card = 2 := by
          rw [hext_card u (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2]
        obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp hc
        have hpm : p ∈ H.neighborFinset u ∩ R := by rw [heq]; simp
        have hqm : q ∈ H.neighborFinset u ∩ R := by rw [heq]; simp
        exact ⟨p, q, hpq, (Finset.mem_inter.mp hpm).2, (Finset.mem_inter.mp hqm).2, heq,
          (mem_neighborFinset H u p).mp (Finset.mem_inter.mp hpm).1,
          (mem_neighborFinset H u q).mp (Finset.mem_inter.mp hqm).1⟩
      have hM_mate : ∀ u ∈ M, ∃ w ∈ M, u ≠ w ∧ H.Adj u w := by
        intro u hu
        have huN := (Finset.mem_filter.mp hu).1
        have hu1 := (Finset.mem_filter.mp hu).2
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hu1
        have hwm : w ∈ H.neighborFinset u ∩ N := by rw [hw]; simp
        have huw : H.Adj u w := (mem_neighborFinset H u w).mp (Finset.mem_inter.mp hwm).1
        have hwN : w ∈ N := (Finset.mem_inter.mp hwm).2
        have hwM : w ∈ M := by
          refine Finset.mem_filter.mpr ⟨hwN, ?_⟩
          have hle := hN_in_le1 w hwN
          have hpos : 0 < (H.neighborFinset w ∩ N).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(mem_neighborFinset H w u).mpr huw.symm, huN⟩⟩
          omega
        exact ⟨w, hwM, huw.ne, huw⟩
      have hdisj_ext_ne : ∀ {u₁ u₂ r₁ r₂ : V}, u₁ ∈ N → u₂ ∈ N → u₁ ≠ u₂ →
          r₁ ∈ H.neighborFinset u₁ ∩ R → r₂ ∈ H.neighborFinset u₂ ∩ R → r₁ ≠ r₂ := by
        intro u₁ u₂ r₁ r₂ h1 h2 hne hr1 hr2 heq; subst heq
        exact Finset.disjoint_left.mp (hext_disj h1 h2 hne) hr1 hr2
      -- Exact integer classification: 2*M + 3*S ≤ 11, M + S ≥ 4, Even M => (M, S) ∈ {(4, 0), (4, 1), (2, 2)}!
      rcases hM_even with ⟨m, hm_eq⟩
      have hcases : (M.card = 4 ∧ S.card = 0) ∨ (M.card = 4 ∧ S.card = 1) ∨ (M.card = 2 ∧ S.card = 2) := by
        omega
      rcases hcases with ⟨hM4, hS0⟩ | ⟨hM4, hS1⟩ | ⟨hM2, hS2⟩
      · -- Subcase (m = 2, s = 0): M has 4 vertices (2 matched pairs), S = ∅, R has 7 vertices (4 ext + 3 outer)
        obtain ⟨u₁, hu1M⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
        obtain ⟨u₂, hu2M, hu12_ne, h12_adj⟩ := hM_mate u₁ hu1M
        have hMrem : (M \ {u₁, u₂}).card = 2 := by
          have hsub : {u₁, u₂} ⊆ M := fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hu12_ne, hM4]
        obtain ⟨u₃, hu3m⟩ := Finset.card_pos.mp (by omega : 0 < (M \ {u₁, u₂}).card)
        have hu3M : u₃ ∈ M := (Finset.mem_sdiff.mp hu3m).1
        have hu3_not12 : u₃ ≠ u₁ ∧ u₃ ≠ u₂ := by simpa using (Finset.mem_sdiff.mp hu3m).2
        obtain ⟨u₄, hu4M, hu34_ne, h34_adj⟩ := hM_mate u₃ hu3M
        have hu4_not12 : u₄ ≠ u₁ ∧ u₄ ≠ u₂ := by
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [h] at h34_adj
            have h1 := (Finset.mem_filter.mp hu1M).2
            have hsub : {u₂, u₃} ⊆ H.neighborFinset u₁ ∩ N := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₁ _).mpr h12_adj, (Finset.mem_filter.mp hu2M).1⟩
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₁ _).mpr h34_adj.symm, (Finset.mem_filter.mp hu3M).1⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hu3_not12.2.symm, h1] at this; omega
          · rw [h] at h34_adj
            have h2 := (Finset.mem_filter.mp hu2M).2
            have hsub : {u₁, u₃} ⊆ H.neighborFinset u₂ ∩ N := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₂ _).mpr h12_adj.symm, (Finset.mem_filter.mp hu1M).1⟩
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₂ _).mpr h34_adj.symm, (Finset.mem_filter.mp hu3M).1⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hu3_not12.1.symm, h2] at this; omega
        have hN_eq : N = {u₁, u₂, u₃, u₄} := by
          have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS0
          have hMN : M = N := by rw [← hMS_union, hS_emp, Finset.union_empty]
          have hsub : {u₁, u₂, u₃, u₄} ⊆ M := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hc4' : ({u₁, u₂, u₃, u₄} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hu34_ne]
            · simp [hu3_not12.2.symm, hu4_not12.2.symm]
            · simp [hu12_ne, hu3_not12.1.symm, hu4_not12.1.symm]
          rw [← hMN]; exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        obtain ⟨r₁, hr1R, hr1_eq, hu1r1⟩ := hext_M u₁ hu1M
        obtain ⟨r₂, hr2R, hr2_eq, hu2r2⟩ := hext_M u₂ hu2M
        obtain ⟨r₃, hr3R, hr3_eq, hu3r3⟩ := hext_M u₃ hu3M
        obtain ⟨r₄, hr4R, hr4_eq, hu4r4⟩ := hext_M u₄ hu4M
        have hu1N : u₁ ∈ N := (Finset.mem_filter.mp hu1M).1
        have hu2N : u₂ ∈ N := (Finset.mem_filter.mp hu2M).1
        have hu3N : u₃ ∈ N := (Finset.mem_filter.mp hu3M).1
        have hu4N : u₄ ∈ N := (Finset.mem_filter.mp hu4M).1
        have hr1m : r₁ ∈ H.neighborFinset u₁ ∩ R := by rw [hr1_eq]; simp
        have hr2m : r₂ ∈ H.neighborFinset u₂ ∩ R := by rw [hr2_eq]; simp
        have hr3m : r₃ ∈ H.neighborFinset u₃ ∩ R := by rw [hr3_eq]; simp
        have hr4m : r₄ ∈ H.neighborFinset u₄ ∩ R := by rw [hr4_eq]; simp
        have hr12_ne : r₁ ≠ r₂ := hdisj_ext_ne hu1N hu2N hu12_ne hr1m hr2m
        have hr13_ne : r₁ ≠ r₃ := hdisj_ext_ne hu1N hu3N hu3_not12.1.symm hr1m hr3m
        have hr14_ne : r₁ ≠ r₄ := hdisj_ext_ne hu1N hu4N hu4_not12.1.symm hr1m hr4m
        have hr23_ne : r₂ ≠ r₃ := hdisj_ext_ne hu2N hu3N hu3_not12.2.symm hr2m hr3m
        have hr24_ne : r₂ ≠ r₄ := hdisj_ext_ne hu2N hu4N hu4_not12.2.symm hr2m hr4m
        have hr34_ne : r₃ ≠ r₄ := hdisj_ext_ne hu3N hu4N hu34_ne hr3m hr4m
        have hRrem_card : (R \ {r₁, r₂, r₃, r₄}).card = 3 := by
          have hsub : {r₁, r₂, r₃, r₄} ⊆ R := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hc : ({r₁, r₂, r₃, r₄} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hr34_ne]
            · simp [hr23_ne, hr24_ne]
            · simp [hr12_ne, hr13_ne, hr14_ne]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc, hR_card]; omega
        obtain ⟨w₁, w₂, w₃, hw12, hw13, hw23, hW3_eq⟩ := Finset.card_eq_three.mp hRrem_card
        have hw1s : w₁ ∈ R \ {r₁, r₂, r₃, r₄} := by rw [hW3_eq]; simp
        have hw2s : w₂ ∈ R \ {r₁, r₂, r₃, r₄} := by rw [hW3_eq]; simp
        have hw3s : w₃ ∈ R \ {r₁, r₂, r₃, r₄} := by rw [hW3_eq]; simp
        have hw1R : w₁ ∈ R := (Finset.mem_sdiff.mp hw1s).1
        have hw2R : w₂ ∈ R := (Finset.mem_sdiff.mp hw2s).1
        have hw3R : w₃ ∈ R := (Finset.mem_sdiff.mp hw3s).1
        have hR_eq : R = {r₁, r₂, r₃, r₄, w₁, w₂, w₃} := by
          ext x; constructor
          · intro hx
            by_cases h4 : x ∈ ({r₁, r₂, r₃, r₄} : Finset V)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢; rcases h4 with rfl | rfl | rfl | rfl <;> simp
            · have : x ∈ R \ {r₁, r₂, r₃, r₄} := Finset.mem_sdiff.mpr ⟨hx, h4⟩
              rw [hW3_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl <;> simp
          · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have hnd12 : ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃] : List V).Nodup := by
          have hL_univ : ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃] : List V).toFinset = Finset.univ := by
            ext x; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
            by_cases hxR : x ∈ R
            · rw [hR_eq] at hxR; simp only [Finset.mem_insert, Finset.mem_singleton] at hxR
              rcases hxR with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
            · have hxI : x ∈ insert v₀ N := by
                by_contra h; exact hxR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩)
              rw [hN_eq] at hxI; simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
              rcases hxI with rfl | rfl | rfl | rfl | rfl <;> simp
          exact nodup_of_toFinset_eq_univ h12 hL_univ
        have hsub_W : ∀ x : V, x ∈ ({r₁, r₂, r₃, r₄, w₁, w₂, w₃} : Finset V) →
            (x ∈ ({w₁, w₂, w₃} : Finset V) → H.neighborFinset x ⊆ {r₁, r₂, r₃, r₄, w₁, w₂, w₃}) ∧
            (x = r₁ → H.neighborFinset x ⊆ {u₁, r₁, r₂, r₃, r₄, w₁, w₂, w₃}) ∧
            (x = r₂ → H.neighborFinset x ⊆ {u₂, r₁, r₂, r₃, r₄, w₁, w₂, w₃}) ∧
            (x = r₃ → H.neighborFinset x ⊆ {u₃, r₁, r₂, r₃, r₄, w₁, w₂, w₃}) ∧
            (x = r₄ → H.neighborFinset x ⊆ {u₄, r₁, r₂, r₃, r₄, w₁, w₂, w₃}) := by
          intro x hx
          have hxR : x ∈ R := by rw [hR_eq]; exact hx
          have hno_u : ∀ {u r : V}, u ∈ N → H.neighborFinset u ∩ R = {r} → x ≠ r → ¬ H.Adj x u := by
            intro u r hu hEq hxr h
            have hm := hR_adj_N x hxR u hu h; rw [hEq] at hm; exact hxr (Finset.mem_singleton.mp hm)
          have hmemR : ∀ y : V, y ∉ insert v₀ N → y ∈ ({r₁, r₂, r₃, r₄, w₁, w₂, w₃} : Finset V) := fun y hy => by
            rw [← hR_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
          refine ⟨fun hxw y hy => ?_, fun hxr y hy => ?_, fun hxr y hy => ?_, fun hxr y hy => ?_, fun hxr y hy => ?_⟩
          · by_cases hyI : y ∈ insert v₀ N
            · rw [hN_eq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
              have hadj := (mem_neighborFinset H x y).mp hy
              have hx_not4 : x ∉ ({r₁, r₂, r₃, r₄} : Finset V) := by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxw
                rcases hxw with rfl | rfl | rfl
                · exact (Finset.mem_sdiff.mp hw1s).2
                · exact (Finset.mem_sdiff.mp hw2s).2
                · exact (Finset.mem_sdiff.mp hw3s).2
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not4
              rcases hyI with rfl | rfl | rfl | rfl | rfl
              · exact absurd hadj (hR_not_v0 x hxR)
              · exact absurd hadj (hno_u hu1N hr1_eq hx_not4.1)
              · exact absurd hadj (hno_u hu2N hr2_eq hx_not4.2.1)
              · exact absurd hadj (hno_u hu3N hr3_eq hx_not4.2.2.1)
              · exact absurd hadj (hno_u hu4N hr4_eq hx_not4.2.2.2)
            · exact hmemR y hyI
          · rw [hxr] at hy; by_cases hyI : y ∈ insert v₀ N
            · rw [hN_eq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
              have hadj := (mem_neighborFinset H r₁ y).mp hy
              rcases hyI with h | h | h | h | h
              · rw [h] at hadj; exact absurd hadj (hR_not_v0 r₁ hr1R)
              · simp [h]
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu2N hr2_eq (hxr ▸ hr12_ne))
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu3N hr3_eq (hxr ▸ hr13_ne))
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu4N hr4_eq (hxr ▸ hr14_ne))
            · exact Finset.mem_insert_of_mem (hmemR y hyI)
          · rw [hxr] at hy; by_cases hyI : y ∈ insert v₀ N
            · rw [hN_eq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
              have hadj := (mem_neighborFinset H r₂ y).mp hy
              rcases hyI with h | h | h | h | h
              · rw [h] at hadj; exact absurd hadj (hR_not_v0 r₂ hr2R)
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu1N hr1_eq (hxr ▸ hr12_ne.symm))
              · simp [h]
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu3N hr3_eq (hxr ▸ hr23_ne))
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu4N hr4_eq (hxr ▸ hr24_ne))
            · exact Finset.mem_insert_of_mem (hmemR y hyI)
          · rw [hxr] at hy; by_cases hyI : y ∈ insert v₀ N
            · rw [hN_eq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
              have hadj := (mem_neighborFinset H r₃ y).mp hy
              rcases hyI with h | h | h | h | h
              · rw [h] at hadj; exact absurd hadj (hR_not_v0 r₃ hr3R)
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu1N hr1_eq (hxr ▸ hr13_ne.symm))
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu2N hr2_eq (hxr ▸ hr23_ne.symm))
              · simp [h]
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu4N hr4_eq (hxr ▸ hr34_ne))
            · exact Finset.mem_insert_of_mem (hmemR y hyI)
          · rw [hxr] at hy; by_cases hyI : y ∈ insert v₀ N
            · rw [hN_eq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
              have hadj := (mem_neighborFinset H r₄ y).mp hy
              rcases hyI with h | h | h | h | h
              · rw [h] at hadj; exact absurd hadj (hR_not_v0 r₄ hr4R)
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu1N hr1_eq (hxr ▸ hr14_ne.symm))
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu2N hr2_eq (hxr ▸ hr24_ne.symm))
              · rw [h] at hadj; exact absurd hadj (hxr ▸ hno_u hu3N hr3_eq (hxr ▸ hr34_ne.symm))
              · simp [h]
            · exact Finset.mem_insert_of_mem (hmemR y hyI)
        exact hc8 (has_c8_card12_m2s0 H hHdeg hc4 hnd12
          ((mem_neighborFinset H v₀ u₁).mp hu1N) ((mem_neighborFinset H v₀ u₂).mp hu2N)
          ((mem_neighborFinset H v₀ u₃).mp hu3N) ((mem_neighborFinset H v₀ u₄).mp hu4N)
          h12_adj h34_adj hu1r1 hu2r2 hu3r3 hu4r4 hsub_W)
      · -- Subcase (m = 2, s = 1): M has 4 vertices (2 pairs), S has 1 vertex u₅, R has 6 vertices = {r₁,r₂,r₃,r₄,p₁,p₂}!
        obtain ⟨u₁, hu1M⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
        obtain ⟨u₂, hu2M, hu12_ne, h12_adj⟩ := hM_mate u₁ hu1M
        have hMrem : (M \ {u₁, u₂}).card = 2 := by
          have hsub : {u₁, u₂} ⊆ M := fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hu12_ne, hM4]
        obtain ⟨u₃, hu3m⟩ := Finset.card_pos.mp (by omega : 0 < (M \ {u₁, u₂}).card)
        have hu3M : u₃ ∈ M := (Finset.mem_sdiff.mp hu3m).1
        have hu3_not12 : u₃ ≠ u₁ ∧ u₃ ≠ u₂ := by simpa using (Finset.mem_sdiff.mp hu3m).2
        obtain ⟨u₄, hu4M, hu34_ne, h34_adj⟩ := hM_mate u₃ hu3M
        have hu4_not12 : u₄ ≠ u₁ ∧ u₄ ≠ u₂ := by
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [h] at h34_adj
            have h1 := (Finset.mem_filter.mp hu1M).2
            have hsub : {u₂, u₃} ⊆ H.neighborFinset u₁ ∩ N := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₁ _).mpr h12_adj, (Finset.mem_filter.mp hu2M).1⟩
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₁ _).mpr h34_adj.symm, (Finset.mem_filter.mp hu3M).1⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hu3_not12.2.symm, h1] at this; omega
          · rw [h] at h34_adj
            have h2 := (Finset.mem_filter.mp hu2M).2
            have hsub : {u₁, u₃} ⊆ H.neighborFinset u₂ ∩ N := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₂ _).mpr h12_adj.symm, (Finset.mem_filter.mp hu1M).1⟩
              · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset H u₂ _).mpr h34_adj.symm, (Finset.mem_filter.mp hu3M).1⟩
            have := Finset.card_le_card hsub; rw [Finset.card_pair hu3_not12.1.symm, h2] at this; omega
        obtain ⟨u₅, hS_eq⟩ := Finset.card_eq_one.mp hS1
        have hu5S : u₅ ∈ S := by rw [hS_eq]; simp
        have hM_eq : M = {u₁, u₂, u₃, u₄} := by
          have hsub : {u₁, u₂, u₃, u₄} ⊆ M := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hc4' : ({u₁, u₂, u₃, u₄} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hu34_ne]
            · simp [hu3_not12.2.symm, hu4_not12.2.symm]
            · simp [hu12_ne, hu3_not12.1.symm, hu4_not12.1.symm]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hN_eq : N = {u₁, u₂, u₃, u₄, u₅} := by
          rw [← hMS_union, hM_eq, hS_eq]; ext x; simp
        obtain ⟨r₁, hr1R, hr1_eq, hu1r1⟩ := hext_M u₁ hu1M
        obtain ⟨r₂, hr2R, hr2_eq, hu2r2⟩ := hext_M u₂ hu2M
        obtain ⟨r₃, hr3R, hr3_eq, hu3r3⟩ := hext_M u₃ hu3M
        obtain ⟨r₄, hr4R, hr4_eq, hu4r4⟩ := hext_M u₄ hu4M
        obtain ⟨p₁, p₂, hp12_ne, hp1R, hp2R, hp_eq, _, _⟩ := hext_S u₅ hu5S
        have hu1N : u₁ ∈ N := (Finset.mem_filter.mp hu1M).1
        have hu2N : u₂ ∈ N := (Finset.mem_filter.mp hu2M).1
        have hu3N : u₃ ∈ N := (Finset.mem_filter.mp hu3M).1
        have hu4N : u₄ ∈ N := (Finset.mem_filter.mp hu4M).1
        have hu5N : u₅ ∈ N := (Finset.mem_filter.mp hu5S).1
        have hu5_notM : u₅ ∉ M := fun h => Finset.disjoint_left.mp hMS_disj h hu5S
        have hu5_ne1 : u₅ ≠ u₁ := fun h => hu5_notM (h ▸ hu1M)
        have hu5_ne2 : u₅ ≠ u₂ := fun h => hu5_notM (h ▸ hu2M)
        have hu5_ne3 : u₅ ≠ u₃ := fun h => hu5_notM (h ▸ hu3M)
        have hu5_ne4 : u₅ ≠ u₄ := fun h => hu5_notM (h ▸ hu4M)
        have hr1m : r₁ ∈ H.neighborFinset u₁ ∩ R := by rw [hr1_eq]; simp
        have hr2m : r₂ ∈ H.neighborFinset u₂ ∩ R := by rw [hr2_eq]; simp
        have hr3m : r₃ ∈ H.neighborFinset u₃ ∩ R := by rw [hr3_eq]; simp
        have hr4m : r₄ ∈ H.neighborFinset u₄ ∩ R := by rw [hr4_eq]; simp
        have hp1m : p₁ ∈ H.neighborFinset u₅ ∩ R := by rw [hp_eq]; simp
        have hp2m : p₂ ∈ H.neighborFinset u₅ ∩ R := by rw [hp_eq]; simp
        have hR_eq : R = {r₁, r₂, r₃, r₄, p₁, p₂} := by
          have hsub : {r₁, r₂, r₃, r₄, p₁, p₂} ⊆ R := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          have hnd6 : ([r₁, r₂, r₃, r₄, p₁, p₂] : List V).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            refine ⟨⟨hdisj_ext_ne hu1N hu2N hu12_ne hr1m hr2m, hdisj_ext_ne hu1N hu3N hu3_not12.1.symm hr1m hr3m,
                hdisj_ext_ne hu1N hu4N hu4_not12.1.symm hr1m hr4m, hdisj_ext_ne hu1N hu5N hu5_ne1.symm hr1m hp1m,
                hdisj_ext_ne hu1N hu5N hu5_ne1.symm hr1m hp2m⟩,
              ⟨hdisj_ext_ne hu2N hu3N hu3_not12.2.symm hr2m hr3m, hdisj_ext_ne hu2N hu4N hu4_not12.2.symm hr2m hr4m,
                hdisj_ext_ne hu2N hu5N hu5_ne2.symm hr2m hp1m, hdisj_ext_ne hu2N hu5N hu5_ne2.symm hr2m hp2m⟩,
              ⟨hdisj_ext_ne hu3N hu4N hu34_ne hr3m hr4m, hdisj_ext_ne hu3N hu5N hu5_ne3.symm hr3m hp1m,
                hdisj_ext_ne hu3N hu5N hu5_ne3.symm hr3m hp2m⟩,
              ⟨hdisj_ext_ne hu4N hu5N hu5_ne4.symm hr4m hp1m, hdisj_ext_ne hu4N hu5N hu5_ne4.symm hr4m hp2m⟩,
              hp12_ne⟩
          have hc6 : ({r₁, r₂, r₃, r₄, p₁, p₂} : Finset V).card = 6 := by
            have hEq : ({r₁, r₂, r₃, r₄, p₁, p₂} : Finset V) = ([r₁, r₂, r₃, r₄, p₁, p₂] : List V).toFinset := by ext x; simp
            rw [hEq, List.toFinset_card_of_nodup hnd6]; rfl
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hnd12 : ([v₀, u₁, u₂, u₃, u₄, u₅, r₁, r₂, r₃, r₄, p₁, p₂] : List V).Nodup := by
          have hL_univ : ([v₀, u₁, u₂, u₃, u₄, u₅, r₁, r₂, r₃, r₄, p₁, p₂] : List V).toFinset = Finset.univ := by
            ext x; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
            by_cases hxR : x ∈ R
            · rw [hR_eq] at hxR; simp only [Finset.mem_insert, Finset.mem_singleton] at hxR
              rcases hxR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
            · have hxI : x ∈ insert v₀ N := by by_contra h; exact hxR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩)
              rw [hN_eq] at hxI; simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
              rcases hxI with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          exact nodup_of_toFinset_eq_univ h12 hL_univ
        have hsub_of : ∀ {x u : V}, x ∈ R → u ∈ N → x ∈ H.neighborFinset u ∩ R →
            H.neighborFinset x ⊆ insert u (R \ {x}) := by
          intro x u hxR huN hxu y hy
          have hadj : H.Adj x y := (mem_neighborFinset H x y).mp hy
          by_cases hyR : y ∈ R
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hyR, by simp [hadj.ne.symm]⟩)
          · have hyI : y ∈ insert v₀ N := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
            rcases Finset.mem_insert.mp hyI with rfl | hyN
            · exact absurd hadj (hR_not_v0 x hxR)
            · have hxy := hR_adj_N x hxR y hyN hadj
              have hyu : y = u := by
                by_contra hne; exact Finset.disjoint_left.mp (hext_disj hyN huN hne) hxy hxu
              simp [hyu]
        have hr1s : H.neighborFinset r₁ ⊆ {u₁, r₂, r₃, r₄, p₁, p₂} := fun y hy => by
          have := hsub_of hr1R hu1N hr1m hy
          rw [hR_eq] at this; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl h2
            · simp
            · simp
            · simp
            · simp
            · simp
        have hr2s : H.neighborFinset r₂ ⊆ {u₂, r₁, r₃, r₄, p₁, p₂} := fun y hy => by
          have := hsub_of hr2R hu2N hr2m hy
          rw [hR_eq] at this; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · exact absurd rfl h2
            · simp
            · simp
            · simp
            · simp
        have hr3s : H.neighborFinset r₃ ⊆ {u₃, r₁, r₂, r₄, p₁, p₂} := fun y hy => by
          have := hsub_of hr3R hu3N hr3m hy
          rw [hR_eq] at this; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact absurd rfl h2
            · simp
            · simp
            · simp
        have hr4s : H.neighborFinset r₄ ⊆ {u₄, r₁, r₂, r₃, p₁, p₂} := fun y hy => by
          have := hsub_of hr4R hu4N hr4m hy
          rw [hR_eq] at this; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact absurd rfl h2
            · simp
            · simp
        have hp1s : H.neighborFinset p₁ ⊆ {u₅, r₁, r₂, r₃, r₄, p₂} := fun y hy => by
          have := hsub_of hp1R hu5N hp1m hy
          rw [hR_eq] at this; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · simp
            · exact absurd rfl h2
            · simp
        have hp2s : H.neighborFinset p₂ ⊆ {u₅, r₁, r₂, r₃, r₄, p₁} := fun y hy => by
          have := hsub_of hp2R hu5N hp2m hy
          rw [hR_eq] at this; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · simp
            · simp
            · exact absurd rfl h2
        exact hc8 (has_c8_card12_m2s1 H hHdeg hc4 hnd12
          ((mem_neighborFinset H v₀ u₁).mp hu1N) ((mem_neighborFinset H v₀ u₂).mp hu2N)
          ((mem_neighborFinset H v₀ u₃).mp hu3N) ((mem_neighborFinset H v₀ u₄).mp hu4N)
          h12_adj h34_adj hu1r1 hu2r2 hu3r3 hu4r4 hr1s hr2s hr3s hr4s hp1s hp2s)
      · -- Subcase (m = 1, s = 2): M = {u₁, u₂}, S = {u₃, u₄}, R = {r₁, r₂, p₁, p₂, q₁, q₂, w}!
        obtain ⟨u₁, hu1M⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
        obtain ⟨u₂, hu2M, hu12_ne, h12_adj⟩ := hM_mate u₁ hu1M
        have hM_eq : M = {u₁, u₂} := by
          have hsub : {u₁, u₂} ⊆ M := fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hu12_ne, hM2])).symm
        obtain ⟨u₃, u₄, hu34_ne, hS_eq⟩ := Finset.card_eq_two.mp hS2
        have hu3S : u₃ ∈ S := by rw [hS_eq]; simp
        have hu4S : u₄ ∈ S := by rw [hS_eq]; simp
        have hN_eq : N = {u₁, u₂, u₃, u₄} := by
          rw [← hMS_union, hM_eq, hS_eq]; ext x; simp; tauto
        have hu1N : u₁ ∈ N := (Finset.mem_filter.mp hu1M).1
        have hu2N : u₂ ∈ N := (Finset.mem_filter.mp hu2M).1
        have hu3N : u₃ ∈ N := (Finset.mem_filter.mp hu3S).1
        have hu4N : u₄ ∈ N := (Finset.mem_filter.mp hu4S).1
        have hu3_notM : u₃ ∉ M := fun h => Finset.disjoint_left.mp hMS_disj h hu3S
        have hu4_notM : u₄ ∉ M := fun h => Finset.disjoint_left.mp hMS_disj h hu4S
        have hu3_ne1 : u₃ ≠ u₁ := fun h => hu3_notM (h ▸ hu1M)
        have hu3_ne2 : u₃ ≠ u₂ := fun h => hu3_notM (h ▸ hu2M)
        have hu4_ne1 : u₄ ≠ u₁ := fun h => hu4_notM (h ▸ hu1M)
        have hu4_ne2 : u₄ ≠ u₂ := fun h => hu4_notM (h ▸ hu2M)
        obtain ⟨r₁, hr1R, hr1_eq, hu1r1⟩ := hext_M u₁ hu1M
        obtain ⟨r₂, hr2R, hr2_eq, hu2r2⟩ := hext_M u₂ hu2M
        obtain ⟨p₁, p₂, hp12_ne, hp1R, hp2R, hp_eq, hu3p1, hu3p2⟩ := hext_S u₃ hu3S
        obtain ⟨q₁, q₂, hq12_ne, hq1R, hq2R, hq_eq, hu4q1, hu4q2⟩ := hext_S u₄ hu4S
        have hr1m : r₁ ∈ H.neighborFinset u₁ ∩ R := by rw [hr1_eq]; simp
        have hr2m : r₂ ∈ H.neighborFinset u₂ ∩ R := by rw [hr2_eq]; simp
        have hp1m : p₁ ∈ H.neighborFinset u₃ ∩ R := by rw [hp_eq]; simp
        have hp2m : p₂ ∈ H.neighborFinset u₃ ∩ R := by rw [hp_eq]; simp
        have hq1m : q₁ ∈ H.neighborFinset u₄ ∩ R := by rw [hq_eq]; simp
        have hq2m : q₂ ∈ H.neighborFinset u₄ ∩ R := by rw [hq_eq]; simp
        have hnd6 : ([r₁, r₂, p₁, p₂, q₁, q₂] : List V).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨hdisj_ext_ne hu1N hu2N hu12_ne hr1m hr2m, hdisj_ext_ne hu1N hu3N hu3_ne1.symm hr1m hp1m,
              hdisj_ext_ne hu1N hu3N hu3_ne1.symm hr1m hp2m, hdisj_ext_ne hu1N hu4N hu4_ne1.symm hr1m hq1m,
              hdisj_ext_ne hu1N hu4N hu4_ne1.symm hr1m hq2m⟩,
            ⟨hdisj_ext_ne hu2N hu3N hu3_ne2.symm hr2m hp1m, hdisj_ext_ne hu2N hu3N hu3_ne2.symm hr2m hp2m,
              hdisj_ext_ne hu2N hu4N hu4_ne2.symm hr2m hq1m, hdisj_ext_ne hu2N hu4N hu4_ne2.symm hr2m hq2m⟩,
            ⟨hp12_ne, hdisj_ext_ne hu3N hu4N hu34_ne hp1m hq1m, hdisj_ext_ne hu3N hu4N hu34_ne hp1m hq2m⟩,
            ⟨hdisj_ext_ne hu3N hu4N hu34_ne hp2m hq1m, hdisj_ext_ne hu3N hu4N hu34_ne hp2m hq2m⟩,
            hq12_ne⟩
        have hRrem1 : (R \ {r₁, r₂, p₁, p₂, q₁, q₂}).card = 1 := by
          have hsub : {r₁, r₂, p₁, p₂, q₁, q₂} ⊆ R := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          have hc6 : ({r₁, r₂, p₁, p₂, q₁, q₂} : Finset V).card = 6 := by
            have hEq : ({r₁, r₂, p₁, p₂, q₁, q₂} : Finset V) = ([r₁, r₂, p₁, p₂, q₁, q₂] : List V).toFinset := by ext x; simp
            rw [hEq, List.toFinset_card_of_nodup hnd6]; rfl
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc6, hR_card]; omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hRrem1
        have hws : w ∈ R \ {r₁, r₂, p₁, p₂, q₁, q₂} := by rw [hw_eq]; simp
        have hwR : w ∈ R := (Finset.mem_sdiff.mp hws).1
        have hwnot6 : w ∉ ({r₁, r₂, p₁, p₂, q₁, q₂} : Finset V) := (Finset.mem_sdiff.mp hws).2
        have hR_eq : R = {r₁, r₂, p₁, p₂, q₁, q₂, w} := by
          ext x; constructor
          · intro hx
            by_cases h6 : x ∈ ({r₁, r₂, p₁, p₂, q₁, q₂} : Finset V)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h6 ⊢; rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
            · have : x ∈ R \ {r₁, r₂, p₁, p₂, q₁, q₂} := Finset.mem_sdiff.mpr ⟨hx, h6⟩
              rw [hw_eq] at this; simp [Finset.mem_singleton.mp this]
          · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have hnd12 : ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, p₁, p₂, q₁, q₂, w] : List V).Nodup := by
          have hL_univ : ([v₀, u₁, u₂, u₃, u₄, r₁, r₂, p₁, p₂, q₁, q₂, w] : List V).toFinset = Finset.univ := by
            ext x; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
            by_cases hxR : x ∈ R
            · rw [hR_eq] at hxR; simp only [Finset.mem_insert, Finset.mem_singleton] at hxR
              rcases hxR with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
            · have hxI : x ∈ insert v₀ N := by by_contra h; exact hxR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩)
              rw [hN_eq] at hxI; simp only [Finset.mem_insert, Finset.mem_singleton] at hxI
              rcases hxI with rfl | rfl | rfl | rfl | rfl <;> simp
          exact nodup_of_toFinset_eq_univ h12 hL_univ
        have hsub_of : ∀ {x u : V}, x ∈ R → u ∈ N → x ∈ H.neighborFinset u ∩ R →
            H.neighborFinset x ⊆ insert u (R \ {x}) := by
          intro x u hxR huN hxu y hy
          have hadj : H.Adj x y := (mem_neighborFinset H x y).mp hy
          by_cases hyR : y ∈ R
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hyR, by simp [hadj.ne.symm]⟩)
          · have hyI : y ∈ insert v₀ N := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
            rcases Finset.mem_insert.mp hyI with rfl | hyN
            · exact absurd hadj (hR_not_v0 x hxR)
            · have hxy := hR_adj_N x hxR y hyN hadj
              have hyu : y = u := by
                by_contra hne; exact Finset.disjoint_left.mp (hext_disj hyN huN hne) hxy hxu
              simp [hyu]
        have hw_sub : H.neighborFinset w ⊆ {r₁, r₂, p₁, p₂, q₁, q₂} := fun y hy => by
          have hadj : H.Adj w y := (mem_neighborFinset H w y).mp hy
          by_cases hyR : y ∈ R
          · rw [hR_eq] at hyR; simp only [Finset.mem_insert, Finset.mem_singleton] at hyR ⊢
            rcases hyR with rfl | rfl | rfl | rfl | rfl | rfl | h
            · simp
            · simp
            · simp
            · simp
            · simp
            · simp
            · rw [h] at hadj; exact absurd hadj (H.loopless.irrefl _)
          · have hyI : y ∈ insert v₀ N := by by_contra h; exact hyR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩)
            rw [hN_eq] at hyI; simp only [Finset.mem_insert, Finset.mem_singleton] at hyI
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot6
            rcases hyI with h | h | h | h | h
            · rw [h] at hadj; exact absurd hadj (hR_not_v0 w hwR)
            · rw [h] at hadj; have hm := hR_adj_N w hwR u₁ hu1N hadj; rw [hr1_eq] at hm; exact absurd (Finset.mem_singleton.mp hm) hwnot6.1
            · rw [h] at hadj; have hm := hR_adj_N w hwR u₂ hu2N hadj; rw [hr2_eq] at hm; exact absurd (Finset.mem_singleton.mp hm) hwnot6.2.1
            · rw [h] at hadj; have hm := hR_adj_N w hwR u₃ hu3N hadj; rw [hp_eq] at hm; simp at hm
              rcases hm with h' | h' <;> [exact absurd h' hwnot6.2.2.1; exact absurd h' hwnot6.2.2.2.1]
            · rw [h] at hadj; have hm := hR_adj_N w hwR u₄ hu4N hadj; rw [hq_eq] at hm; simp at hm
              rcases hm with h' | h' <;> [exact absurd h' hwnot6.2.2.2.2.1; exact absurd h' hwnot6.2.2.2.2.2]
        have hr1s : H.neighborFinset r₁ ⊆ {u₁, r₂, p₁, p₂, q₁, q₂, w} := fun y hy => by
          have := hsub_of hr1R hu1N hr1m hy; rw [hR_eq] at this
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl h2
            · simp
            · simp
            · simp
            · simp
            · simp
            · simp
        have hr2s : H.neighborFinset r₂ ⊆ {u₂, r₁, p₁, p₂, q₁, q₂, w} := fun y hy => by
          have := hsub_of hr2R hu2N hr2m hy; rw [hR_eq] at this
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · exact absurd rfl h2
            · simp
            · simp
            · simp
            · simp
            · simp
        have hp1s : H.neighborFinset p₁ ⊆ {u₃, r₁, r₂, p₂, q₁, q₂, w} := fun y hy => by
          have := hsub_of hp1R hu3N hp1m hy; rw [hR_eq] at this
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact absurd rfl h2
            · simp
            · simp
            · simp
            · simp
        have hp2s : H.neighborFinset p₂ ⊆ {u₃, r₁, r₂, p₁, q₁, q₂, w} := fun y hy => by
          have := hsub_of hp2R hu3N hp2m hy; rw [hR_eq] at this
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact absurd rfl h2
            · simp
            · simp
            · simp
        have hq1s : H.neighborFinset q₁ ⊆ {u₄, r₁, r₂, p₁, p₂, q₂, w} := fun y hy => by
          have := hsub_of hq1R hu4N hq1m hy; rw [hR_eq] at this
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · simp
            · exact absurd rfl h2
            · simp
            · simp
        have hq2s : H.neighborFinset q₂ ⊆ {u₄, r₁, r₂, p₁, p₂, q₁, w} := fun y hy => by
          have := hsub_of hq2R hu4N hq2m hy; rw [hR_eq] at this
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at this ⊢
          rcases this with h | ⟨h1, h2⟩
          · exact Or.inl h
          · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · simp
            · simp
            · exact absurd rfl h2
            · simp
        exact hc8 (has_c8_card12_m1s2 H hHdeg hc4 hnd12
          ((mem_neighborFinset H v₀ u₁).mp hu1N) ((mem_neighborFinset H v₀ u₂).mp hu2N)
          ((mem_neighborFinset H v₀ u₃).mp hu3N) ((mem_neighborFinset H v₀ u₄).mp hu4N)
          h12_adj hu1r1 hu2r2 hu3p1 hu3p2 hu4q1 hu4q2 hr1s hr2s hp1s hp2s hq1s hq2s hw_sub)
    · -- Branch 1: H is 3-regular (cubic)!
      push Not at hex4
      have hreg : ∀ v : V, H.degree v = 3 := fun v => by have := hHdeg v; have := hex4 v; omega
      by_cases htri : ∃ x y z : V, H.Adj x y ∧ H.Adj y z ∧ H.Adj z x
      · -- Subbranch 1B: H has a degree-3 triangle T = {x, y, z}! Contract T to 10-vertex cubic K = H / T!
        rcases htri with ⟨x, y, z, hxy, hyz, hzx⟩
        let K := contractTriangle H x y z
        have hK10 : Fintype.card (ContractTriV x y z) = 10 := by
          have h := card_contractTriV hxy.ne hyz.ne hzx.ne.symm; omega
        have hKreg : ∀ v : ContractTriV x y z, K.degree v = 3 := by
          intro v; cases v with
          | none =>
            exact contractTriangle_degree_none H hc4 hxy hyz hzx (hreg x) (hreg y) (hreg z)
          | some w =>
            rw [contractTriangle_degree_some H hc4 hxy hyz hzx w, hreg w.1]
        have hno_c4_off : ∀ a b c d : ContractTriV x y z,
            K.Adj a b → K.Adj b c → K.Adj c d → K.Adj d a →
            a ≠ c → b ≠ d → a ≠ none → b ≠ none → c ≠ none → d ≠ none → False := by
          intro a b c d hab hbc hcd hda hac hbd har hbr hcr hdr
          obtain ⟨p, hp, hlen, hno_none⟩ := exists_c4_avoiding hab hbc hcd hda hac hbd har hbr hcr hdr
          have hc4H : HasCycleOfLength H 4 := hlen ▸ hasCycleOfLength_of_contractTriangle_avoiding_none hp hno_none
          exact hc4 hc4H
        have hno_367 : ∀ p : K.Walk none none, p.IsCycle → p.length ≠ 3 ∧ p.length ≠ 6 ∧ p.length ≠ 7 := by
          intro p hp
          have h2 := contractTriangle_no_pred_pow2_through_none H hHno hxy hyz hzx (hreg x) (hreg y) (hreg z) hp 2 (by decide)
          have h3 := contractTriangle_no_pred_pow2_through_none H hHno hxy hyz hzx (hreg x) (hreg y) (hreg z) hp 3 (by decide)
          exact ⟨h2.1, h3.2, h3.1⟩
        exact no_contracted_cubic_card10 K none hK10 hKreg hno_c4_off hno_367
      · -- Subbranch 1A: H is cubic and triangle-free (girth ≥ 5)!
        push Not at htri
        have htri' : ∀ a b c : V, H.Adj a b → H.Adj b c → ¬ H.Adj a c := fun a b c hab hbc hac =>
          htri a b c hab hbc hac.symm
        exact hc8 (has_c8_cubic_triFree_card12 H h12 hreg htri' hc4)

end CardTwelve

end Erdos64
