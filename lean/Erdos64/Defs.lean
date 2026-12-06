import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Erdős Problem #64 (Erdős–Gyárfás Conjecture, $1,000 Prize)

Exact Mathlib formalization of Erdős Problem #64:

> Does every finite (nonempty) graph with minimum degree at least 3 contain
> a cycle of length $2^k$ for some $k \ge 2$?

This file contains only the core definitions and basic helper lemmas,
with zero `sorry`s.
-/

namespace Erdos64

open SimpleGraph

/-- A simple graph `G` has a cycle of length `len` if there is a closed walk
`p : G.Walk v v` satisfying Mathlib's `Walk.IsCycle` with `p.length = len`. -/
def HasCycleOfLength {V : Type*} (G : SimpleGraph V) (len : ℕ) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = len

/-- `len` is a power of two of exponent at least 2 (i.e., 4, 8, 16, 32, ...). -/
def IsPowerOfTwo (len : ℕ) : Prop :=
  ∃ k : ℕ, len = 2 ^ k ∧ 2 ≤ k

/-- `G` contains a cycle of length $2^k$ for some $k \ge 2$. -/
def HasPowerOfTwoCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ len : ℕ, IsPowerOfTwo len ∧ HasCycleOfLength G len

/-- Every vertex of a finite graph `G` has degree at least `d`. -/
def MinDegreeAtLeast {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ v : V, d ≤ G.degree v

/-- **Erdős Problem #64 (Erdős–Gyárfás Conjecture):**
Every finite nonempty simple graph with minimum degree at least 3 contains
a cycle of length $2^k$ for some $k \ge 2$. -/
def Erdos64Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty V → MinDegreeAtLeast G 3 → HasPowerOfTwoCycle G

/-- `4` is a power of two with exponent `2 ≥ 2`. -/
theorem isPowerOfTwo_four : IsPowerOfTwo 4 :=
  ⟨2, by decide, by decide⟩

/-- `8` is a power of two with exponent `3 ≥ 2`. -/
theorem isPowerOfTwo_eight : IsPowerOfTwo 8 :=
  ⟨3, by decide, by decide⟩

/-- `16` is a power of two with exponent `4 ≥ 2`. -/
theorem isPowerOfTwo_sixteen : IsPowerOfTwo 16 :=
  ⟨4, by decide, by decide⟩

/-- If `G` contains a 4-cycle, then `G` satisfies the conclusion of Erdős #64. -/
theorem hasPowerOfTwoCycle_of_c4 {V : Type*} {G : SimpleGraph V}
    (h : HasCycleOfLength G 4) : HasPowerOfTwoCycle G :=
  ⟨4, isPowerOfTwo_four, h⟩

/-- If `G` contains an 8-cycle, then `G` satisfies the conclusion of Erdős #64. -/
theorem hasPowerOfTwoCycle_of_c8 {V : Type*} {G : SimpleGraph V}
    (h : HasCycleOfLength G 8) : HasPowerOfTwoCycle G :=
  ⟨8, isPowerOfTwo_eight, h⟩

/-- Explicit 4-cycle constructor: four pairwise distinct vertices `a, b, c, d`
forming edges `a ~ b ~ c ~ d ~ a` yield a `Walk.IsCycle` of length 4. -/
theorem hasCycleOfLength_four_of_vertices {V : Type*} {G : SimpleGraph V}
    {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    HasCycleOfLength G 4 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl⟩
  have hab' : a ≠ b := hab.ne
  have hbc' : b ≠ c := hbc.ne
  have hcd' : c ≠ d := hcd.ne
  have hda' : d ≠ a := hda.ne
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · -- IsTrail: edges are pairwise distinct
    simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> tauto
  · -- ne_nil
    intro h
    cases h
  · -- support_nodup (tail of support is [b, c, d, a])
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨hbc', hbd, hab'.symm⟩, ⟨hcd', hac.symm⟩, hda'⟩

/-- Two distinct vertices `u ≠ v` with two distinct common neighbors `w₁ ≠ w₂`
form a 4-cycle in `G`. -/
theorem hasCycleOfLength_four_of_two_common_neighbors {V : Type*} {G : SimpleGraph V}
    {u v w₁ w₂ : V} (huv : u ≠ v) (hw : w₁ ≠ w₂)
    (hu1 : G.Adj u w₁) (hv1 : G.Adj v w₁)
    (hu2 : G.Adj u w₂) (hv2 : G.Adj v w₂) :
    HasCycleOfLength G 4 :=
  hasCycleOfLength_four_of_vertices hu1 hv1.symm hv2 hu2.symm huv hw

/-- Monotonicity of `HasCycleOfLength` under subgraph inclusion `H ≤ G`. -/
theorem hasCycleOfLength_mono {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G)
    {len : ℕ} (h : HasCycleOfLength H len) : HasCycleOfLength G len := by
  rcases h with ⟨v, p, hp_cyc, hp_len⟩
  refine ⟨v, p.mapLe hHG, ?_, by simpa using hp_len⟩
  exact hp_cyc.mapLe hHG

/-- Monotonicity of `HasPowerOfTwoCycle` under subgraph inclusion `H ≤ G`. -/
theorem hasPowerOfTwoCycle_mono {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G)
    (h : HasPowerOfTwoCycle H) : HasPowerOfTwoCycle G := by
  rcases h with ⟨len, hpow, hcyc⟩
  exact ⟨len, hpow, hasCycleOfLength_mono hHG hcyc⟩

end Erdos64
