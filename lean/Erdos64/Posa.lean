import Erdos64.Defs
import Erdos64.SmallN
import Erdos64.Lemmas

/-!
# Erdős Problem #64 — Longest-Path & Pósa Rotation-Extension Engine (`Posa.lean`)

Zero-`sorry` Lean 4 formalization of list-based simple paths, Pósa rotations,
longest-path endpoint confinement, and `C_4` / `C_8` chord-spacing obstructions:

1. **`IsSimplePath G p`**: `p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj`
2. **`posa_rotation`**: Given a simple path `p = (u :: p₁) ++ (v :: p₂)` with chord
   `G.Adj u v`, the rotated list `p' = (u :: p₁).reverse ++ (v :: p₂)` is a simple
   path of the **exact same length** on the **exact same vertex set** (`p'.Perm p`).
3. **`longest_simplePath_neighbors_on_path`**: Every neighbor of the start vertex
   of a maximum-length simple path lies in the path.
4. **`c4_free_path_no_index_three`** & **`c4_free_path_no_gap_two`**:
   In a `C_4`-free graph, the start vertex `v₀` of any simple path cannot be
   adjacent to `p[3]`, nor to both `p[i]` and `p[i+2]`.
5. **`c8_free_path_no_index_seven`** & **`c8_free_path_no_gap_six`**:
   In a `C_8`-free graph, the start vertex `v₀` of any simple path cannot be
   adjacent to `p[7]`, nor to both `p[i]` and `p[i+6]`.
-/

namespace Erdos64

open SimpleGraph

variable {V : Type*}

/-- A list-based simple path in `G`: nonempty, pairwise distinct vertices,
with consecutive vertices adjacent in `G`. -/
def IsSimplePath (G : SimpleGraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj

/-- Reversing a chain in an undirected (symmetric) graph preserves `List.IsChain G.Adj`. -/
theorem isChain_reverse_of_symm (G : SimpleGraph V) {l : List V} (h : l.IsChain G.Adj) :
    l.reverse.IsChain G.Adj := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons] at h
      have hrev : (b :: t').reverse.IsChain G.Adj := ih h.2
      rw [List.reverse_cons]
      have hlast : (b :: t').reverse.getLast (by simp) = b := by simp
      rw [List.isChain_append]
      refine ⟨hrev, by simp, ?_⟩
      intro x hx y hy
      simp only [List.getLast?_eq_some_getLast (by simp : (b :: t').reverse ≠ []),
        Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      rw [hlast]
      exact h.1.symm

/-- **Pósa Rotation Theorem (Zero `sorry`s):**
If `p = (u :: p₁) ++ (v :: p₂)` is a simple path in `G` and `G.Adj u v` is a chord,
then `p' = (u :: p₁).reverse ++ (v :: p₂)` is also a simple path in `G`, with
`p'.length = p.length` and `p'.Perm p` (exact same vertex set!). -/
theorem posa_rotation (G : SimpleGraph V) {u v : V} {p₁ p₂ : List V}
    (hp : IsSimplePath G ((u :: p₁) ++ (v :: p₂))) (huv : G.Adj u v) :
    let p' := (u :: p₁).reverse ++ (v :: p₂)
    IsSimplePath G p' ∧ p'.length = ((u :: p₁) ++ (v :: p₂)).length ∧
    p'.Perm ((u :: p₁) ++ (v :: p₂)) := by
  intro p'
  rcases hp with ⟨_, hnodup, hchain⟩
  have hperm : p'.Perm ((u :: p₁) ++ (v :: p₂)) :=
    List.Perm.append_right (v :: p₂) (List.reverse_perm (u :: p₁))
  have hlen : p'.length = ((u :: p₁) ++ (v :: p₂)).length := hperm.length_eq
  have hnodup' : p'.Nodup := hperm.nodup_iff.mpr hnodup
  have hne' : p' ≠ [] := by simp [p']
  have hchain_split := List.isChain_append.mp hchain
  have hchain_rev : (u :: p₁).reverse.IsChain G.Adj := isChain_reverse_of_symm G hchain_split.1
  have hchain' : p'.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hchain_rev, hchain_split.2.1, ?_⟩
    intro x hx y hy
    have hne_rev : (u :: p₁).reverse ≠ [] := by simp
    simp only [List.getLast?_eq_some_getLast hne_rev, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    have hlast : (u :: p₁).reverse.getLast hne_rev = u := by simp
    rw [hlast]
    exact huv
  exact ⟨⟨hne', hnodup', hchain'⟩, hlen, hperm⟩

/-- **Longest Simple-Path Endpoint Confinement:**
If `u :: t` is a simple path of maximum length in `G`, then every neighbor `w` of `u`
must already belong to `u :: t`. -/
theorem longest_simplePath_neighbors_on_path (G : SimpleGraph V)
    {u : V} {t : List V} (hp : IsSimplePath G (u :: t))
    (hmax : ∀ q : List V, IsSimplePath G q → q.length ≤ (u :: t).length)
    {w : V} (hwu : G.Adj w u) :
    w ∈ u :: t := by
  by_contra hnot
  have hq : IsSimplePath G (w :: u :: t) := by
    refine ⟨by simp, List.nodup_cons.mpr ⟨hnot, hp.2.1⟩, ?_⟩
    exact List.isChain_cons_cons.mpr ⟨hwu, hp.2.2⟩
  have hle := hmax (w :: u :: t) hq
  simp only [List.length_cons] at hle
  omega

/-- **Pósa Rotation Preserves Maximality:**
Any Pósa rotation of a maximum-length simple path is again a maximum-length simple path
(so its new endpoint also has all its neighbors on the path!). -/
theorem posa_rotation_max_neighbors_on_path (G : SimpleGraph V)
    {u v : V} {p₁ p₂ : List V}
    (hp : IsSimplePath G ((u :: p₁) ++ (v :: p₂)))
    (hmax : ∀ q : List V, IsSimplePath G q → q.length ≤ ((u :: p₁) ++ (v :: p₂)).length)
    (huv : G.Adj u v)
    {w_end : V} {rest : List V}
    (hrot_eq : (u :: p₁).reverse ++ (v :: p₂) = w_end :: rest)
    {z : V} (hz : G.Adj z w_end) :
    z ∈ (u :: p₁) ++ (v :: p₂) := by
  obtain ⟨hp', hlen', hperm'⟩ := posa_rotation G hp huv
  rw [hrot_eq] at hp' hlen' hperm'
  have hmax' : ∀ q : List V, IsSimplePath G q → q.length ≤ (w_end :: rest).length := by
    intro q hq; rw [hlen']; exact hmax q hq
  have hmem := longest_simplePath_neighbors_on_path G hp' hmax' hz
  exact hperm'.subset hmem

/-- **`C_4`-Free Path Chord Obstruction (Index 3):**
In a `C_4`-free graph, the start vertex `v₀` of any simple path `v₀ :: v₁ :: v₂ :: v₃ :: rest`
cannot be adjacent to `v₃`. -/
theorem c4_free_path_no_index_three (G : SimpleGraph V)
    (hc4 : ¬ HasCycleOfLength G 4)
    {v₀ v₁ v₂ v₃ : V} {rest : List V}
    (hp : IsSimplePath G (v₀ :: v₁ :: v₂ :: v₃ :: rest)) :
    ¬ G.Adj v₀ v₃ := by
  intro h03
  rcases hp with ⟨_, hnodup, hchain⟩
  have h01 : G.Adj v₀ v₁ := (List.isChain_cons_cons.mp hchain).1
  have h12 : G.Adj v₁ v₂ := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
  have h23 : G.Adj v₂ v₃ :=
    (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).2).1
  have h02 : v₀ ≠ v₂ := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    exact hnodup.1.2.1
  have h13 : v₁ ≠ v₃ := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    exact hnodup.2.1.2.1
  exact hc4 (hasCycleOfLength_four_of_vertices h01 h12 h23 h03.symm h02 h13)

/-- **`C_4`-Free Path Chord Obstruction (Gap 2):**
In a `C_4`-free graph, if `v₀` is the start vertex of a simple path containing consecutive
vertices `a, b, c` (with `v₀ ∉ {a, b, c}`), then `v₀` cannot be adjacent to BOTH `a` and `c`. -/
theorem c4_free_path_no_gap_two (G : SimpleGraph V)
    (hc4 : ¬ HasCycleOfLength G 4)
    {v₀ a b c : V} {p₁ p₂ : List V}
    (hp : IsSimplePath G (v₀ :: p₁ ++ a :: b :: c :: p₂))
    (ha : G.Adj v₀ a) (hc : G.Adj v₀ c) : False := by
  rcases hp with ⟨_, hnodup, hchain⟩
  have hsub : ([v₀, a, b, c] : List V).Sublist (v₀ :: p₁ ++ a :: b :: c :: p₂) := by
    apply List.Sublist.cons_cons
    have h1 : ([a, b, c] : List V).Sublist (a :: b :: c :: p₂) :=
      .cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))
    exact h1.trans (List.sublist_append_right p₁ (a :: b :: c :: p₂))
  have hnd4 : ([v₀, a, b, c] : List V).Nodup := hnodup.sublist hsub
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd4
  have htail : (a :: b :: c :: p₂).IsChain G.Adj := by
    have h1 : (p₁ ++ a :: b :: c :: p₂).IsChain G.Adj := List.IsChain.tail hchain
    exact (List.isChain_append.mp h1).2.1
  have hab : G.Adj a b := (List.isChain_cons_cons.mp htail).1
  have hbc : G.Adj b c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp htail).2).1
  exact hc4 (hasCycleOfLength_four_of_two_common_neighbors hnd4.2.1.2 hnd4.1.2.1 ha.symm hc.symm hab hbc.symm)

/-- **`C_8`-Free Path Chord Obstruction (Index 7):**
In a `C_8`-free graph, the start vertex `v₀` of any simple path of length ≥ 7
cannot be adjacent to `v₇`. -/
theorem c8_free_path_no_index_seven (G : SimpleGraph V)
    (hc8 : ¬ HasCycleOfLength G 8)
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V} {rest : List V}
    (hp : IsSimplePath G (v₀ :: v₁ :: v₂ :: v₃ :: v₄ :: v₅ :: v₆ :: v₇ :: rest)) :
    ¬ G.Adj v₀ v₇ := by
  intro h07
  rcases hp with ⟨_, hnodup, hchain⟩
  have h01 := (List.isChain_cons_cons.mp hchain).1
  have hc1 := (List.isChain_cons_cons.mp hchain).2
  have h12 := (List.isChain_cons_cons.mp hc1).1
  have hc2 := (List.isChain_cons_cons.mp hc1).2
  have h23 := (List.isChain_cons_cons.mp hc2).1
  have hc3 := (List.isChain_cons_cons.mp hc2).2
  have h34 := (List.isChain_cons_cons.mp hc3).1
  have hc4 := (List.isChain_cons_cons.mp hc3).2
  have h45 := (List.isChain_cons_cons.mp hc4).1
  have hc5 := (List.isChain_cons_cons.mp hc4).2
  have h56 := (List.isChain_cons_cons.mp hc5).1
  have hc6 := (List.isChain_cons_cons.mp hc5).2
  have h67 := (List.isChain_cons_cons.mp hc6).1
  have hsub : ([v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] : List V).Sublist
      (v₀ :: v₁ :: v₂ :: v₃ :: v₄ :: v₅ :: v₆ :: v₇ :: rest) :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))))
  exact hc8 (hasCycleOfLength_eight_of_vertices h01 h12 h23 h34 h45 h56 h67 h07.symm
    (hnodup.sublist hsub))

/-- **`C_8`-Free Path Chord Obstruction (Gap 6):**
In a `C_8`-free graph, the start vertex `v₀` of any simple path cannot be adjacent
to both endpoints `a₀` and `a₆` of a 6-edge subpath `a₀ - a₁ - a₂ - a₃ - a₄ - a₅ - a₆`
lying later on the path. -/
theorem c8_free_path_no_gap_six (G : SimpleGraph V)
    (hc8 : ¬ HasCycleOfLength G 8)
    {v₀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ : V} {p₁ p₂ : List V}
    (hp : IsSimplePath G (v₀ :: p₁ ++ a₀ :: a₁ :: a₂ :: a₃ :: a₄ :: a₅ :: a₆ :: p₂))
    (h0 : G.Adj v₀ a₀) (h6 : G.Adj v₀ a₆) : False := by
  rcases hp with ⟨_, hnodup, hchain⟩
  have hsub : ([v₀, a₀, a₁, a₂, a₃, a₄, a₅, a₆] : List V).Sublist
      (v₀ :: p₁ ++ a₀ :: a₁ :: a₂ :: a₃ :: a₄ :: a₅ :: a₆ :: p₂) := by
    apply List.Sublist.cons_cons
    have h1 : ([a₀, a₁, a₂, a₃, a₄, a₅, a₆] : List V).Sublist
        (a₀ :: a₁ :: a₂ :: a₃ :: a₄ :: a₅ :: a₆ :: p₂) :=
      .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
        (.cons_cons _ (List.nil_sublist _)))))))
    exact h1.trans (List.sublist_append_right p₁ _)
  have htail : (a₀ :: a₁ :: a₂ :: a₃ :: a₄ :: a₅ :: a₆ :: p₂).IsChain G.Adj := by
    have h1 : (p₁ ++ a₀ :: a₁ :: a₂ :: a₃ :: a₄ :: a₅ :: a₆ :: p₂).IsChain G.Adj :=
      List.IsChain.tail hchain
    exact (List.isChain_append.mp h1).2.1
  have ha01 := (List.isChain_cons_cons.mp htail).1
  have hc1 := (List.isChain_cons_cons.mp htail).2
  have ha12 := (List.isChain_cons_cons.mp hc1).1
  have hc2 := (List.isChain_cons_cons.mp hc1).2
  have ha23 := (List.isChain_cons_cons.mp hc2).1
  have hc3 := (List.isChain_cons_cons.mp hc2).2
  have ha34 := (List.isChain_cons_cons.mp hc3).1
  have hc4 := (List.isChain_cons_cons.mp hc3).2
  have ha45 := (List.isChain_cons_cons.mp hc4).1
  have hc5 := (List.isChain_cons_cons.mp hc4).2
  have ha56 := (List.isChain_cons_cons.mp hc5).1
  exact hc8 (hasCycleOfLength_eight_of_vertices h0 ha01 ha12 ha23 ha34 ha45 ha56 h6.symm
    (hnodup.sublist hsub))

section ArbitraryLengthCycles

/-- Convert any nonempty `IsChain G.Adj` list `a :: l` into a `G.Walk` from `a` to
`(a :: l).getLast _` with exact support `a :: l` and exact length `l.length`. -/
theorem walk_of_isChain (G : SimpleGraph V) (a : V) (l : List V)
    (hchain : (a :: l).IsChain G.Adj) :
    ∃ (q : G.Walk a ((a :: l).getLast (by simp))),
      q.support = a :: l ∧ q.length = l.length := by
  induction l generalizing a with
  | nil =>
    exact ⟨.nil, rfl, rfl⟩
  | cons b t ih =>
    rw [List.isChain_cons_cons] at hchain
    obtain ⟨q', hsupp', hlen'⟩ := ih b hchain.2
    have hlast : (a :: b :: t).getLast (by simp) = (b :: t).getLast (by simp) := by simp
    refine ⟨hlast ▸ Walk.cons hchain.1 q', ?_, ?_⟩
    · simp [Walk.support_cons, hsupp']
    · simp [hlen']

/-- **General Simple-Path Chord Cycle Theorem (Arbitrary Length `≥ 3`, Zero `sorry`s):**
If `v₀ :: v₁ :: l` is a simple path in `G` with `l ≠ []` (at least 3 vertices) and
its last vertex is adjacent to `v₀`, then `G` contains a `Walk.IsCycle` of length
`(v₀ :: v₁ :: l).length`! -/
theorem hasCycleOfLength_of_simplePath_chord (G : SimpleGraph V)
    {v₀ v₁ : V} {l : List V} (hl : l ≠ [])
    (hp : IsSimplePath G (v₀ :: v₁ :: l))
    (hclose : G.Adj ((v₁ :: l).getLast (by simp)) v₀) :
    HasCycleOfLength G (v₀ :: v₁ :: l).length := by
  rcases hp with ⟨_, hnodup, hchain⟩
  have h01 : G.Adj v₀ v₁ := (List.isChain_cons_cons.mp hchain).1
  have hchain1 : (v₁ :: l).IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
  obtain ⟨q₁, hsupp₁, hlen₁⟩ := walk_of_isChain G v₁ l hchain1
  let q : G.Walk v₁ v₀ := q₁.concat hclose
  have hsupp_q : q.support = (v₁ :: l) ++ [v₀] := by
    rw [Walk.support_concat, hsupp₁]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hsupp_q]
    have hperm : ((v₁ :: l) ++ [v₀]).Perm (v₀ :: v₁ :: l) := List.perm_append_singleton v₀ (v₁ :: l)
    exact hperm.nodup_iff.mpr hnodup
  have hnotmem : s(v₀, v₁) ∉ q.edges := by
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h1 | h2)
    · have hv₀_in : v₀ ∈ q₁.support := Walk.fst_mem_support_of_mem_edges q₁ h1
      rw [hsupp₁] at hv₀_in
      exact (List.nodup_cons.mp hnodup).1 hv₀_in
    · rw [Sym2.eq_iff] at h2
      have hlast_mem : (v₁ :: l).getLast (by simp) ∈ l := by
        have hEq : (v₁ :: l).getLast (by simp) = l.getLast hl := by simp [hl]
        rw [hEq]
        exact List.getLast_mem hl
      have hv₀_not : v₀ ∉ v₁ :: l := (List.nodup_cons.mp hnodup).1
      have hv₁_not : v₁ ∉ l := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
      rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hv₀_not (ha ▸ List.mem_cons_of_mem v₁ hlast_mem)
      · exact hv₁_not (hb ▸ hlast_mem)
  refine ⟨v₀, .cons h01 q, ⟨⟨⟨?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact List.nodup_cons.mpr ⟨hnotmem, hq_path.edges_nodup⟩
  · intro h; cases h
  · exact hq_path.support_nodup
  · simp [q, Walk.length_concat, hlen₁]

/-- **Arbitrary-`2^k` Prefix Chord Obstruction (Zero `sorry`s):**
For ANY `k ≥ 2`, if `G` has no cycle of length `2 ^ k` and `p = v₀ :: rest` is a
simple path with `2 ^ k ≤ p.length`, then `v₀` CANNOT be adjacent to the vertex
at index `2 ^ k - 1` (i.e., `(p.take (2 ^ k)).getLast _`). -/
theorem pow2_free_path_no_prefix_chord (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (hno : ¬ HasCycleOfLength G (2 ^ k))
    {v₀ : V} {rest : List V} (hp : IsSimplePath G (v₀ :: rest))
    (hlen : 2 ^ k ≤ (v₀ :: rest).length) :
    ¬ G.Adj v₀ (((v₀ :: rest).take (2 ^ k)).getLast (by
      simp [List.take_eq_nil_iff])) := by
  intro hadj
  have hge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let pref := (v₀ :: rest).take (2 ^ k)
  have hpref_len : pref.length = 2 ^ k := by
    simp only [pref, List.length_take]
    exact Nat.min_eq_left hlen
  have hpref_sub : pref.Sublist (v₀ :: rest) := List.take_sublist (2 ^ k) (v₀ :: rest)
  have hpref_nodup : pref.Nodup := hp.2.1.sublist hpref_sub
  have hpref_chain : pref.IsChain G.Adj := hp.2.2.take (2 ^ k)
  -- Decompose `pref = v₀ :: v₁ :: l` with `l ≠ []` (since `pref.length = 2 ^ k ≥ 4`)
  cases hrest_take : rest.take (2 ^ k - 1) with
  | nil =>
    have hpref_eq : pref = [v₀] := by
      have h1 : 2 ^ k = (2 ^ k - 1) + 1 := by omega
      simp only [pref]
      rw [h1, List.take_succ_cons, hrest_take]
    rw [hpref_eq] at hpref_len
    simp at hpref_len
    omega
  | cons v₁ l =>
    have hpref_eq : pref = v₀ :: v₁ :: l := by
      have h1 : 2 ^ k = (2 ^ k - 1) + 1 := by omega
      simp only [pref]
      rw [h1, List.take_succ_cons, hrest_take]
    have hl_ne : l ≠ [] := by
      intro hl0
      rw [hpref_eq, hl0] at hpref_len
      simp at hpref_len
      omega
    have hlast_eq : pref.getLast (by rw [hpref_eq]; simp) = (v₁ :: l).getLast (by simp) := by
      simp [hpref_eq]
    have hclose : G.Adj ((v₁ :: l).getLast (by simp)) v₀ := by
      rw [← hlast_eq]
      exact hadj.symm
    have hpref_sp : IsSimplePath G (v₀ :: v₁ :: l) := by
      rw [← hpref_eq]
      exact ⟨by rw [hpref_eq]; simp, hpref_nodup, hpref_chain⟩
    have hcyc := hasCycleOfLength_of_simplePath_chord G hl_ne hpref_sp hclose
    rw [← hpref_eq, hpref_len] at hcyc
    exact hno hcyc

/-- **Arbitrary-`2^k` Gap Chord Obstruction (Zero `sorry`s):**
For ANY `k ≥ 2`, if `G` has no cycle of length `2 ^ k` and `v₀ :: p₁ ++ sub ++ p₂` is
a simple path where `sub = a :: l` has length `2 ^ k - 1` (i.e. `2 ^ k - 2` edges between
`a` and `sub.getLast`), then `v₀` CANNOT be adjacent to BOTH `a` and `sub.getLast`! -/
theorem pow2_free_path_no_gap (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (hno : ¬ HasCycleOfLength G (2 ^ k))
    {v₀ a : V} {p₁ l p₂ : List V}
    (hp : IsSimplePath G (v₀ :: p₁ ++ (a :: l) ++ p₂))
    (hlen : (a :: l).length = 2 ^ k - 1)
    (ha : G.Adj v₀ a) (hb : G.Adj v₀ ((a :: l).getLast (by simp))) : False := by
  have hge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hl_ne : l ≠ [] := by
    intro hl0; rw [hl0] at hlen; simp at hlen; omega
  have hsub : (v₀ :: a :: l).Sublist (v₀ :: p₁ ++ (a :: l) ++ p₂) := by
    rw [List.cons_append, List.cons_append]
    apply List.Sublist.cons_cons
    exact ((List.sublist_append_right p₁ (a :: l)).trans (List.sublist_append_left _ p₂))
  have hnd : (v₀ :: a :: l).Nodup := hp.2.1.sublist hsub
  have htail_chain : (a :: l).IsChain G.Adj := by
    have h1 : (p₁ ++ (a :: l) ++ p₂).IsChain G.Adj := by
      have := List.IsChain.tail hp.2.2
      simpa [List.cons_append] using this
    exact (List.isChain_append.mp (List.isChain_append.mp h1).1).2.1
  have hchain : (v₀ :: a :: l).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨ha, htail_chain⟩
  have hcyc := hasCycleOfLength_of_simplePath_chord G hl_ne ⟨by simp, hnd, hchain⟩ hb.symm
  have hlen_eq : (v₀ :: a :: l).length = 2 ^ k := by simp [hlen]; omega
  rw [hlen_eq] at hcyc
  exact hno hcyc

/-- **Longest-Path Minimum Length Theorem (Zero `sorry`s):**
In any finite graph `G` with `MinDegreeAtLeast G d`, any maximum-length simple path
`p` has at least `d + 1` vertices (i.e. length at least `d`). -/
theorem longest_simplePath_length_ge_minDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hdeg : MinDegreeAtLeast G d)
    {p : List V} (hp : IsSimplePath G p)
    (hmax : ∀ q : List V, IsSimplePath G q → q.length ≤ p.length) :
    d + 1 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hp.1
  | cons u t =>
    have hsub : G.neighborFinset u ⊆ t.toFinset := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [List.mem_toFinset]
      have hmem := longest_simplePath_neighbors_on_path G hp hmax hw.symm
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | ht
      · exact absurd hw (G.loopless.irrefl w)
      · exact ht
    have hle1 : G.degree u ≤ t.toFinset.card := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    have hle2 : t.toFinset.card ≤ t.length := List.toFinset_card_le t
    have hdu : d ≤ G.degree u := hdeg u
    simp only [List.length_cons]
    omega

end ArbitraryLengthCycles

section PosaClosure

/-- Single-step Pósa rotation relation between two lists `p` and `q` in `G`. -/
def PosaStep (G : SimpleGraph V) (p q : List V) : Prop :=
  ∃ (u v : V) (p₁ p₂ : List V),
    p = (u :: p₁) ++ (v :: p₂) ∧ G.Adj u v ∧ q = (u :: p₁).reverse ++ (v :: p₂)

/-- Multi-step Pósa rotation equivalence (reflexive-transitive closure of `PosaStep G`). -/
def PosaEquiv (G : SimpleGraph V) (p q : List V) : Prop :=
  Relation.ReflTransGen (PosaStep G) p q

/-- **Pósa Orbit Invariance Theorem (Zero `sorry`s):**
Any list `q` reachable from a simple path `p` by any finite sequence of Pósa rotations
is still a simple path of the exact same length on the exact same vertex set (`q.Perm p`). -/
theorem posaEquiv_preserves (G : SimpleGraph V) {p q : List V}
    (hp : IsSimplePath G p) (heq : PosaEquiv G p q) :
    IsSimplePath G q ∧ q.length = p.length ∧ q.Perm p := by
  induction heq with
  | refl => exact ⟨hp, rfl, List.Perm.refl p⟩
  | @tail b c _ hstep ih =>
    rcases ih with ⟨hb_sp, hb_len, hb_perm⟩
    rcases hstep with ⟨u, v, p₁, p₂, rfl, huv, rfl⟩
    obtain ⟨hc_sp, hc_len, hc_perm⟩ := posa_rotation G hb_sp huv
    exact ⟨hc_sp, hc_len.trans hb_len, hc_perm.trans hb_perm⟩

/-- The set of all start vertices reachable from a simple path `p` via finite
sequences of Pósa rotations. -/
def PosaReachableEndpoints (G : SimpleGraph V) (p : List V) : Set V :=
  {w : V | ∃ q : List V, PosaEquiv G p q ∧ q.head? = some w}

/-- **Pósa Reachable-Endpoint Closure Theorem (Zero `sorry`s):**
If `p` is a maximum-length simple path in `G`, then for EVERY vertex
`w ∈ PosaReachableEndpoints G p`:
1. `w ∈ p`,
2. Every neighbor `z` of `w` in `G` already belongs to `p`,
3. Any witnessing rotated path `q` starting at `w` is a maximum-length simple path
   (hence inherits all `pow2_free_path_no_prefix_chord` & `pow2_free_path_no_gap`
   obstructions!). -/
theorem posa_endpoint_set_closure (G : SimpleGraph V) {p : List V}
    (hp : IsSimplePath G p)
    (hmax : ∀ r : List V, IsSimplePath G r → r.length ≤ p.length)
    {w : V} (hw : w ∈ PosaReachableEndpoints G p) :
    w ∈ p ∧ (∀ z : V, G.Adj z w → z ∈ p) ∧
    ∃ t : List V, IsSimplePath G (w :: t) ∧ (w :: t).length = p.length ∧ (w :: t).Perm p := by
  rcases hw with ⟨q, heq, hhead⟩
  obtain ⟨hq_sp, hq_len, hq_perm⟩ := posaEquiv_preserves G hp heq
  cases q with
  | nil => simp at hhead
  | cons u t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hmax_q : ∀ r : List V, IsSimplePath G r → r.length ≤ (u :: t).length := by
      intro r hr; rw [hq_len]; exact hmax r hr
    refine ⟨hq_perm.subset (List.mem_cons_self), ?_, t, hq_sp, hq_len, hq_perm⟩
    intro z hz
    exact hq_perm.subset (longest_simplePath_neighbors_on_path G hq_sp hmax_q hz)

/-- Every finite nonempty graph contains a maximum-length list-based simple path `IsSimplePath`. -/
theorem exists_longest_simplePath [Fintype V] (G : SimpleGraph V) (hne : Nonempty V) :
    ∃ p : List V, IsSimplePath G p ∧
      ∀ q : List V, IsSimplePath G q → q.length ≤ p.length := by
  let S : Set ℕ := {k | ∃ q : List V, IsSimplePath G q ∧ q.length = k}
  have hSne : S.Nonempty := by
    obtain ⟨v₀⟩ := hne
    exact ⟨1, [v₀], ⟨by simp, List.nodup_singleton v₀, by simp⟩, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨q, hq, rfl⟩
    exact hq.2.1.length_le_card
  obtain ⟨p, hp, hplen⟩ := Nat.sSup_mem hSne hSbdd
  refine ⟨p, hp, fun q hq => ?_⟩
  rw [hplen]
  exact le_csSup hSbdd ⟨q, hq, rfl⟩

/-- **Pósa Predecessor-Endpoint Lemma (Zero `sorry`s):**
If `p` is a maximum-length simple path in `G`, `w ∈ PosaReachableEndpoints G p`,
and `G.Adj w x`, then there exists a vertex `y ∈ PosaReachableEndpoints G p` such that
`G.Adj y x` AND `y` is the predecessor of `x` on a rotated path starting at `w`! -/
theorem posa_neighbor_yields_adjacent_endpoint (G : SimpleGraph V) {p : List V}
    (hp : IsSimplePath G p)
    (hmax : ∀ r : List V, IsSimplePath G r → r.length ≤ p.length)
    {w x : V} (hw : w ∈ PosaReachableEndpoints G p) (hwx : G.Adj w x) :
    ∃ y : V, y ∈ PosaReachableEndpoints G p ∧ G.Adj y x := by
  rcases hw with ⟨q, heq, hhead⟩
  obtain ⟨hq_sp, hq_len, hq_perm⟩ := posaEquiv_preserves G hp heq
  cases q with
  | nil => simp at hhead
  | cons u t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hmax_q : ∀ r : List V, IsSimplePath G r → r.length ≤ (u :: t).length := by
      intro r hr; rw [hq_len]; exact hmax r hr
    have hx_mem : x ∈ u :: t := longest_simplePath_neighbors_on_path G hq_sp hmax_q hwx.symm
    have hxu : x ≠ u := hwx.ne.symm
    have hx_t : x ∈ t := by
      rw [List.mem_cons] at hx_mem
      exact hx_mem.elim (fun h => absurd h hxu) id
    -- Split `t = p₁ ++ x :: p₂`
    obtain ⟨p₁, p₂, ht_eq⟩ := List.append_of_mem hx_t
    subst ht_eq
    -- Rotate `u :: (p₁ ++ x :: p₂) = (u :: p₁) ++ (x :: p₂)` at `x`!
    have hstep : PosaStep G ((u :: p₁) ++ (x :: p₂)) ((u :: p₁).reverse ++ (x :: p₂)) :=
      ⟨u, x, p₁, p₂, rfl, hwx, rfl⟩
    have heq' : PosaEquiv G p ((u :: p₁).reverse ++ (x :: p₂)) :=
      Relation.ReflTransGen.tail heq (by simpa [List.cons_append] using hstep)
    -- The head of `(u :: p₁).reverse ++ (x :: p₂)` is `y := (u :: p₁).getLast _`!
    let y : V := (u :: p₁).getLast (by simp)
    have hhead' : ((u :: p₁).reverse ++ (x :: p₂)).head? = some y := by
      have hne : (u :: p₁).reverse ≠ [] := by simp
      rw [List.head?_append_of_ne_nil _ hne, List.head?_reverse]
      exact List.getLast?_eq_some_getLast (by simp)
    have hyx : G.Adj y x := by
      have hch : ((u :: p₁) ++ (x :: p₂)).IsChain G.Adj := by
        simpa [List.cons_append] using hq_sp.2.2
      have hch_app := (List.isChain_append.mp hch).2.2
      exact hch_app y (List.getLast?_eq_some_getLast (by simp)) x (by simp)
    exact ⟨y, ⟨(u :: p₁).reverse ++ (x :: p₂), heq', hhead'⟩, hyx⟩

end PosaClosure

end Erdos64
