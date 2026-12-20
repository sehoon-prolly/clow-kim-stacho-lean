module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic

namespace InducedDegeneracy

universe u

/-- Every nonempty subset of `s` has a vertex with at most `k` neighbors in that subset. -/
@[expose] public def DegenerateOn {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (s : Finset V) : Prop :=
  ∀ t ⊆ s, t.Nonempty → ∃ v ∈ t, (t.filter (G.Adj v)).card ≤ k

variable {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Adding a vertex with at most `d` neighbors among the chosen vertices preserves degeneracy. -/
private theorem insert_vertex {b : Finset V} {v : V} {d : ℕ}
    (hb : DegenerateOn G d b) (hv : (b.filter (G.Adj v)).card ≤ d) :
    DegenerateOn G d (insert v b) := by
  intro t ht hn
  by_cases h : v ∈ t
  · refine ⟨v, h, le_trans (Finset.card_le_card ?_) hv⟩
    intro u hu
    obtain ⟨hut, hvu⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp (ht hut)).resolve_left hvu.ne.symm, hvu⟩
  · refine hb t ?_ hn
    intro u hu
    exact (Finset.mem_insert.mp (ht hu)).resolve_left (fun e => h (e ▸ hu))

/-- Number of edges from the selected vertices `b` to the remaining vertices `r`. -/
private def crossing (r b : Finset V) : ℕ :=
  ∑ u ∈ r, (b.filter (G.Adj u)).card

private theorem crossing_insert (r b : Finset V) (v : V) (hvb : v ∉ b) :
    crossing G r (insert v b) = crossing G r b + (r.filter (G.Adj v)).card := by
  have hcount : (r.filter (G.Adj v)).card = ∑ u ∈ r, if G.Adj v u then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  unfold crossing
  rw [hcount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases h : G.Adj u v
  · rw [Finset.filter_insert, ite_eq_left h, ite_eq_left h.symm,
      Finset.card_insert_of_notMem (show v ∉ b.filter (G.Adj u) by simp [hvb])]
  · have h' : ¬ G.Adj v u := fun e => h e.symm
    simp [Finset.filter_insert, h, h']

/-- Process the remaining vertices `r`, starting with the selected vertices `b`.
Each accepted vertex adds at most `k` new crossing edges. Each rejected vertex
removes at least `d + 1` such edges. The inequality accounts for the edges
already available at the start of this step. -/
private theorem greedy (s : Finset V) {d k : ℕ} (hg : DegenerateOn G k s)
    (r b : Finset V) (hr : r ⊆ s) (hb : b ⊆ s) (hd : DegenerateOn G d b)
    (hdis : Disjoint r b) :
    ∃ c ⊆ s, DegenerateOn G d c ∧
      (d + 1) * r.card + (k + d + 1) * b.card ≤ (k + d + 1) * c.card + crossing G r b := by
  induction r using Finset.strongInductionOn generalizing b with
  | _ r ih =>
    rcases r.eq_empty_or_nonempty with rfl | hn
    · exact ⟨b, hb, hd, by simp [crossing]⟩
    obtain ⟨v, hv, hdeg⟩ := hg r hr hn
    let t := r.erase v
    have ht : t ⊆ r := Finset.erase_subset v r
    have hvt : v ∉ t := Finset.notMem_erase _ _
    have hvb : v ∉ b := Finset.disjoint_left.mp hdis hv
    have htb : Disjoint t b := hdis.mono_left ht
    have heq : r = insert v t := (Finset.insert_erase hv).symm
    have hcard : r.card = t.card + 1 := by rw [heq, Finset.card_insert_of_notMem hvt]
    have hcut : crossing G r b = (b.filter (G.Adj v)).card + crossing G t b := by
      unfold crossing
      rw [heq, Finset.sum_insert hvt]
    by_cases h : (b.filter (G.Adj v)).card ≤ d
    · have hb' : insert v b ⊆ s := Finset.insert_subset (hr hv) hb
      have hdis' : Disjoint t (insert v b) := Finset.disjoint_insert_right.mpr ⟨hvt, htb⟩
      obtain ⟨c, hc, hdc, hbound⟩ :=
        ih t (Finset.erase_ssubset hv) (insert v b) (ht.trans hr) hb' (insert_vertex G hd h) hdis'
      refine ⟨c, hc, hdc, ?_⟩
      have hdeg' : (t.filter (G.Adj v)).card ≤ k :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ ht)) hdeg
      rw [crossing_insert G t b v hvb, Finset.card_insert_of_notMem hvb, Nat.mul_succ] at hbound
      rw [hcard, Nat.mul_succ, hcut]
      omega
    · obtain ⟨c, hc, hdc, hbound⟩ :=
        ih t (Finset.erase_ssubset hv) b (ht.trans hr) hb hd htb
      refine ⟨c, hc, hdc, ?_⟩
      rw [hcard, Nat.mul_succ, hcut]
      omega

/-- The size bound for an arbitrary finite set of vertices, including the empty set. -/
public theorem exists_large_induced (s : Finset V) {d k : ℕ}
    (hg : DegenerateOn G k s) :
    ∃ b ⊆ s, DegenerateOn G d b ∧ (d + 1) * s.card ≤ (k + d + 1) * b.card := by
  have hnil : DegenerateOn G d ∅ := by
    intro t ht hn
    obtain ⟨v, hv⟩ := hn
    exact (Finset.notMem_empty v (ht hv)).elim
  simpa [crossing] using greedy G s hg s ∅ (Finset.Subset.refl s) (Finset.empty_subset s)
    hnil (by simp)

/-- Partition a `k`-degenerate graph by placing each removed vertex back into
the first part if it has at most `d` neighbors there, and into the second otherwise. -/
public theorem exists_partition (s : Finset V) {d k : ℕ} (hdk : d < k)
    (hg : DegenerateOn G k s) :
    ∃ x y : Finset V, Disjoint x y ∧ x ∪ y = s ∧
      DegenerateOn G d x ∧ DegenerateOn G (k - d - 1) y := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅, ∅, by simp [DegenerateOn]⟩
    obtain ⟨v, hv, hdeg⟩ := hg s (Finset.Subset.refl s) hn
    have ht : DegenerateOn G k (s.erase v) :=
      fun t h => hg t (h.trans (Finset.erase_subset v s))
    obtain ⟨x, y, hdis, hxy, hx, hy⟩ := ih (s.erase v) (Finset.erase_ssubset hv) ht
    have hvxy : v ∉ x ∪ y := by
      rw [hxy]
      exact Finset.notMem_erase _ _
    by_cases h : (x.filter (G.Adj v)).card ≤ d
    · have hvy : v ∉ y := fun hmem => hvxy (Finset.mem_union_right _ hmem)
      refine ⟨insert v x, y, Finset.disjoint_insert_left.mpr ⟨hvy, hdis⟩, ?_,
        insert_vertex G hx h, hy⟩
      rw [Finset.insert_union, hxy, Finset.insert_erase hv]
    · have hvx : v ∉ x := fun hmem => hvxy (Finset.mem_union_left _ hmem)
      have hsum : (x.filter (G.Adj v)).card + (y.filter (G.Adj v)).card ≤ k := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdis),
          ← Finset.filter_union, hxy]
        exact le_trans
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v s))) hdeg
      have hdy : (y.filter (G.Adj v)).card ≤ k - d - 1 := by omega
      refine ⟨x, insert v y, Finset.disjoint_insert_right.mpr ⟨hvx, hdis⟩, ?_,
        hx, insert_vertex G hy hdy⟩
      rw [Finset.union_insert, hxy, Finset.insert_erase hv]

end InducedDegeneracy
