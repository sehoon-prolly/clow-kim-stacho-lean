module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

namespace InducedDegeneracy

universe u

/-- Every nonempty subset of `s` has a vertex with at most `k` neighbors in that subset. -/
@[expose] public def DegenerateOn {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (s : Finset V) : Prop :=
  ∀ t ⊆ s, t.Nonempty → ∃ v ∈ t, (t.filter (G.Adj v)).card ≤ k

/-- Maximum order of a d-degenerate induced subgraph of G.
The empty set is eligible, and no vertex set has more than Fintype.card V elements. -/
@[expose] public noncomputable def alpha {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => ∃ s : Finset V, DegenerateOn G d s ∧ s.card = m)
    (Fintype.card V)

/-- Theorem 1 of Clow, Kim and Stacho (2026). The two inequalities encode
the maximum in the paper, with the positive denominator cleared and the
complementary term moved to the left. The two parts can be empty. -/
public theorem clow_kim_stacho {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d k : ℕ} (hdk : d < k)
    (hg : DegenerateOn G k Finset.univ) :
    (d + 1) * Fintype.card V ≤ (k + d + 1) * alpha G d ∧
    Fintype.card V ≤ alpha G d + alpha G (k - d - 1) ∧
    ∃ x y : Finset V, Disjoint x y ∧ x ∪ y = Finset.univ ∧
      DegenerateOn G d x ∧ DegenerateOn G (k - d - 1) y := by
  sorry

end InducedDegeneracy
