module

public import InducedDegeneracy
public import Mathlib.Data.Fintype.Card

namespace InducedDegeneracy

universe u

/-- Maximum order of a d-degenerate induced subgraph of G.
The empty set is eligible, and no vertex set has more than Fintype.card V elements. -/
@[expose] public noncomputable def alpha {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => ∃ s : Finset V, DegenerateOn G d s ∧ s.card = m)
    (Fintype.card V)

/-- The maximum in the definition of alpha is attained, even for the empty graph. -/
public theorem alpha_attained {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    ∃ s : Finset V, DegenerateOn G d s ∧ s.card = alpha G d := by
  classical
  unfold alpha
  exact Nat.findGreatest_spec
    (P := fun m => ∃ s : Finset V, DegenerateOn G d s ∧ s.card = m)
    (Nat.zero_le (Fintype.card V)) ⟨∅, by simp [DegenerateOn]⟩

/-- Any eligible induced subgraph gives a lower bound on alpha. -/
public theorem card_le_alpha {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {s : Finset V} (hs : DegenerateOn G d s) :
    s.card ≤ alpha G d := by
  classical
  unfold alpha
  exact Nat.le_findGreatest (Finset.card_le_univ s) ⟨s, hs, rfl⟩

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
  obtain ⟨b, _, hb, hsize⟩ := exists_large_induced G Finset.univ (d := d) hg
  obtain ⟨x, y, hdis, hxy, hx, hy⟩ := exists_partition G Finset.univ hdk hg
  refine ⟨?_, ?_, x, y, hdis, hxy, hx, hy⟩
  · rw [Finset.card_univ] at hsize
    exact hsize.trans (Nat.mul_le_mul_left _ (card_le_alpha G hb))
  · calc
      Fintype.card V = (x ∪ y).card := by rw [hxy, Finset.card_univ]
      _ = x.card + y.card := Finset.card_union_of_disjoint hdis
      _ ≤ _ := Nat.add_le_add (card_le_alpha G hx) (card_le_alpha G hy)

end InducedDegeneracy
