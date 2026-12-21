import IsingInAField.SquareLattice
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Tactic.Ring

namespace IsingInAField

/-- Manhattan distance on the square lattice. -/
def manhattanDistance (a b : LatticeVertex) : ℕ :=
  Int.natAbs (a.1 - b.1) + Int.natAbs (a.2 - b.2)

theorem manhattanDistance_self (a : LatticeVertex) : manhattanDistance a a = 0 := by
  simp [manhattanDistance]

theorem manhattanDistance_symm (a b : LatticeVertex) :
    manhattanDistance a b = manhattanDistance b a := by
  unfold manhattanDistance
  rw [show a.1 - b.1 = -(b.1 - a.1) by ring,
      show a.2 - b.2 = -(b.2 - a.2) by ring, Int.natAbs_neg, Int.natAbs_neg]

theorem manhattanDistance_triangle (a b c : LatticeVertex) :
    manhattanDistance a c ≤ manhattanDistance a b + manhattanDistance b c := by
  have h₁ : (a.1 - c.1).natAbs ≤ (a.1 - b.1).natAbs + (b.1 - c.1).natAbs := by
    rw [show a.1 - c.1 = (a.1 - b.1) + (b.1 - c.1) by ring]
    exact Int.natAbs_add_le _ _
  have h₂ : (a.2 - c.2).natAbs ≤ (a.2 - b.2).natAbs + (b.2 - c.2).natAbs := by
    rw [show a.2 - c.2 = (a.2 - b.2) + (b.2 - c.2) by ring]
    exact Int.natAbs_add_le _ _
  dsimp [manhattanDistance]
  omega

/-- The induced nearest-neighbor graph on a finite lattice region. -/
def squareRegionGraph (S : Finset LatticeVertex) : SimpleGraph S where
  Adj u v := manhattanDistance u.1 v.1 = 1
  symm := by
    intro u v h
    rw [manhattanDistance_symm]
    exact h
  loopless := by
    intro u h
    have := manhattanDistance_self u.1
    omega


private theorem manhattan_le_walk_length (S : Finset LatticeVertex) {u v : ↥S}
    (p : (squareRegionGraph S).Walk u v) : manhattanDistance u.1 v.1 ≤ p.length := by
  induction p with
  | nil => simp [manhattanDistance_self]
  | @cons a b c hab p ih =>
      have hab' : manhattanDistance a.1 b.1 = 1 := hab
      have ht := manhattanDistance_triangle a.1 b.1 c.1
      rw [hab'] at ht
      simp only [SimpleGraph.Walk.length_cons]
      omega

theorem manhattanDistance_le_card_sub_one_of_reachable (S : Finset LatticeVertex)
    {u v : ↥S} (h : (squareRegionGraph S).Reachable u v) :
    manhattanDistance u.1 v.1 ≤ S.card - 1 := by
  classical
  obtain ⟨p, hp⟩ := h.exists_isPath
  have hlen : p.length < Fintype.card (↥S) := SimpleGraph.Walk.IsPath.length_lt hp
  rw [Fintype.card_coe] at hlen
  exact (manhattan_le_walk_length S p).trans (by omega)

end IsingInAField
