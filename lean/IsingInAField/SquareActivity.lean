import IsingInAField.SquareLattice

/-! The two activity sums in equation `eq:poly` of `paper/activity.tex`. -/

namespace IsingInAField

variable {R : Type*} [CommSemiring R]

/-- The activity sum on a square-lattice region, with edges to the fixed plus
spins outside the region included in the cut weight. -/
def squareActivityPartition (region : Finset LatticeVertex) (q : R)
    (x : LatticeVertex → R) : R :=
  ∑ minus ∈ region.powerset,
    boundaryWeight (squareEdges region) (fun _ => q) minus * ∏ v ∈ minus, x v

/-- The cut-cardinality form of the activity sum. -/
theorem squareActivityPartition_eq_cut_sum (region : Finset LatticeVertex) (q : R)
    (x : LatticeVertex → R) :
    squareActivityPartition region q x =
      ∑ minus ∈ region.powerset,
        q ^ (cutEdges (squareEdges region) minus).card * ∏ v ∈ minus, x v := by
  simp only [squareActivityPartition, boundaryWeight, Finset.prod_const]

/-- The same sum written using the internal edge count and the weight (q^2). -/
theorem squareActivityPartition_eq_internal_sum (region : Finset LatticeVertex)
    (q : R) (x : LatticeVertex → R) :
    squareActivityPartition region q x =
      ∑ minus ∈ region.powerset,
        (q ^ 2) ^ (2 * minus.card - (internalEdges (squareEdges region) minus).card) *
          ∏ v ∈ minus, x v := by
  rw [squareActivityPartition_eq_cut_sum]
  apply Finset.sum_congr rfl
  intro minus hminus
  rw [squareEdges_pow_cut_eq region minus (Finset.mem_powerset.mp hminus)]

end IsingInAField
