import IsingInAField.CutCardinality
import Mathlib.Data.Int.Basic

namespace IsingInAField

abbrev LatticeVertex := ℤ × ℤ

def left (v : LatticeVertex) : LatticeVertex := (v.1 - 1, v.2)
def down (v : LatticeVertex) : LatticeVertex := (v.1, v.2 - 1)
def rightEdge (v : LatticeVertex) : LatticeVertex × LatticeVertex := (v, (v.1 + 1, v.2))
def upEdge (v : LatticeVertex) : LatticeVertex × LatticeVertex := (v, (v.1, v.2 + 1))

/-- Finite square-lattice bonds incident to the finite vertex set. -/
def squareEdges (A : Finset LatticeVertex) : Finset (LatticeVertex × LatticeVertex) :=
  (A ∪ A.image left).image rightEdge ∪ (A ∪ A.image down).image upEdge

theorem squareEdges_outgoing_right (A : Finset LatticeVertex) {v : LatticeVertex}
    (hv : v ∈ A) : rightEdge v ∈ squareEdges A := by
  simp only [squareEdges, Finset.mem_union, Finset.mem_image]
  exact Or.inl ⟨v, Or.inl hv, rfl⟩

theorem squareEdges_incoming_left (A : Finset LatticeVertex) {v : LatticeVertex}
    (hv : v ∈ A) : rightEdge (left v) ∈ squareEdges A := by
  simp only [squareEdges, Finset.mem_union, Finset.mem_image]
  exact Or.inl ⟨left v, Or.inr ⟨v, hv, rfl⟩, rfl⟩

theorem squareEdges_outgoing_up (A : Finset LatticeVertex) {v : LatticeVertex}
    (hv : v ∈ A) : upEdge v ∈ squareEdges A := by
  simp only [squareEdges, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨v, Or.inl hv, rfl⟩

theorem squareEdges_incoming_down (A : Finset LatticeVertex) {v : LatticeVertex}
    (hv : v ∈ A) : upEdge (down v) ∈ squareEdges A := by
  simp only [squareEdges, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨down v, Or.inr ⟨v, hv, rfl⟩, rfl⟩


private theorem squareEdges_filter_source (A : Finset LatticeVertex)
    {v : LatticeVertex} (hv : v ∈ A) :
    (squareEdges A).filter (fun e => e.1 = v) = {rightEdge v, upEdge v} := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨he, hfst⟩ := Finset.mem_filter.mp he
    simp only [squareEdges, Finset.mem_union, Finset.mem_image] at he
    rcases he with ⟨u, _, hu⟩ | ⟨u, _, hu⟩
    · have huv : u = v := (congrArg Prod.fst hu).trans hfst
      simp [← hu, huv]
    · have huv : u = v := (congrArg Prod.fst hu).trans hfst
      simp [← hu, huv]
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he
    · rw [he]
      exact Finset.mem_filter.mpr ⟨squareEdges_outgoing_right A hv, rfl⟩
    · rw [he]
      exact Finset.mem_filter.mpr ⟨squareEdges_outgoing_up A hv, rfl⟩

private theorem squareEdges_filter_target (A : Finset LatticeVertex)
    {v : LatticeVertex} (hv : v ∈ A) :
    (squareEdges A).filter (fun e => e.2 = v) = {rightEdge (left v), upEdge (down v)} := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨he, hsnd⟩ := Finset.mem_filter.mp he
    simp only [squareEdges, Finset.mem_union, Finset.mem_image] at he
    rcases he with ⟨u, _, hu⟩ | ⟨u, _, hu⟩
    · have htarget : (rightEdge u).2 = v := (congrArg Prod.snd hu).trans hsnd
      have h1 : u.1 + 1 = v.1 := congrArg Prod.fst htarget
      have h2 : (rightEdge u).2.2 = v.2 := congrArg Prod.snd htarget
      have huv : u = left v := Prod.ext (by change u.1 = v.1 - 1; omega) h2
      simp [← hu, huv]
    · have htarget : (upEdge u).2 = v := (congrArg Prod.snd hu).trans hsnd
      have h1 : (upEdge u).2.1 = v.1 := congrArg Prod.fst htarget
      have h2 : u.2 + 1 = v.2 := congrArg Prod.snd htarget
      have huv : u = down v := Prod.ext h1 (by change u.2 = v.2 - 1; omega)
      simp [← hu, huv]
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he
    · rw [he]
      exact Finset.mem_filter.mpr
        ⟨squareEdges_incoming_left A hv, Prod.ext (by simp [rightEdge, left]) rfl⟩
    · rw [he]
      exact Finset.mem_filter.mpr
        ⟨squareEdges_incoming_down A hv, Prod.ext rfl (by simp [upEdge, down])⟩

/-- A vertex in the region has four incident bonds when the exterior bonds
are retained. -/
theorem squareEdges_vertexDegree (A : Finset LatticeVertex) {v : LatticeVertex}
    (hv : v ∈ A) : vertexDegree (squareEdges A) v = 4 := by
  have hOut : rightEdge v ≠ upEdge v := by
    intro h
    have h1 : v.1 + 1 = v.1 := congrArg (fun e => e.2.1) h
    omega
  have hIn : rightEdge (left v) ≠ upEdge (down v) := by
    intro h
    have h1 : v.1 - 1 = v.1 := congrArg (fun e => e.1.1) h
    omega
  simp [vertexDegree, squareEdges_filter_source A hv, squareEdges_filter_target A hv, hOut, hIn]

/-- Equality of the two monomial edge weights in the activity expansion for
a finite square-lattice region with its exterior bonds. -/
theorem squareEdges_pow_cut_eq {R : Type*} [Monoid R]
    (A S : Finset LatticeVertex) (hS : S ⊆ A) (q : R) :
    q ^ (cutEdges (squareEdges A) S).card =
      (q ^ 2) ^ (2 * S.card - (internalEdges (squareEdges A) S).card) :=
  pow_cut_eq_pow_sq (squareEdges A) S q (fun _ hv => squareEdges_vertexDegree A (hS hv))

end IsingInAField
