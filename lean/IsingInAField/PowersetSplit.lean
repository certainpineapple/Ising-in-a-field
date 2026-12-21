import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

open scoped BigOperators

namespace IsingInAField

variable {V R : Type*} [DecidableEq V] [AddCommMonoid R]

/-- Split subsets of insertion by whether they contain the new vertex. -/
theorem sum_powerset_insert (u : V) (U : Finset V) (hu : u ∉ U)
    (f : Finset V → R) :
    (∑ S ∈ (insert u U).powerset, f S) =
      (∑ S ∈ U.powerset, f S) + ∑ S ∈ U.powerset, f (insert u S) := by
  have hinj : ∀ A ∈ U.powerset, ∀ B ∈ U.powerset,
      insert u A = insert u B → A = B := by
    intro A hA B hB h
    have huA : u ∉ A := fun hv => hu ((Finset.mem_powerset.mp hA) hv)
    have huB : u ∉ B := fun hv => hu ((Finset.mem_powerset.mp hB) hv)
    have hErase := congrArg (fun T : Finset V => T.erase u) h
    simpa only [Finset.erase_insert huA, Finset.erase_insert huB] using hErase
  have hdis : Disjoint U.powerset (U.powerset.image (insert u)) := by
    apply Finset.disjoint_left.mpr
    intro S hS himg
    rcases Finset.mem_image.mp himg with ⟨T, _, rfl⟩
    exact hu ((Finset.mem_powerset.mp hS) (Finset.mem_insert_self u T))
  rw [Finset.powerset_insert, Finset.sum_union hdis, Finset.sum_image hinj]

end IsingInAField
