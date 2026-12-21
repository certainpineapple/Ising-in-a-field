import IsingInAField.PowersetSplit

open scoped BigOperators

namespace IsingInAField

variable {V R : Type*} [DecidableEq V] [AddCommMonoid R]

/-- A subset of a disjoint union is uniquely determined by its two restrictions. -/
theorem sum_powerset_union_disjoint (U W : Finset V) (hdis : Disjoint U W)
    (f : Finset V → R) :
    (∑ S ∈ (U ∪ W).powerset, f S) =
      ∑ A ∈ U.powerset, ∑ B ∈ W.powerset, f (A ∪ B) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a U ha ih =>
    have haw : a ∉ W := fun h =>
      (Finset.disjoint_left.mp hdis) (Finset.mem_insert_self a U) h
    have hnot : a ∉ U ∪ W := by simp [ha, haw]
    have hdis' : Disjoint U W := Finset.disjoint_left.mpr fun _ hx hw =>
      (Finset.disjoint_left.mp hdis) (Finset.mem_insert_of_mem hx) hw
    rw [Finset.insert_union, sum_powerset_insert a (U ∪ W) hnot f,
      sum_powerset_insert a U ha (fun A => ∑ B ∈ W.powerset, f (A ∪ B)),
      ih hdis' f, ih hdis' (fun S => f (insert a S))]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.insert_union]

end IsingInAField
