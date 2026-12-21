import IsingInAField.CriticalSegmentInversionParity

namespace IsingInAField
namespace CornerActualScan

/-- The stable order of the cyclic interval {3,0} at a seam between
sites 3 and 0, followed by its complementary interval {1,2}. -/
private def seamOrder : Equiv.Perm (Fin 4) :=
  (Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (2 : Fin 4) 3)

private def seamArc (i : Fin 4) : Fin 2 :=
  if i=0 ∨ i=3 then 0 else 1

private def seamA (i : Fin 4) : Bool := decide (i=0 ∨ i=1)
private def seamB (i : Fin 4) : Bool := decide (i=3 ∨ i=1)

/-- A wrapping cyclic interval is not a consecutive segment in the
fixed old linear order. Equal cyclic-arc parities alone need not
determine the stable fermionic reordering sign at that seam. -/
theorem criticalCyclicArcParity_seam_counterexample :
    ∃ (σ : Equiv.Perm (Fin 4)) (arc : Fin 4 → Fin 2) (a b : Bits 4),
      (∀ i, (σ i).val < 2 ↔ arc i = 0) ∧
      (∀ i j, i < j → arc i = arc j → σ i < σ j) ∧
      (∀ v, criticalSegmentParity arc a v = criticalSegmentParity arc b v) ∧
      criticalOccupiedInversions σ a = 0 ∧ criticalOccupiedInversions σ b = 1 := by
  refine ⟨seamOrder,seamArc,seamA,seamB,?_,?_,?_,?_,?_⟩ <;> decide

end CornerActualScan
end IsingInAField
