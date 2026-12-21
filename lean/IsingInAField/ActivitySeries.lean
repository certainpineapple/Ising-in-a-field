import IsingInAField.MultivariateActivity
import IsingInAField.IndexedPinning
import IsingInAField.PowerSeriesRestriction

/-! The finite activity polynomial viewed as a formal series, with the same
configuration sum and the same operation of pinning exterior vertices. -/

open scoped BigOperators

namespace IsingInAField

variable {E V R T : Type*} [DecidableEq V] [CommSemiring R] [CommSemiring T]

/-- A coefficient homomorphism can be applied to each activity before summing. -/
theorem map_indexedActivityPartition (φ : R →+* T)
    (edges : Finset E) (source target : E → V) (q : E → R)
    (U : Finset V) (x : V → R) :
    φ (indexedActivityPartition edges source target q U x) =
      indexedActivityPartition edges source target (φ ∘ q) U (φ ∘ x) := by
  simp [indexedActivityPartition, indexedBoundaryWeight, Function.comp_apply]

theorem indexedActivityPartition_zero_activities
    (edges : Finset E) (source target : E → V) (q : E → R) (U : Finset V) :
    indexedActivityPartition edges source target q U (fun _ => 0) = 1 := by
  classical
  unfold indexedActivityPartition
  rw [Finset.sum_eq_single ∅]
  · simp [indexedBoundaryWeight, indexedCutEdges]
  · intro S _ hS
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    rw [Finset.prod_eq_zero hv rfl, mul_zero]
  · simp

/-- Embed the exact finite activity polynomial in the ring of formal series. -/
noncomputable def indexedActivitySeries (edges : Finset E) (source target : E → V)
    (q : E → R) (U : Finset V) : MvPowerSeries V R :=
  (multivariateActivityPolynomial edges source target q U : MvPowerSeries V R)

theorem indexedActivitySeries_eq_partition (edges : Finset E) (source target : E → V)
    (q : E → R) (U : Finset V) :
    indexedActivitySeries edges source target q U =
      indexedActivityPartition edges source target (fun e => MvPowerSeries.C V R (q e))
        U MvPowerSeries.X := by
  unfold indexedActivitySeries multivariateActivityPolynomial
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_indexedActivityPartition]
  simp only [Function.comp_def, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_C, MvPolynomial.coe_X]

@[simp] theorem constantCoeff_indexedActivitySeries (edges : Finset E) (source target : E → V)
    (q : E → R) (U : Finset V) :
    MvPowerSeries.constantCoeff V R (indexedActivitySeries edges source target q U) = 1 := by
  rw [indexedActivitySeries_eq_partition, map_indexedActivityPartition]
  simp only [Function.comp_def, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X]
  exact indexedActivityPartition_zero_activities edges source target q U

theorem restrictSeries_indexedActivitySeries (edges : Finset E) (source target : E → V)
    (q : E → R) (U W : Finset V) (hWU : W ⊆ U) :
    restrictSeries W (indexedActivitySeries edges source target q U) =
      indexedActivitySeries edges source target q W := by
  simp only [indexedActivitySeries_eq_partition, map_indexedActivityPartition,
    Function.comp_def, restrictSeries_C, restrictSeries_X]
  exact indexedActivityPartition_pin_outside edges source target
    (fun e => MvPowerSeries.C V R (q e)) U W hWU MvPowerSeries.X

end IsingInAField
