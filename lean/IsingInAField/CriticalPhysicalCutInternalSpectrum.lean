import IsingInAField.CriticalPhysicalCutSpectrum

open Matrix Filter
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The same mode weights in the physical finite spectrum are singular
values of the reordered internal covariance block. -/
theorem criticalPeriodicCut_internal_and_cross_spectrum :
    ∃ L₀ : ℕ, ∀ (m n : ℕ), L₀ ≤ (m+1)+n →
      ∀ (σ : Equiv.Perm (Fin ((m+1)+n))) (w : Bits ((m+1)+n) → ℂ),
        (∑ j, star (w j)*w j = 1) →
        (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer ((m+1)+n))).mulVec w =
          (criticalPhysicalGridValue ((m+1)+n) true : ℂ) • w →
        let A := criticalPrefixCovariance
          (criticalReorderedPhase σ (criticalPhaseMatrix ((m+1)+n) true))
        let C := criticalReorderedPhaseCross σ
        ∃ (U V : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (v : Fin (m+1) → ℝ)
          (hU : U*U.transpose = 1) (hV : V*V.transpose = 1),
          (∀ j, 0 < v j ∧ v j ≤ 1) ∧ A = U.transpose*diagonal v*V ∧
          criticalReducedDensity σ w =
            ∑ s : Bits (m+1), (criticalBinaryOccupationWeight v s : ℂ) •
              criticalJointProjector U V hU hV s ∧
          U * (C*C.transpose) * U.transpose = diagonal (fun j => 1-v j^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp criticalPeriodic_topVector_outer
  refine ⟨N+2,?_⟩
  intro m n hN' σ w hw hv
  let L := (m+1)+n
  have hL₂ : 2 ≤ L := by omega
  have hL : 0 < L := by omega
  have hEq : (L-2)+2 = L := Nat.sub_add_cancel hL₂
  have hTop := hN (L-2) (by omega)
  let IsTopProjector (q : ℕ) : Prop := ∀ hq : 0 < q,
    ∀ z : Bits q → ℂ, (∑ j, star (z j)*z j = 1) →
      (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer q)).mulVec z =
        (criticalPhysicalGridValue q true : ℂ) • z →
      criticalJointProjector 1 (criticalPhaseMatrix q true) (by simp)
        (Matrix.mul_eq_one_comm.mp (criticalPhaseMatrix_orthogonal q hq true))
        (fun _ => false) = vecMulVec z (fun j => star (z j))
  have hq : IsTopProjector ((L-2)+2) := fun _ => hTop
  have hp := (Eq.mp (congrArg IsTopProjector hEq) hq) hL w hw hv
  obtain ⟨U,V,v,hU,hV,hv',hA,hC⟩ := criticalReorderedPhase_prefix_svd hL σ
  refine ⟨U,V,v,hU,hV,hv',hA,?_,hC⟩
  let O := criticalPhaseMatrix L true
  have hO : O*O.transpose = 1 :=
    Matrix.mul_eq_one_comm.mp (criticalPhaseMatrix_orthogonal L hL true)
  rw [criticalReducedDensity_eq_partialTrace,← hp]
  change criticalPrefixPartialTraceLinear (m+1) n
    (criticalFermionicConj σ (criticalJointProjector 1 O (by simp) hO (fun _ => false))) = _
  rw [criticalFermionicConj_phaseProjector,criticalPrefixPhase_eq_minorDensity,hA,
    criticalMinorDensity_eq_mixed U V hU hV,criticalGaussianMixed_spectral_resolution]

end CornerActualScan
end IsingInAField
