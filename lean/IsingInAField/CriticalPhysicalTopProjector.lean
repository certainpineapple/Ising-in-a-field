import IsingInAField.CriticalPhysicalTopLevels

open Matrix Filter
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_rankOne_projector_of_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.IsHermitian) (hP₂ : P*P = P) (htr : trace P = 1)
    (v : ι → ℂ) (hv : ∑ j, star (v j)*v j = 1) (hPv : P.mulVec v = v) :
    P = vecMulVec v (fun j => star (v j)) := by
  let Q := vecMulVec v (fun j => star (v j))
  have hQ : Q.IsHermitian := by
    change Q.conjTranspose = Q
    ext a b
    simp [Q,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,StarMul.star_mul,star_star,mul_comm]
  have hQ₂ : Q*Q = Q := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Q,Matrix.vecMulVec_apply]
    calc
      _ = ∑ j, v a * (star (v j)*v j) * star (v b) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum,hv,mul_one]
  have hPQ : P*Q = Q := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Q,Matrix.vecMulVec_apply]
    simp_rw [← mul_assoc,← Finset.sum_mul]
    have h := congrFun hPv a
    change (∑ j, P a j * v j) = v a at h
    rw [h]
  have hQP : Q*P = Q := by
    have h := congrArg Matrix.conjTranspose hPQ
    rw [Matrix.conjTranspose_mul,hQ.eq,hP.eq] at h
    exact h
  have htQ : trace Q = 1 := by
    simp only [Q,Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply]
    simpa only [mul_comm] using hv
  have hdiff : (P-Q).IsHermitian := by
    change (P-Q).conjTranspose = P-Q
    rw [Matrix.conjTranspose_sub,hP.eq,hQ.eq]
  have hdiff₂ : (P-Q)*(P-Q) = P-Q := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,hP₂,hQ₂,hPQ,hQP,sub_self,sub_zero]
  have hdiffTr : trace (P-Q) = 0 := by rw [Matrix.trace_sub,htr,htQ,sub_self]
  exact sub_eq_zero.mp (critical_hermitian_idempotent_eq_zero_of_trace _ hdiff hdiff₂ hdiffTr)

/-- The explicit Majorana product is the rank-one orthogonal projector
of any unit leading vector in the local orthonormal basis of the paper. -/
theorem criticalPeriodic_topVector_outer :
    ∀ᶠ n : ℕ in atTop,
      let L := n+2
      let largest := criticalPhysicalGridValue L true
      ∀ v : Bits L → ℂ,
        (∑ j, star (v j)*v j = 1) →
        (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer L)).mulVec v = (largest : ℂ) • v →
        criticalJointProjector 1 (criticalPhaseMatrix L true) (by simp)
          (Matrix.mul_eq_one_comm.mp (criticalPhaseMatrix_orthogonal L (by omega) true))
          (fun _ => false) = vecMulVec v (fun j => star (v j)) := by
  filter_upwards [criticalPeriodic_top_two_and_projector] with n h
  dsimp only at h ⊢
  intro v hv hTv
  have hp := (h.2.2.2.2 v).mp hTv
  rw [← criticalGaussian_allPlus_eq_phaseProjector] at hp ⊢
  exact critical_rankOne_projector_of_unit _
    (criticalGaussianJointProjector_isHermitian n true _)
    (criticalGaussianJointProjector_idempotent n true _)
    (criticalGaussianJointProjector_trace n true _) v hv hp

end CornerActualScan
end IsingInAField
