import IsingInAField.CriticalPhaseInternalSVD

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Orthogonal coordinates for an actual internal phase block in which
the squared internal and cross singular values are complementary. -/
theorem criticalPhaseInternal_cross_svd {L : ℕ} (hL : 0 < L) (I : Fin L → Prop)
    [DecidablePred I] :
    ∃ (U V : Matrix {j // I j} {j // I j} ℝ) (v : {j // I j} → ℝ),
      U*U.transpose = 1 ∧ V*V.transpose = 1 ∧ (∀ j, 0 < v j ∧ v j ≤ 1) ∧
      U * criticalPhaseInternal I * V.transpose = diagonal v ∧
      U * (criticalPhaseCross I * (criticalPhaseCross I).transpose) * U.transpose =
        diagonal (fun j => 1-v j^2) := by
  classical
  let A := criticalPhaseInternal I
  let C := criticalPhaseCross I
  obtain ⟨U,V,v,hU,hV,hv,hA⟩ := critical_square_svd_of_isUnit A (criticalPhaseInternal_isUnit hL I)
  have hV' := Matrix.mul_eq_one_comm.mp hV
  have hAt := congrArg Matrix.transpose hA
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.diagonal_transpose] at hAt
  have hLeft : U*(A*A.transpose)*U.transpose = diagonal (fun j => v j^2) := by
    calc
      _ = (U*A*V.transpose)*(V*(A.transpose*U.transpose)) := by
        simp only [Matrix.mul_assoc,← Matrix.mul_assoc V.transpose V,hV',one_mul]
      _ = _ := by
        rw [hA,hAt,Matrix.diagonal_mul_diagonal]
        simp [pow_two]
  have h := congrArg (fun M : Matrix {j // I j} {j // I j} ℝ => U*M*U.transpose)
    (criticalPhaseInternal_add_cross hL I)
  change U*(A*A.transpose+C*C.transpose)*U.transpose = U*1*U.transpose at h
  rw [Matrix.mul_add,Matrix.add_mul,mul_one,hU,hLeft] at h
  have hCross : U*(C*C.transpose)*U.transpose = diagonal (fun j => 1-v j^2) := by
    have he := eq_sub_of_add_eq' h
    rw [he,← Matrix.diagonal_one,← Matrix.diagonal_sub]
  have hd : (diagonal (fun j => 1-v j^2)).PosSemidef := by
    rw [← hCross]
    have hp := Matrix.posSemidef_self_mul_conjTranspose (U*C)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,
      Matrix.mul_assoc] using hp
  have hbound (j : {j // I j}) : v j ≤ 1 := by
    have hj := Matrix.posSemidef_diagonal_iff.mp hd j
    nlinarith [hv j]
  exact ⟨U,V,v,hU,hV,(fun j => ⟨hv j,hbound j⟩),hA,hCross⟩

end CornerActualScan
end IsingInAField
