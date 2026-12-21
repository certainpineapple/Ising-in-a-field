import IsingInAField.CriticalGaussianResolution
import IsingInAField.CriticalBinaryRenyi

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private noncomputable def criticalGaussianWeightFactor {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (v : Fin L → ℝ) (j : Fin L) :
    Matrix (Bits L) (Bits L) ℂ :=
  (2 : ℂ)⁻¹ • (1 + (v j : ℂ) • criticalRotatedSign U V j)

private theorem criticalGaussianWeightFactor_commute {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1)
    (v : Fin L → ℝ) {i j : Fin L} (hij : i ≠ j) :
    Commute (criticalGaussianWeightFactor U V v i) (criticalGaussianWeightFactor U V v j) := by
  unfold criticalGaussianWeightFactor
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.add_left (Commute.one_left _)
  apply Commute.add_right (Commute.one_right _)
  exact ((criticalRotatedSign_pairwise U V hU hV _ _ hij).smul_left _).smul_right _

/-- The mixed Gaussian density in independent diagonal covariance modes. -/
noncomputable def criticalGaussianMixed {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (v : Fin L → ℝ) :
    Matrix (Bits L) (Bits L) ℂ :=
  Finset.univ.noncommProd (criticalGaussianWeightFactor U V v)
    (fun i _ j _ h => criticalGaussianWeightFactor_commute U V hU hV v h)

theorem criticalGaussianMixed_eigenprojector {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (v : Fin L → ℝ) (s : Bits L) :
    criticalGaussianMixed U V hU hV v * criticalJointProjector U V hU hV s =
      (criticalBinaryOccupationWeight v s : ℂ) • criticalJointProjector U V hU hV s := by
  let P := criticalJointProjector U V hU hV s
  let A := criticalGaussianWeightFactor U V v
  have hf (j : Fin L) : A j * P = (criticalModeOccupation (v j) (s j) : ℂ) • P := by
    unfold A criticalGaussianWeightFactor criticalModeOccupation
    rw [Matrix.smul_mul,Matrix.add_mul,one_mul,Matrix.smul_mul,
      criticalJointProjector_sign_action U V hU hV s j,smul_smul]
    have he : P + ((v j : ℂ)*(chainSpin (s j) : ℂ)) • P =
      (1 + (v j : ℂ)*(chainSpin (s j) : ℂ)) • P := by rw [add_smul,one_smul]
    change (2 : ℂ)⁻¹ • (P + ((v j : ℂ)*(chainSpin (s j) : ℂ)) • P) = _
    rw [he,smul_smul]
    push_cast
    congr 1
    ring
  let product (J : Finset (Fin L)) := J.noncommProd A
    (fun i _ j _ h => criticalGaussianWeightFactor_commute U V hU hV v h)
  have h (J : Finset (Fin L)) : product J * P =
      (∏ j ∈ J, (criticalModeOccupation (v j) (s j) : ℂ)) • P := by
    classical
    induction J using Finset.induction_on with
    | empty => simp [product]
    | insert j J hj ih =>
      rw [show product (insert j J) = A j * product J from Finset.noncommProd_insert_of_not_mem _ _ _ _ hj,
        Matrix.mul_assoc,ih,Matrix.mul_smul,hf,smul_smul,Finset.prod_insert hj,mul_comm]
  simpa only [product,A,P,criticalGaussianMixed,criticalBinaryOccupationWeight,Complex.ofReal_prod]
    using h Finset.univ

end CornerActualScan
end IsingInAField
