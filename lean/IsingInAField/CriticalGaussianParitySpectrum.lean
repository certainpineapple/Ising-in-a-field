import IsingInAField.CriticalSignParity
import IsingInAField.CriticalGaussianEigenprojector

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalSpinParity_isHermitian (L : ℕ) :
    (criticalSpinParity L).IsHermitian := by
  ext s t
  change star (∏ i : Fin L, diagonal (fun q => (chainSpin q : ℂ)) (t i) (s i)) =
    ∏ i : Fin L, diagonal (fun q => (chainSpin q : ℂ)) (s i) (t i)
  simp only [Complex.star_def,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : s i = t i
  · simp [h]
  · simp [Matrix.diagonal_apply,h,Ne.symm h]

/-- The spin parity of a full set of Gaussian occupation signs. -/
noncomputable def criticalSignAssignmentParity {L : ℕ} (s : Bits L) : ℝ :=
  ∏ j, chainSpin (s j)

theorem criticalGaussianJointProjector_parity (n : ℕ) (anti : Bool) (s : Bits (n+2)) :
    criticalSpinParity (n+2) * criticalGaussianJointProjector n anti s =
      (criticalSignAssignmentParity s : ℂ) • criticalGaussianJointProjector n anti s := by
  let U := criticalSignedModeBasis (n+2) anti
  let V := criticalSignedModeBasisB (n+2) anti
  let P := criticalGaussianJointProjector n anti s
  have hU : U*U.transpose = 1 := criticalSignedModeBasis_orthogonal _ _
  have hV : V*V.transpose = 1 := criticalSignedModeBasisB_orthogonal _ (by omega) _
  have hd : U.det*V.det = 1 := by
    have hx := congrArg Matrix.det hU
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hx
    have hv : V.det = U.det := by
      unfold V criticalSignedModeBasisB
      rw [Matrix.det_mul,criticalPhaseMatrix_det _ (by omega),mul_one]
    rw [hv,hx]
  have h (w : List (Fin (n+2))) :
      (w.map (criticalRotatedSign U V)).prod * P =
        ((w.map (fun j => (chainSpin (s j) : ℂ))).prod) • P := by
    induction w with
    | nil => simp
    | cons j w ih =>
      simp only [List.map_cons,List.prod_cons]
      rw [Matrix.mul_assoc,ih,Matrix.mul_smul,
        show criticalRotatedSign U V j * P = (chainSpin (s j) : ℂ) • P from
          criticalJointProjector_sign_action U V hU hV s j,
        smul_smul,mul_comm]
  rw [← criticalRotatedSign_product_eq_parity U V hU hV hd,List.ofFn_eq_map]
  change (List.map (criticalRotatedSign U V) (List.finRange (n+2))).prod * P = _
  rw [h,← List.ofFn_eq_map]
  simp only [criticalSignAssignmentParity,Complex.ofReal_prod]
  congr 1
  exact List.prod_ofFn

private theorem criticalDispersionGenerator_isHermitian (n : ℕ) (anti : Bool) :
    (criticalDispersionGenerator n anti).IsHermitian := by
  have h (j : Fin (n+2)) :
      (criticalRotatedSign (criticalSignedModeBasis (n+2) anti)
        (criticalSignedModeBasisB (n+2) anti) j).conjTranspose =
        criticalRotatedSign (criticalSignedModeBasis (n+2) anti) (criticalSignedModeBasisB (n+2) anti) j :=
    criticalRotatedSign_isHermitian (n+1) _ _ (criticalSignedModeBasis_orthogonal _ _)
      (criticalSignedModeBasisB_orthogonal _ (by omega) _) j
  change (criticalDispersionGenerator n anti).conjTranspose = _
  simp only [criticalDispersionGenerator_eq_sign_sum,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum,h,Complex.star_def,Complex.conj_ofReal,map_div₀,map_one,map_ofNat]

/-- A Gaussian occupation projector goes into the true transfer-matrix
spectrum in exactly the physical parity selected by its signs. -/
theorem criticalPeriodicRotatedTransfer_eigenprojector (n : ℕ) (anti : Bool) (s : Bits (n+2))
    (hη : (criticalSignAssignmentParity s : ℂ) = criticalMomentumParity anti) :
    let K := criticalSquareCoupling
    let P := criticalGaussianJointProjector n anti s
    P * Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2)) =
      (((Real.exp (-K) / Real.cosh K)^(n+2) * Real.exp (criticalSignedEnergy (n+2) anti s) : ℝ) : ℂ) • P := by
  dsimp only
  let P := criticalGaussianJointProjector n anti s
  let X := NormedSpace.exp ℂ (criticalDispersionGenerator n anti)
  let τ := (Real.exp (criticalSignedEnergy (n+2) anti s) : ℂ)
  have hP : P.conjTranspose = P := criticalGaussianJointProjector_isHermitian n anti s
  have hS : (criticalSpinParity (n+2)).conjTranspose = criticalSpinParity (n+2) :=
    criticalSpinParity_isHermitian _
  have hX : X.conjTranspose = X := by
    unfold X
    rw [← Matrix.exp_conjTranspose,criticalDispersionGenerator_isHermitian]
  have hPar : P * criticalSpinParity (n+2) = criticalMomentumParity anti • P := by
    have h := congrArg Matrix.conjTranspose (criticalGaussianJointProjector_parity n anti s)
    change (criticalSpinParity (n+2) * P).conjTranspose = _ at h
    rw [Matrix.conjTranspose_mul,hS,hP,Matrix.conjTranspose_smul,hP,Complex.star_def,
      Complex.conj_ofReal,hη] at h
    exact h
  have hE : P*X = τ • P := by
    have h := congrArg Matrix.conjTranspose (criticalGaussianTransfer_eigenprojector n anti s)
    change (X*P).conjTranspose = (τ • P).conjTranspose at h
    rw [Matrix.conjTranspose_mul,hP,hX,Matrix.conjTranspose_smul,hP,
      show star τ = τ from Complex.conj_ofReal _] at h
    exact h
  have h := criticalPeriodicRotatedTransfer_eq_gaussian_on_sector n anti P hPar
  dsimp only at h
  rw [show NormedSpace.exp ℂ (criticalDispersionGenerator n anti) = X from rfl,hE,smul_smul] at h
  simpa only [Complex.ofReal_mul] using h

end CornerActualScan
end IsingInAField
