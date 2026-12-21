import IsingInAField.CriticalGaussianConjugation
import IsingInAField.CriticalMajoranaPositiveExp
import IsingInAField.CriticalMajoranaScalar
import IsingInAField.CriticalPhysicalMajoranaTransfer

open Matrix
open scoped BigOperators ComplexOrder

namespace IsingInAField
namespace CornerActualScan

private theorem critical_real_smul_hermitian {ι : Type*} (t : ℝ) (C : Matrix ι ι ℂ)
    (hC : C.IsHermitian) : ((t : ℂ) • C).IsHermitian := by
  change ((t : ℂ) • C).conjTranspose = _
  rw [Matrix.conjTranspose_smul,hC,Complex.star_def,Complex.conj_ofReal]

private theorem criticalFieldGenerator_hermitian (n : ℕ) : (criticalFieldGenerator n).IsHermitian := by
  unfold criticalFieldGenerator
  apply critical_real_smul_hermitian
  have he : (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ).map Complex.ofRealHom = 1 :=
    map_one Complex.ofRealHom.mapMatrix
  rw [← he]
  exact criticalMajoranaHamiltonian_isHermitian (n+1) _

private theorem criticalCouplingGenerator_hermitian (n : ℕ) (anti : Bool) :
    (criticalCouplingGenerator n anti).IsHermitian := by
  unfold criticalCouplingGenerator
  apply critical_real_smul_hermitian
  let S := -criticalMajoranaShift n (criticalMomentumParity anti)
  have he : (S.map Complex.re).map Complex.ofRealHom = S := by
    ext i j
    simp only [S,criticalMajoranaShift,Matrix.map_apply,Matrix.neg_apply,Matrix.of_apply]
    split_ifs <;> cases anti <;> norm_num [criticalMomentumParity]
  change (criticalMajoranaHamiltonian S).IsHermitian
  rw [← he]
  exact criticalMajoranaHamiltonian_isHermitian (n+1) _

private theorem criticalDispersionGenerator_hermitian (n : ℕ) (anti : Bool) :
    (criticalDispersionGenerator n anti).IsHermitian := by
  unfold criticalDispersionGenerator
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num]
  exact critical_real_smul_hermitian _ _ (criticalMajoranaHamiltonian_isHermitian (n+1) _)

private theorem critical_exp_mul_exp_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    NormedSpace.exp ℂ A * NormedSpace.exp ℂ (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute ℂ A (-A) (Commute.refl A).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]

private theorem critical_three_exp_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    (NormedSpace.exp ℂ A * NormedSpace.exp ℂ B * NormedSpace.exp ℂ A)⁻¹ =
      NormedSpace.exp ℂ (-A) * NormedSpace.exp ℂ (-B) * NormedSpace.exp ℂ (-A) := by
  apply Matrix.inv_eq_right_inv
  let V := NormedSpace.exp ℂ A
  let Y := NormedSpace.exp ℂ B
  let W := NormedSpace.exp ℂ (-A)
  let Z := NormedSpace.exp ℂ (-B)
  change (V*Y*V)*(W*Z*W) = 1
  have hA : V*W = 1 := critical_exp_mul_exp_neg A
  have hB : Y*Z = 1 := critical_exp_mul_exp_neg B
  calc
    _ = V * (Y * ((V*W) * (Z*W))) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hA,one_mul,← Matrix.mul_assoc Y Z W,hB,one_mul,hA]

/-- The full-space three-factor transfer equals the single quadratic
exponential with dispersion and phase from the exact finite grid. -/
theorem criticalMajoranaTransfer_eq_gaussian (n : ℕ) (anti : Bool) :
    let A := criticalFieldGenerator n
    let B := criticalCouplingGenerator n anti
    let C := criticalDispersionGenerator n anti
    NormedSpace.exp ℂ A * NormedSpace.exp ℂ B * NormedSpace.exp ℂ A = NormedSpace.exp ℂ C := by
  dsimp only
  let A := criticalFieldGenerator n
  let B := criticalCouplingGenerator n anti
  let C := criticalDispersionGenerator n anti
  have hAt : trace A = 0 := by unfold A criticalFieldGenerator; simp [Matrix.trace_smul,criticalMajoranaHamiltonian_trace]
  have hBt : trace B = 0 := by unfold B criticalCouplingGenerator; simp [Matrix.trace_smul,criticalMajoranaHamiltonian_trace]
  have hCt : trace C = 0 := by unfold C criticalDispersionGenerator; simp [Matrix.trace_smul,criticalMajoranaHamiltonian_trace]
  obtain ⟨hL,hLd⟩ := criticalHermitian_three_exp_posDef_det A B
    (criticalFieldGenerator_hermitian n) (criticalCouplingGenerator_hermitian n anti) hAt hBt
  have hCH : C.IsHermitian := criticalDispersionGenerator_hermitian n anti
  have hR := criticalHermitian_exp_posDef C hCH
  have hRd : (NormedSpace.exp ℂ C).det = 1 := by
    rw [criticalHermitian_exp_det C hCH,hCt,Complex.exp_zero]
  apply criticalMajorana_same_conjugation_eq (n+1) _ _ hL hR hLd hRd
  intro p
  change _ * criticalMajorana p *
      (NormedSpace.exp ℂ A * NormedSpace.exp ℂ B * NormedSpace.exp ℂ A)⁻¹ =
      NormedSpace.exp ℂ C * criticalMajorana p * (NormedSpace.exp ℂ C)⁻¹
  rw [critical_three_exp_inverse,← Matrix.exp_neg]
  exact criticalMajoranaTransfer_same_conjugation n anti p

/-- The actual physical zero-field periodic transfer on the chosen parity
sector is the critical Gaussian operator times the physical scalar. -/
theorem criticalPeriodicRotatedTransfer_eq_gaussian_on_sector (n : ℕ) (anti : Bool)
    (E : Matrix (Bits (n+2)) (Bits (n+2)) ℂ)
    (hE : E * criticalSpinParity (n+2) = criticalMomentumParity anti • E) :
    let K := criticalSquareCoupling
    E * Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2)) =
      (((Real.exp (-K) / Real.cosh K)^(n+2) : ℝ) : ℂ) •
        (E * NormedSpace.exp ℂ (criticalDispersionGenerator n anti)) := by
  have h := criticalPeriodicRotatedTransfer_eq_Majorana_on_sector n (criticalMomentumParity anti) E hE
  dsimp only at h
  change _ = _ • (E * (NormedSpace.exp ℂ (criticalFieldGenerator n) *
    NormedSpace.exp ℂ (criticalCouplingGenerator n anti) *
    NormedSpace.exp ℂ (criticalFieldGenerator n))) at h
  rw [criticalMajoranaTransfer_eq_gaussian] at h
  exact h

end CornerActualScan
end IsingInAField
