import IsingInAField.CriticalMajoranaHermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

open Matrix
open scoped BigOperators ComplexOrder

namespace IsingInAField
namespace CornerActualScan

private theorem criticalHermitian_exp_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
    NormedSpace.exp ℂ H =
      U * diagonal (fun i => (Real.exp (hH.eigenvalues i) : ℂ)) * U.conjTranspose := by
  dsimp only
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU : U.conjTranspose * U = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hu : U * U.conjTranspose = 1 := Matrix.mul_eq_one_comm.mp hU
  let V : (Matrix ι ι ℂ)ˣ := ⟨U,U.conjTranspose,hu,hU⟩
  have hS : H = U * diagonal (fun j => (hH.eigenvalues j : ℂ)) * U.conjTranspose := by
    simpa only [U,Matrix.star_eq_conjTranspose,Function.comp_apply]
      using hH.spectral_theorem
  nth_rw 1 [hS]
  change NormedSpace.exp ℂ ((V : Matrix ι ι ℂ) * diagonal (fun j => (hH.eigenvalues j : ℂ)) *
    ((V⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)) = _
  rw [Matrix.exp_units_conj ℂ V, Matrix.exp_diagonal,Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]
  rfl

theorem criticalHermitian_exp_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    (NormedSpace.exp ℂ H).PosDef := by
  rw [criticalHermitian_exp_split H hH]
  have hD : (diagonal (fun j => (Real.exp (hH.eigenvalues j) : ℂ))).PosDef := by
    apply Matrix.PosDef.diagonal
    intro j
    exact_mod_cast Real.exp_pos (hH.eigenvalues j)
  apply hD.mul_mul_conjTranspose_same
  apply Matrix.vecMul_injective_iff_isUnit.mpr
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU : U.conjTranspose * U = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self hH.eigenvectorUnitary
  exact ⟨⟨U,U.conjTranspose,Matrix.mul_eq_one_comm.mp hU,hU⟩,rfl⟩

theorem criticalHermitian_exp_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    (NormedSpace.exp ℂ H).det = Complex.exp (trace H) := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU : U.conjTranspose * U = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hu : U * U.conjTranspose = 1 := Matrix.mul_eq_one_comm.mp hU
  have htr : trace H = ∑ j, (hH.eigenvalues j : ℂ) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Matrix.star_eq_conjTranspose,Matrix.trace_mul_cycle,hU,one_mul,Matrix.trace_diagonal]
    rfl
  rw [criticalHermitian_exp_split H hH]
  change (U * diagonal (fun j => (Real.exp (hH.eigenvalues j) : ℂ)) * U.conjTranspose).det = _
  rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hu,
    Matrix.det_one,one_mul,Matrix.det_diagonal,htr]
  simp only [Complex.ofReal_exp,Complex.exp_sum]

/-- The three-factor quadratic transfer is positive definite with
determinant one when both Hermitian generators have trace zero. -/
theorem criticalHermitian_three_exp_posDef_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAt : trace A = 0) (hBt : trace B = 0) :
    let X := NormedSpace.exp ℂ A
    let Y := NormedSpace.exp ℂ B
    (X*Y*X).PosDef ∧ (X*Y*X).det = 1 := by
  let X := NormedSpace.exp ℂ A
  let Y := NormedSpace.exp ℂ B
  have hx : X.PosDef := criticalHermitian_exp_posDef A hA
  have hy : Y.PosDef := criticalHermitian_exp_posDef B hB
  have hxd : X.det = 1 := by
    dsimp only [X]
    rw [criticalHermitian_exp_det A hA,hAt,Complex.exp_zero]
  have hyd : Y.det = 1 := by
    dsimp only [Y]
    rw [criticalHermitian_exp_det B hB,hBt,Complex.exp_zero]
  change (X*Y*X).PosDef ∧ (X*Y*X).det = 1
  constructor
  · nth_rw 2 [← hx.isHermitian]
    exact hy.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det X).mpr (by rw [hxd]; exact isUnit_one)))
  · rw [Matrix.det_mul,Matrix.det_mul,hxd,hyd,one_mul,one_mul]

end CornerActualScan
end IsingInAField
