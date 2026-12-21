import IsingInAField.CriticalSpectralMomentBounds
import Mathlib.LinearAlgebra.Matrix.PosDef

open Matrix
open scoped ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- Squared overlap weights in the exact orthonormal diagonalizing basis. -/
noncomputable def criticalHermitianWeights {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : M.IsHermitian) (ψ : B → ℂ) (i : B) : ℝ :=
  Complex.normSq (((hM.eigenvectorUnitary : Matrix B B ℂ)ᴴ).mulVec ψ i)

theorem criticalHermitianWeights_nonneg {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : M.IsHermitian) (ψ : B → ℂ) (i : B) :
    0 ≤ criticalHermitianWeights hM ψ i := Complex.normSq_nonneg _

/-- Finite spectral representation of the actual complex-vector moment. -/
theorem criticalHermitianMoment_eq_spectral {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : M.IsHermitian) (ψ : B → ℂ) (j : ℕ) :
    (∑ i, star (ψ i)*((M^j).mulVec ψ) i) =
      (criticalSpectralMoment hM.eigenvalues (criticalHermitianWeights hM ψ) j : ℂ) := by
  let U : Matrix B B ℂ := hM.eigenvectorUnitary
  let d (i : B) : ℂ := hM.eigenvalues i
  have hU : Uᴴ*U=1 := by
    simpa only [U,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU' : U*Uᴴ=1 := Matrix.mul_eq_one_comm.mp hU
  have hdiag : M = U*diagonal d*Uᴴ := by
    simpa only [U,d,Matrix.star_eq_conjTranspose,Function.comp_apply] using hM.spectral_theorem
  have hp (j : ℕ) : M^j = U*(diagonal d)^j*Uᴴ := by
    induction j with
    | zero => simpa using hU'.symm
    | succ j ih =>
      rw [pow_succ,ih]
      conv_lhs => rw [hdiag]
      simp only [mul_assoc, ← mul_assoc Uᴴ U, hU, one_mul]
      rw [pow_succ,mul_assoc]
  change (star ψ) ⬝ᵥ ((M^j).mulVec ψ) = _
  let v := Uᴴ.mulVec ψ
  rw [hp,Matrix.diagonal_pow,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]
  have he : (star ψ) ᵥ* U = star v := by
    unfold v
    rw [star_mulVec,conjTranspose_conjTranspose]
  rw [he]
  change star v ⬝ᵥ (diagonal (fun i => d i^j)).mulVec v = _
  simp only [dotProduct,Matrix.mulVec_diagonal,Pi.star_apply,criticalSpectralMoment,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_pow,criticalHermitianWeights,d,U,Complex.normSq_eq_conj_mul_self,← Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  change star (v i) * ((d i)^j * v i) = (star (v i)*v i)*(d i)^j
  ring

/-- The weights sum to the squared Euclidean norm without any
normalization of the trial vector. -/
theorem criticalHermitianWeights_sum {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : M.IsHermitian) (ψ : B → ℂ) :
    (∑ i, criticalHermitianWeights hM ψ i) = ∑ i, Complex.normSq (ψ i) := by
  have h := criticalHermitianMoment_eq_spectral hM ψ 0
  simp only [pow_zero,one_mulVec,criticalSpectralMoment,mul_one] at h
  apply Complex.ofReal_injective
  rw [← h,Complex.ofReal_sum]
  simp only [Complex.normSq_eq_conj_mul_self,Complex.star_def]

/-- Log-convexity for the real moments of a positive Hermitian
transfer matrix in its physical basis. -/
theorem criticalPositiveHermitianMoment_logConvex {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : M.PosSemidef) (ψ : B → ℂ) (j : ℕ) :
    let m (k : ℕ) := (∑ i, star (ψ i)*((M^k).mulVec ψ) i).re
    (m (j+1))^2 ≤ m j*m (j+2) := by
  dsimp only
  simp only [criticalHermitianMoment_eq_spectral hM.isHermitian ψ,Complex.ofReal_re]
  exact criticalSpectralMoment_logConvex _ _ hM.eigenvalues_nonneg
    (criticalHermitianWeights_nonneg hM.isHermitian ψ) j

end CornerActualScan
end IsingInAField
