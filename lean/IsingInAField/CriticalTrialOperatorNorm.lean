import IsingInAField.CriticalPhysicalColumnGrowth
import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder

namespace IsingInAField
namespace CornerActualScan

private theorem criticalNonnegativeDiagonal_norm {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B] (d : B → ℝ) (hd : ∀ i, 0≤d i) :
    ‖diagonal (fun i => (d i : ℂ))‖ = finiteRealMaximum d := by
  let M := finiteRealMaximum d
  let X := diagonal (fun i => (d i : ℂ))
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hM : 0≤M := (hd i).trans (le_finiteRealMaximum d i)
  have hMi : M=d i := hi
  change ‖X‖ = M
  apply le_antisymm
  · rw [Matrix.cstar_norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro x
    let y := (Matrix.toEuclideanCLM (n:=B) (𝕜:=ℂ) X) x
    have hy (i : B) : y i = (d i : ℂ)*x i := by
      change ((Matrix.toEuclideanLin X) x) i = _
      rw [Matrix.toEuclideanLin_apply]
      change X.mulVec x i = _
      exact Matrix.mulVec_diagonal _ _ _
    change ‖y‖ ≤ M*‖x‖
    apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg _))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    simp_rw [hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd _),mul_pow,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hd i) (le_finiteRealMaximum d i) _) (sq_nonneg _)
  · let x := EuclideanSpace.single i (1 : ℂ)
    have hx : ‖x‖=1 := by simp [x]
    have hX : (EuclideanSpace.equiv B ℂ).symm (X.mulVec x) =
        EuclideanSpace.single i (d i : ℂ) := by
      unfold x EuclideanSpace.single
      change (EuclideanSpace.equiv B ℂ).symm (X.mulVec (Pi.single i 1)) = _
      unfold X
      rw [Matrix.diagonal_mulVec_single,mul_one]
      rfl
    have he := Matrix.l2_opNorm_mulVec X x
    rw [hx,mul_one,hX,EuclideanSpace.norm_single,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hd i),← hMi] at he
    exact he

/-- Identification of the Gram largest-singular-value convention with
the Euclidean operator norm, including singular and zero matrices. -/
theorem criticalLargestSingular_eq_l2Norm {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B] (C : Matrix B B ℂ) :
    criticalLargestSingular C = ‖C‖ := by
  let G := C*Cᴴ
  let hG := Matrix.posSemidef_self_mul_conjTranspose C
  let d := hG.isHermitian.eigenvalues
  let X := diagonal (fun i => (d i : ℂ))
  let U := hG.isHermitian.eigenvectorUnitary
  have hdiag : G = (U : Matrix B B ℂ)*X*(U : Matrix B B ℂ)ᴴ := by
    simpa only [U,X,d,Matrix.star_eq_conjTranspose,Function.comp_apply] using hG.isHermitian.spectral_theorem
  have hX : Xᴴ=X := by
    ext i j
    by_cases h : i=j
    · subst j; simp [X,Matrix.conjTranspose_apply,Complex.star_def]
    · simp [X,Matrix.conjTranspose_apply,h,Ne.symm h]
  have hnorm : ‖G‖=‖X‖ := by
    rw [hdiag,mul_assoc,CStarRing.norm_coe_unitary_mul,← Matrix.l2_opNorm_conjTranspose (X * (U : Matrix B B ℂ)ᴴ),
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hX,CStarRing.norm_coe_unitary_mul]
  have hmax : ‖G‖=finiteRealMaximum d := hnorm.trans (criticalNonnegativeDiagonal_norm _ hG.eigenvalues_nonneg)
  have hsq : ‖G‖ = ‖C‖^2 := by
    have he := Matrix.l2_opNorm_conjTranspose_mul_self Cᴴ
    simpa [G,pow_two,Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] using he
  change Real.sqrt (finiteRealMaximum d) = _
  rw [← hmax,hsq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg C)]

end CornerActualScan
end IsingInAField
