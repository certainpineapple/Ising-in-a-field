import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- A real nonsingular square block has left and right orthogonal mode
coordinates, with positive diagonal entries the square roots of its
left Gram eigenvalues. -/
theorem critical_square_svd_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : IsUnit A) :
    ∃ (U V : Matrix ι ι ℝ) (v : ι → ℝ),
      U*U.transpose = 1 ∧ V*V.transpose = 1 ∧ (∀ j, 0 < v j) ∧
      U * A * V.transpose = diagonal v := by
  let H := A*A.transpose
  have hH : H.PosDef := by
    have hI : (1 : Matrix ι ι ℝ).PosDef := PosDef.one
    simpa only [H,mul_one,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hI.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hA)
  let E : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  let U := E.transpose
  let d := hH.isHermitian.eigenvalues
  let v (j : ι) := Real.sqrt (d j)
  let D := diagonal v
  let B := diagonal (fun j => (v j)⁻¹)
  let V := B * (U*A)
  have hu : U*U.transpose = 1 := by
    simpa only [U,E,Matrix.transpose_transpose,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hUd : U*H*U.transpose = diagonal d := by
    simpa only [U,E,d,Matrix.transpose_transpose,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using
      hH.isHermitian.star_mul_self_mul_eq_diagonal
  have hv (j : ι) : 0 < v j := Real.sqrt_pos.2 (hH.eigenvalues_pos j)
  have hv2 (j : ι) : v j*v j = d j := Real.mul_self_sqrt (hH.eigenvalues_pos j).le
  have hdB : diagonal d * B = D := by
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg diagonal
    funext j
    change d j * (v j)⁻¹ = v j
    rw [← hv2 j,mul_assoc,mul_inv_cancel₀ (hv j).ne',mul_one]
  have hBD : B*D = 1 := by
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    apply congrArg diagonal
    funext j
    exact inv_mul_cancel₀ (hv j).ne'
  have hBt : B.transpose = B := by simp [B]
  have hVt : V.transpose = A.transpose * U.transpose * B := by
    simp only [V,Matrix.transpose_mul,hBt]
  have hmid : U*A*(A.transpose*U.transpose*B) = D := by
    calc
      _ = (U*H*U.transpose)*B := by simp only [H,Matrix.mul_assoc]
      _ = _ := by rw [hUd,hdB]
  have hVV : V*V.transpose = 1 := by
    rw [hVt]
    change B*(U*A)*(A.transpose*U.transpose*B) = 1
    rw [Matrix.mul_assoc,hmid,hBD]
  exact ⟨U,V,v,hu,hVV,hv,hVt ▸ hmid⟩

end CornerActualScan
end IsingInAField
