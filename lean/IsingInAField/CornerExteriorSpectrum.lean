import IsingInAField.CornerExteriorScan
import Mathlib.LinearAlgebra.Matrix.Spectrum

open Matrix
open scoped BigOperators

namespace IsingInAField

variable {τ n : Type*} [Fintype τ] [DecidableEq τ] [Fintype n] [DecidableEq n]

omit [Fintype τ] in
private theorem cornerExteriorMatrix_real_transpose (A : Matrix τ τ ℝ) :
    cornerExteriorMatrix (n := n) Aᵀ = (cornerExteriorMatrix (n := n) A)ᵀ := by
  apply Matrix.ext
  intro S T
  change ((A.submatrix T.embedding S.embedding)ᵀ).det =
    (A.submatrix T.embedding S.embedding).det
  exact Matrix.det_transpose _

/-- Orthogonal diagonalization of the real exterior matrix, with each
eigenvalue explicitly a product over one subset family. -/
theorem cornerExteriorMatrix_real_spectral (A : Matrix τ τ ℝ) (hA : A.IsHermitian) :
    ∃ Q : Matrix (CornerExteriorFamily τ n) (CornerExteriorFamily τ n) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      cornerExteriorMatrix (n := n) A =
        Q * diagonal (fun F : CornerExteriorFamily τ n => ∏ i : n, hA.eigenvalues (F.embedding i)) * Qᵀ := by
  classical
  let U : Matrix τ τ ℝ := hA.eigenvectorUnitary
  let Q := cornerExteriorMatrix (n := n) U
  have hU₁ : Uᵀ * U = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU₂ : U * Uᵀ = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hdiag : A = U * diagonal hA.eigenvalues * Uᵀ := by
    simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id,Function.id_comp] using hA.spectral_theorem
  refine ⟨Q,?_,?_,?_⟩
  · rw [← cornerExteriorMatrix_real_transpose, ← cornerExteriorMatrix_mul, hU₁, cornerExteriorMatrix_one]
  · rw [← cornerExteriorMatrix_real_transpose, ← cornerExteriorMatrix_mul, hU₂, cornerExteriorMatrix_one]
  · conv_lhs => rw [hdiag]
    rw [cornerExteriorMatrix_mul,cornerExteriorMatrix_mul,cornerExteriorMatrix_diagonal,
      cornerExteriorMatrix_real_transpose]

end IsingInAField
