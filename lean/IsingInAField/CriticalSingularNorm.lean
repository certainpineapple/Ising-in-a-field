import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Real.StarOrdered

open Matrix
open scoped BigOperators RealInnerProductSpace

namespace IsingInAField
namespace CornerActualScan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

noncomputable def criticalRightGram (A : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  A.conjTranspose * A

theorem criticalRightGram_posSemidef (A : Matrix ι κ ℝ) :
    (criticalRightGram A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A

noncomputable def criticalRightSingularValue (A : Matrix ι κ ℝ) (i : κ) : ℝ :=
  Real.sqrt ((criticalRightGram_posSemidef A).isHermitian.eigenvalues i)

noncomputable def criticalRightSingularBasis (A : Matrix ι κ ℝ) :
    OrthonormalBasis κ ℝ (EuclideanSpace ℝ κ) :=
  (criticalRightGram_posSemidef A).isHermitian.eigenvectorBasis

/-- Gram singular values control the Euclidean output norm exactly in
the associated orthonormal right singular basis. -/
theorem criticalRightSingular_norm_sq (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖Matrix.toEuclideanLin A x‖^2 =
      ∑ i, (criticalRightSingularValue A i)^2 * ((criticalRightSingularBasis A).repr x i)^2 := by
  classical
  let G := criticalRightGram A
  let hG := (criticalRightGram_posSemidef A).isHermitian
  let b := criticalRightSingularBasis A
  let L := Matrix.toEuclideanLin A
  have hGL (y : EuclideanSpace ℝ κ) :
      Matrix.toEuclideanLin G y = LinearMap.adjoint L (L y) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp only [G,criticalRightGram,L,toEuclideanLin_apply,Equiv.apply_symm_apply,← Matrix.mulVec_mulVec]
  have he (i : κ) : Matrix.toEuclideanLin G (b i) = hG.eigenvalues i • b i := by
    apply (WithLp.equiv 2 (κ → ℝ)).injective
    rw [Matrix.piLp_equiv_toEuclideanLin_apply]
    exact hG.mulVec_eigenvectorBasis i
  have hi (i : κ) : (b.repr (Matrix.toEuclideanLin G x) i) = hG.eigenvalues i*b.repr x i := by
    simp only [OrthonormalBasis.repr_apply_apply]
    rw [hGL,LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_left,← hGL,he,
      real_inner_smul_left]
  have hS (i : κ) : (criticalRightSingularValue A i)^2 = hG.eigenvalues i :=
    Real.sq_sqrt ((criticalRightGram_posSemidef A).eigenvalues_nonneg i)
  calc
    _ = ⟪L x,L x⟫ := by rw [real_inner_self_eq_norm_sq]
    _ = ⟪x, Matrix.toEuclideanLin G x⟫ := by rw [hGL,LinearMap.adjoint_inner_right]
    _ = ∑ i, ⟪x,b i⟫ * ⟪b i,Matrix.toEuclideanLin G x⟫ :=
      (b.sum_inner_mul_inner x _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show ⟪x,b i⟫ = ⟪b i,x⟫ from real_inner_comm _ _,
        ← b.repr_apply_apply,← b.repr_apply_apply,hi,hS]
      change b.repr x i * (hG.eigenvalues i * b.repr x i) = hG.eigenvalues i*(b.repr x i)^2
      ring

end CornerActualScan
end IsingInAField
