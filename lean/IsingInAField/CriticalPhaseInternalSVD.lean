import IsingInAField.CriticalPhasePositivePart
import IsingInAField.CriticalSquareSVD

open Matrix
open scoped ComplexOrder BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_real_symmPart_posDef (L : ℕ) (hL : 0 < L) :
    (criticalPhaseMatrix L true + (criticalPhaseMatrix L true).transpose).PosDef := by
  let O := criticalPhaseMatrix L true
  let A := O + O.transpose
  have hO : (Complex.ofRealHom.mapMatrix O).conjTranspose =
      Complex.ofRealHom.mapMatrix O.transpose := by
    ext i j
    simp [Matrix.conjTranspose_apply,Complex.star_def]
  have hP : (Complex.ofRealHom.mapMatrix A).PosDef := by
    change (Complex.ofRealHom.mapMatrix (O+O.transpose)).PosDef
    rw [map_add,← hO]
    exact criticalPhaseHermitianPart_posDef L hL
  refine ⟨?_,?_⟩
  · change (O+O.transpose).conjTranspose = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_add,
      Matrix.transpose_transpose,add_comm]
  · intro x hx
    have hn : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h
      apply hx
      funext i
      exact Complex.ofReal_injective (congrFun h i)
    have he : dotProduct (fun i => star (x i : ℂ))
      ((Complex.ofRealHom.mapMatrix A).mulVec (fun i => (x i : ℂ))) =
        ((dotProduct (star x : Fin L → ℝ) (A.mulVec x) : ℝ) : ℂ) := by
      simp [Matrix.mulVec,dotProduct,Complex.star_def,Complex.ofReal_sum,Complex.ofReal_mul,star_trivial]
    exact Complex.zero_lt_real.mp (he ▸ hP.2 _ hn)

private theorem critical_submatrix_posDef_real {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℝ) (hA : A.PosDef) (e : κ ↪ ι) :
    (A.submatrix e e).PosDef := by
  let B : Matrix ι κ ℝ := Matrix.of fun i j => if i = e j then 1 else 0
  have he (x : κ → ℝ) (i : κ) : B.mulVec x (e i) = x i := by
    simp only [Matrix.mulVec,dotProduct,B,Matrix.of_apply,e.injective.eq_iff]
    simp
  have hB : Function.Injective B.mulVec := by
    intro x y h
    funext i
    exact (he x i).symm.trans ((congrFun h (e i)).trans (he y i))
  have h := hA.conjTranspose_mul_mul_same hB
  have hs : B.conjTranspose * A * B = A.submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,B,Matrix.of_apply,
      ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero]
    simp [eq_comm]
  rwa [hs] at h

theorem criticalPhaseInternal_isUnit {L : ℕ} (hL : 0 < L) (I : Fin L → Prop) [DecidablePred I] :
    IsUnit (criticalPhaseInternal I) := by
  classical
  let A := criticalPhaseInternal I
  have hSym : (A+A.transpose).PosDef := by
    have h := critical_submatrix_posDef_real _ (critical_real_symmPart_posDef L hL)
      (⟨Subtype.val,Subtype.val_injective⟩ : {j // I j} ↪ Fin L)
    simpa only [Matrix.submatrix_add,Matrix.transpose_submatrix,A,criticalPhaseInternal] using h
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  by_contra hn
  have hv : x-y ≠ 0 := sub_ne_zero.mpr hn
  have hz : A.mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub,h,sub_self]
  have h' := hSym.2 (x-y) hv
  simp only [star_trivial,Matrix.add_mulVec,dotProduct_add,hz,dotProduct_zero,zero_add,
    Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,zero_dotProduct] at h'
  exact (lt_irrefl (0 : ℝ)) h'

end CornerActualScan
end IsingInAField
