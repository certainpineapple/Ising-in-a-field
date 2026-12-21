import IsingInAField.CriticalFoldingBoundaryPhase

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Its padded exterior bond has a single entry. Unit Frobenius mass of
the one-bond Gram matrix forces that boundary scalar to have unit norm. -/
theorem criticalFolding_scalar_boundary_unit {I : Type*} [Unique I] [Fintype I]
    {D : ℕ} [NeZero D] (U : Matrix I (Fin D) ℂ) (s : ℂ)
    (hU : ∀ a j, U a j=if j=0 then s else 0)
    (hm : ∑ i, ∑ j, Complex.normSq ((Uᴴ*U) i j)=1) :
    star s*s=1 := by
  have hentry (i j : Fin D) : ((Uᴴ*U) i j) = if i=0 ∧ j=0 then star s*s else 0 := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,hU, Fintype.sum_unique]
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [hi,hj]
  simp_rw [hentry] at hm
  have hsum (i : Fin D) : (∑ j : Fin D, Complex.normSq
      (if i=0 ∧ j=0 then star s*s else 0)) =
      if i=0 then Complex.normSq (star s*s) else 0 := by
    by_cases hi : i=0 <;> simp [hi, apply_ite Complex.normSq, Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp_rw [hsum,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hm
  have hnorm := Complex.mul_conj s
  have hscalar : star s*s = (Complex.normSq s : ℂ) := by
    rw [mul_comm]
    exact hnorm
  rw [hscalar,Complex.normSq_ofReal] at hm
  have hs : Complex.normSq s=1 := by nlinarith [Complex.normSq_nonneg s]
  rw [hscalar,hs]
  norm_cast

end CornerActualScan
end IsingInAField
