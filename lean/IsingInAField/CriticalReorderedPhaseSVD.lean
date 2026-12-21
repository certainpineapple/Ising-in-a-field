import IsingInAField.CriticalFermionicCovariance
import IsingInAField.CriticalPhaseCrossSVD
import IsingInAField.CriticalLocalMinorDensity

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- The old sites carried to the prefix by the fermionic order. -/
def criticalCutSitePredicate {m n : ℕ} (σ : Equiv.Perm (Fin (m+n))) (i : Fin (m+n)) : Prop :=
  (σ i).val < m

instance {m n : ℕ} (σ : Equiv.Perm (Fin (m+n))) :
    DecidablePred (criticalCutSitePredicate σ) := fun _ => inferInstanceAs (Decidable (_ < _))

private def criticalCutPrefixEquiv {m n : ℕ} (σ : Equiv.Perm (Fin (m+n))) :
    Fin m ≃ {j // criticalCutSitePredicate σ j} where
  toFun i := ⟨σ.symm (Fin.castAdd n i),by simpa [criticalCutSitePredicate] using i.isLt⟩
  invFun j := ⟨(σ j.val).val,j.property⟩
  left_inv i := by ext; simp
  right_inv j := by
    apply Subtype.ext
    exact σ.symm_apply_apply j.val

private def criticalCutSuffixEquiv {m n : ℕ} (σ : Equiv.Perm (Fin (m+n))) :
    Fin n ≃ {j // ¬ criticalCutSitePredicate σ j} where
  toFun i := ⟨σ.symm (Fin.natAdd m i),by simp [criticalCutSitePredicate]⟩
  invFun j := ⟨(σ j.val).val-m,by
    have h := (σ j.val).isLt
    have h₀ := j.property
    change ¬ (σ j.val).val < m at h₀
    omega⟩
  left_inv i := by ext; simp
  right_inv j := by
    apply Subtype.ext
    apply σ.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    have h := j.property
    change ¬ (σ j.val).val < m at h
    change m+((σ j.val).val-m) = _
    omega

/-- The actual cross block of the reordered phase transform. -/
noncomputable def criticalReorderedPhaseCross {m n : ℕ} (σ : Equiv.Perm (Fin (m+n))) :
    Matrix (Fin m) (Fin n) ℝ :=
  (criticalReorderedPhase σ (criticalPhaseMatrix (m+n) true)).submatrix
    (Fin.castAdd n) (Fin.natAdd m)

/-- Left and right singular coordinates for the physical complement
blocks after an arbitrary fermionic mode reordering. -/
theorem criticalReorderedPhase_prefix_svd {m n : ℕ} (hL : 0 < m+n)
    (σ : Equiv.Perm (Fin (m+n))) :
    let A := criticalPrefixCovariance (criticalReorderedPhase σ (criticalPhaseMatrix (m+n) true))
    let C := criticalReorderedPhaseCross σ
    ∃ (U V : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ),
      U*U.transpose = 1 ∧ V*V.transpose = 1 ∧ (∀ j, 0 < v j ∧ v j ≤ 1) ∧
      A = U.transpose*diagonal v*V ∧
      U*(C*C.transpose)*U.transpose = diagonal (fun j => 1-v j^2) := by
  classical
  dsimp only
  let I := criticalCutSitePredicate σ
  let e := criticalCutPrefixEquiv σ
  let f := criticalCutSuffixEquiv σ
  let r := Matrix.reindexAlgEquiv ℝ ℝ e.symm
  obtain ⟨U,V,v,hu,hv,hbound,hA,hC⟩ := criticalPhaseInternal_cross_svd hL I
  have htranspose (X : Matrix {j // I j} {j // I j} ℝ) :
      r X.transpose = (r X).transpose := by ext i j; rfl
  have hdiag (d : {j // I j} → ℝ) : r (diagonal d) = diagonal (d ∘ e) := by
    ext i j
    simp [r,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.diagonal_apply]
  have hA' : r (criticalPhaseInternal I) =
      criticalPrefixCovariance (criticalReorderedPhase σ (criticalPhaseMatrix (m+n) true)) := by
    ext i j
    rfl
  have hC' : r (criticalPhaseCross I * (criticalPhaseCross I).transpose) =
      criticalReorderedPhaseCross σ * (criticalReorderedPhaseCross σ).transpose := by
    change (criticalPhaseCross I * (criticalPhaseCross I).transpose).submatrix e e = _
    rw [← Matrix.submatrix_mul_equiv _ _ e f e]
    congr 1 <;> ext i j <;> rfl
  have hu' := congrArg r hu
  have hv' := congrArg r hv
  have hA'' := congrArg r hA
  have hC'' := congrArg r hC
  simp only [map_mul,map_one,htranspose,hA',hC',hdiag] at hu' hv' hA'' hC''
  refine ⟨r U,r V,v ∘ e,hu',hv',fun i => hbound (e i),?_,hC''⟩
  have hU' := Matrix.mul_eq_one_comm.mp hu'
  have hV' := Matrix.mul_eq_one_comm.mp hv'
  calc
    _ = ((r U).transpose * r U) *
        criticalPrefixCovariance (criticalReorderedPhase σ (criticalPhaseMatrix (m+n) true)) *
          ((r V).transpose*r V) := by rw [hU',hV',one_mul,mul_one]
    _ = (r U).transpose * (r U *
        criticalPrefixCovariance (criticalReorderedPhase σ (criticalPhaseMatrix (m+n) true)) *
          (r V).transpose) * r V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hA'']

end CornerActualScan
end IsingInAField
