import IsingInAField.CriticalFoldingManuscriptTail
import IsingInAField.CriticalFoldingRotationRenyi

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- E23 L294 in uniform ε form of the o(1), for the unrotated physical
unit leading state. The exact same maximum discarded Schmidt mass is
used for every ε and all positive D. -/
theorem criticalFolding_manuscript_maxTail {α ε : ℝ}
    (hα : 0<α) (hα₁ : α<1) (hε : 0<ε) :
    ∃ L₀ : ℕ, ∀ {L D : ℕ}, L₀≤L → 0<D →
      ∀ w : Bits L→ℂ, (∑ a, Complex.normSq (w a))=1 →
      (criticalComplexPhysicalTransfer L).mulVec w =
        (criticalPhysicalGridValue L true : ℂ) • w →
      criticalFoldingMaxPrefixTail w D ≤ Real.exp (((1-α)/α)*
        (((1+1/α)/12+ε)*Real.log (L : ℝ)-Real.log (D : ℝ))) := by
  obtain ⟨L₀,hL₀⟩ := criticalPeriodicPrefix_renyi_uniform hα hα₁.ne hε
  refine ⟨L₀,?_⟩
  intro L D hL hD w hw he
  apply criticalFolding_maxTail_of_uniformRenyi hα hα₁ hD w hw
  intro m n hl
  subst L
  let R := physicalRotationComplex (m+n)
  let v := Rᴴ.mulVec w
  have hR : Rᴴ*R=1 := physicalRotation_isUnitary _
  have hR' : R*Rᴴ=1 := Matrix.mul_eq_one_comm.mp hR
  have hv : (∑ j, star (v j)*v j)=1 := by
    change dotProduct (star (Rᴴ.mulVec w)) (Rᴴ.mulVec w)=1
    rw [criticalUnitary_dot_preserve _ (by simpa only [Matrix.conjTranspose_conjTranspose] using hR')]
    simpa only [dotProduct,Pi.star_apply,Complex.normSq_eq_conj_mul_self,Complex.star_def,Complex.ofReal_sum,
      Complex.ofReal_one] using congrArg Complex.ofReal hw
  have hTv : (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (m+n))).mulVec v =
      (criticalPhysicalGridValue (m+n) true : ℂ) • v := by
    rw [physicalRotation_similar]
    change (Rᴴ*criticalComplexPhysicalTransfer (m+n)*R).mulVec (Rᴴ.mulVec w)=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hR',Matrix.mul_one,
      ← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]
  have hRv : R.mulVec v=w := by
    rw [show v=Rᴴ.mulVec w from rfl,Matrix.mulVec_mulVec,hR',Matrix.one_mulVec]
  change criticalPhysicalCutRenyi (m:=m) (n:=n) (Equiv.refl _) w α ≤ _
  rw [← hRv,criticalFolding_rotation_renyi m n v α]
  exact hL₀ m n hL v hv hTv

end CornerActualScan
end IsingInAField
