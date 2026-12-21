import IsingInAField.CriticalFoldingPaddedFamily
import IsingInAField.CriticalFoldingScalarBoundary
import IsingInAField.CriticalFoldingBoundaryRanks

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_pad_one_off {D r : ℕ} [NeZero D]
    (h : r≤D) (hr : r=1) {j : Fin D} (hj : j≠0) :
    j ∉ Set.range (Fin.castLEEmb h) := by
  rintro ⟨a,rfl⟩
  apply hj
  apply Fin.ext
  change a.val=0
  have ha := a.isLt
  omega

/-- Both exterior bonds have rank one. Their two complex phases are
harmless because the normalized half-chain Gram mass fixes each modulus. -/
theorem criticalFolding_padded_endpoints {L D : ℕ} [NeZero D]
    (φ : Bits L→ℂ) (hφ : ∑ a, Complex.normSq (φ a)=1)
    (hr : ∀ i (hi : i≤L), (criticalFoldingCutAt φ i hi).rank≤D) :
    let U := criticalFoldingPaddedLeft φ hr
    let V := criticalFoldingPaddedRight φ hr
    (∃ s : ℂ, star s*s=1 ∧ ∀ a j, U 0 (by omega) a j=if j=0 then s else 0) ∧
    (∃ t : ℂ, star t*t=1 ∧ ∀ j a, V 0 (by omega) j a=if j=0 then t else 0) ∧
    (∀ a b, φ a=(U L le_rfl*V 0 (by omega)) a b) := by
  classical
  dsimp only
  let U := criticalFoldingPaddedLeft φ hr
  let V := criticalFoldingPaddedRight φ hr
  let z : Bits 0 := fun i => Fin.elim0 i
  let s := U 0 (by omega) z 0
  let t := V 0 (by omega) 0 z
  obtain ⟨hL,hR⟩ := criticalFolding_boundary_ranks φ hφ
  have hUb (a j) : U 0 (by omega) a j=if j=0 then s else 0 := by
    by_cases hj : j=0
    · subst j
      rw [show a=z from Subsingleton.elim _ _]
      simp [s]
    · rw [if_neg hj]
      exact criticalPadRect_right_off _ _ _ _
        (criticalFolding_pad_one_off (hr 0 (by omega)) hL hj)
  have hVb (j a) : V 0 (by omega) j a=if j=0 then t else 0 := by
    by_cases hj : j=0
    · subst j
      rw [show a=z from Subsingleton.elim _ _]
      simp [t]
    · rw [if_neg hj]
      unfold V criticalFoldingPaddedRight
      simp only [Nat.sub_zero]
      exact criticalPadRect_left_off _ _ _
        (criticalFolding_pad_one_off (hr L le_rfl) hR hj) _
  have hs : star s*s=1 := criticalFolding_scalar_boundary_unit _ _ hUb
    (criticalFolding_padded_left_mass φ hφ hr 0 (by omega))
  have ht : star t*t=1 := by
    let W := (V 0 (by omega))ᵀ
    apply criticalFolding_scalar_boundary_unit W t (fun a j => hVb j a)
    have hm := criticalFolding_padded_right_mass φ hφ hr 0 (by omega)
    change (∑ i, ∑ j, Complex.normSq ((V 0 (by omega)*(V 0 (by omega))ᴴ) i j))=1 at hm
    have he (i j) : (Wᴴ*W) i j = (V 0 (by omega)*(V 0 (by omega))ᴴ) j i := by
      simp only [W,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro a _
      exact mul_comm _ _
    simp_rw [he]
    rw [Finset.sum_comm]
    exact hm
  refine ⟨⟨s,hs,hUb⟩,⟨t,ht,hVb⟩,?_⟩
  intro a b
  let C := criticalFoldingCutData φ L le_rfl
  let e : Bits 0 ≃ Bits (L-L) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  let f := Fin.castLEEmb (hr L le_rfl)
  change φ a =
    (criticalPadRect (Function.Embedding.refl _) f C.left *
     criticalPadRect f (Function.Embedding.refl _) (C.right.submatrix id e)) a b
  rw [criticalPadRect_mul]
  have hE := criticalPadRect_on (Function.Embedding.refl _) (Function.Embedding.refl _)
    (C.left*(C.right.submatrix id e)) a b
  change criticalPadRect (Function.Embedding.refl _) (Function.Embedding.refl _)
    (C.left*(C.right.submatrix id e)) a b=(C.left*(C.right.submatrix id e)) a b at hE
  rw [hE]
  have hC : (C.left*(C.right.submatrix id e)) a b=(C.left*C.right) a (e b) := rfl
  rw [hC,← C.factor]
  change φ a=φ (Fin.append a (e b) ∘ Fin.cast _)
  rw [Fin.append_right_nil a (e b) (by omega)]
  congr 1

end CornerActualScan
end IsingInAField
