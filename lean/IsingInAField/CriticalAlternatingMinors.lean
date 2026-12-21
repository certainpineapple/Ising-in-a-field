import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Complex.Basic

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

abbrev CriticalColumnSet (L k : ℕ) := {J : Finset (Fin L) // J.card = k}

noncomputable def criticalColumnOrder {L k : ℕ} (J : CriticalColumnSet L k) : Fin k ↪ Fin L :=
  (J.val.orderEmbOfFin J.property).toEmbedding

private theorem criticalColumnOrder_range {L k : ℕ} (J : CriticalColumnSet L k) :
    Set.range (criticalColumnOrder J) = (J.val : Set (Fin L)) :=
  Finset.range_orderEmbOfFin J.val J.property

private noncomputable def criticalColumnRestriction (L k : ℕ) (J : CriticalColumnSet L k) :
    (Fin L → ℂ) →ₗ[ℂ] (Fin k → ℂ) where
  toFun f := f ∘ criticalColumnOrder J
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem critical_alternating_sum_apply {ι : Type*} {L k : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M] (J : Finset ι)
    (G : ι → (Fin L → ℂ) [⋀^Fin k]→ₗ[ℂ] M) (A : Matrix (Fin k) (Fin L) ℂ) :
    (∑ j ∈ J, G j) A = ∑ j ∈ J, G j A := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih => rw [Finset.sum_insert hj,AlternatingMap.add_apply,ih,Finset.sum_insert hj]

/-- Expanding an alternating multilinear form in the coordinate basis
sums one determinant for each ordered subset of columns. -/
theorem critical_alternating_eq_minor_sum {L k : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : (Fin L → ℂ) [⋀^Fin k]→ₗ[ℂ] M) (W : Matrix (Fin k) (Fin L) ℂ) :
    F W =
      ∑ J : CriticalColumnSet L k, (W.submatrix id (criticalColumnOrder J)).det •
        F (fun i => Pi.basisFun ℂ (Fin L) (criticalColumnOrder J i)) := by
  classical
  let e := Pi.basisFun ℂ (Fin L)
  let c := Pi.basisFun ℂ (Fin k)
  let G (J : CriticalColumnSet L k) :=
    (c.det.compLinearMap (criticalColumnRestriction L k J)).smulRight
      (F (fun i => e (criticalColumnOrder J i)))
  have hG (J : CriticalColumnSet L k) (A : Matrix (Fin k) (Fin L) ℂ) :
      G J A = (A.submatrix id (criticalColumnOrder J)).det •
        F (fun i => e (criticalColumnOrder J i)) := by
    change c.det (fun i j => A i (criticalColumnOrder J j)) •
      F (fun i => e (criticalColumnOrder J i)) = _
    rw [Pi.basisFun_det_apply]
    rfl
  have hFG : F = ∑ J, G J := by
    apply Basis.ext_alternating e
    intro f hf
    let J₀ : CriticalColumnSet L k := ⟨Finset.univ.image f,
      (Finset.card_image_of_injective _ hf).trans (Fintype.card_fin k)⟩
    rw [critical_alternating_sum_apply,Finset.sum_eq_single J₀]
    · let g (i : Fin k) : J₀.val := ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      have hg : Function.Bijective g := by
        constructor
        · intro i j h
          exact hf (congrArg Subtype.val h)
        · intro z
          obtain ⟨i,_,hi⟩ := Finset.mem_image.mp z.property
          exact ⟨i,Subtype.ext hi⟩
      let σ : Equiv.Perm (Fin k) := (Equiv.ofBijective g hg).trans
        (J₀.val.orderIsoOfFin J₀.property).toEquiv.symm
      have hσ (i : Fin k) : criticalColumnOrder J₀ (σ i) = f i := by
        exact congrArg Subtype.val ((J₀.val.orderIsoOfFin J₀.property).toEquiv.apply_symm_apply (g i))
      rw [hG]
      have hF : F (fun i => e (f i)) =
          Equiv.Perm.sign σ • F (fun i => e (criticalColumnOrder J₀ i)) := by
        simpa only [Function.comp_def,hσ] using
          (F.map_perm (fun i => e (criticalColumnOrder J₀ i)) σ)
      let A : Matrix (Fin k) (Fin L) ℂ := fun i => e (f i)
      have hM : A.submatrix id
          (criticalColumnOrder J₀) = (1 : Matrix (Fin k) (Fin k) ℂ).submatrix σ id := by
        ext i j
        simp only [A,Matrix.submatrix_apply,id_eq,Matrix.one_apply,e,Pi.basisFun_apply,Pi.single_apply]
        rw [← hσ i]
        by_cases hh : σ i = j
        · simp [hh]
        · have hneq : criticalColumnOrder J₀ j ≠ criticalColumnOrder J₀ (σ i) :=
            (criticalColumnOrder J₀).injective.ne (Ne.symm hh)
          simp [hh,hneq,Ne.symm hneq]
      change _ = (A.submatrix id (criticalColumnOrder J₀)).det • _
      rw [hF,hM,Matrix.det_permute,Matrix.det_one,mul_one]
      rw [Units.smul_def,Int.cast_smul_eq_zsmul ℂ]
    · intro J _ hne
      have hx : ∃ i, f i ∉ J.val := Classical.byContradiction fun hn => by
        have hs : J₀.val ⊆ J.val := by
          intro t ht
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
          exact Classical.byContradiction fun hij => hn ⟨i,hij⟩
        exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [J.property,J₀.property])).symm)
      obtain ⟨i,hi⟩ := hx
      rw [hG,Matrix.det_eq_zero_of_row_eq_zero i,zero_smul]
      intro j
      have hj : criticalColumnOrder J j ∈ J.val := by
        change _ ∈ (J.val : Set (Fin L))
        rw [← criticalColumnOrder_range]
        exact ⟨j,rfl⟩
      have hne' : criticalColumnOrder J j ≠ f i := fun h => hi (h ▸ hj)
      simp [Matrix.submatrix_apply,e,Pi.basisFun_apply,Pi.single_apply,hne']
    · simp
  conv_lhs => rw [hFG,critical_alternating_sum_apply]
  exact Finset.sum_congr rfl fun J _ => hG J W

end CornerActualScan
end IsingInAField
