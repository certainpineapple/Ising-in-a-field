import IsingInAField.CriticalTrialPadNorm
import IsingInAField.CriticalTrialOptimizer

open Matrix
open scoped BigOperators Matrix.L2OpNorm
namespace IsingInAField
namespace CornerActualScan

private theorem criticalPadMatrix_eq_of_entries {I J : Type*} [Fintype I] [DecidableEq J]
    (e : I ↪ J) (M : Matrix I I ℂ) (N : Matrix J J ℂ)
    (h₀ : ∀ i j, N (e i) (e j)=M i j)
    (h₁ : ∀ a b, a ∉ Set.range e → N a b=0)
    (h₂ : ∀ a b, b ∉ Set.range e → N a b=0) :
    N = criticalPadMatrix e M := by
  classical
  ext a b
  by_cases ha : a ∈ Set.range e
  · obtain ⟨i,rfl⟩ := ha
    by_cases hb : b ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hb
      rw [h₀,criticalPadMatrix_on]
    · rw [h₂ _ _ hb,criticalPadMatrix_right_off _ _ _ hb]
  · rw [h₁ _ _ ha,criticalPadMatrix_left_off _ _ ha]

private theorem criticalProdMap_not_range {I J K L : Type*}
    (e : I ↪ J) (f : K ↪ L) (a : J × L) (ha : a ∉ Set.range (e.prodMap f)) :
    a.1 ∉ Set.range e ∨ a.2 ∉ Set.range f := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨j,hj⟩ := h.2
  exact ha ⟨(i,j),Prod.ext hi hj⟩

private theorem criticalTrialPencil_padding {D E : ℕ} (e : Fin D ↪ Fin E)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (q : ℝ) (s : Bool) :
    criticalTrialPencil q s (fun b => criticalPadMatrix e (A b)) =
      criticalPadMatrix e (criticalTrialPencil q s A) := by
  simp only [criticalTrialPencil,criticalPadMatrix,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul]

theorem criticalTrialE_padding {D E : ℕ} (e : Fin D ↪ Fin E)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) :
    criticalTrialE (fun b => criticalPadMatrix e (A b)) =
      criticalPadMatrix (e.prodMap e) (criticalTrialE A) := by
  apply criticalPadMatrix_eq_of_entries
  · intro i j
    simp only [criticalTrialE, Matrix.of_apply,Function.Embedding.coe_prodMap,
      Prod.map_fst,Prod.map_snd,criticalPadMatrix_on]
  · intro a b ha
    obtain h | h := criticalProdMap_not_range e e a ha
    · simp [criticalTrialE,criticalPadMatrix_left_off _ _ h]
    · simp [criticalTrialE,criticalPadMatrix_left_off _ _ h]
  · intro a b hb
    obtain h | h := criticalProdMap_not_range e e b hb
    · simp [criticalTrialE,criticalPadMatrix_right_off _ _ _ h]
    · simp [criticalTrialE,criticalPadMatrix_right_off _ _ _ h]

theorem criticalTrialB_padding {D E : ℕ} (e : Fin D ↪ Fin E)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (q : ℝ) :
    criticalTrialB q (fun b => criticalPadMatrix e (A b)) =
      criticalPadMatrix ((Function.Embedding.refl Bool).prodMap (e.prodMap e)) (criticalTrialB q A) := by
  let f := (Function.Embedding.refl Bool).prodMap (e.prodMap e)
  change _ = criticalPadMatrix f _
  apply criticalPadMatrix_eq_of_entries
  · intro i j
    simp only [criticalTrialB,Matrix.of_apply,criticalTrialPencil_padding,f,
      Function.Embedding.coe_prodMap,Prod.map_fst,Prod.map_snd,Function.Embedding.refl_apply,
      criticalPadMatrix_on]
  · intro a b ha
    have hr : a.2 ∉ Set.range (e.prodMap e) := by
      intro hab
      obtain ⟨u,hu⟩ := hab
      exact ha ⟨(a.1,u),Prod.ext rfl hu⟩
    obtain h | h := criticalProdMap_not_range e e a.2 hr
    · simp [criticalTrialB,criticalTrialPencil_padding,criticalPadMatrix_left_off _ _ h]
    · simp [criticalTrialB,criticalTrialPencil_padding,criticalPadMatrix_left_off _ _ h]
  · intro a b hb
    have hr : b.2 ∉ Set.range (e.prodMap e) := by
      intro hab
      obtain ⟨u,hu⟩ := hab
      exact hb ⟨(b.1,u),Prod.ext rfl hu⟩
    obtain h | h := criticalProdMap_not_range e e b.2 hr
    · simp [criticalTrialB,criticalTrialPencil_padding,criticalPadMatrix_right_off _ _ _ h]
    · simp [criticalTrialB,criticalTrialPencil_padding,criticalPadMatrix_right_off _ _ _ h]

/-- Zero padding exactly preserves both singular norms, so enlarging the
allowed bond dimension can never reduce the optimal ratio. -/
theorem criticalTrialFD_mono {D E : ℕ} [NeZero D] [NeZero E] (h : D≤E) (q : ℝ) :
    criticalTrialFD D q ≤ criticalTrialFD E q := by
  let e : Fin D ↪ Fin E := Fin.castLEEmb h
  obtain ⟨A,hA,hB,_⟩ := criticalTrialFD_attained (D:=D) q
  obtain ⟨_,_,_,hmax⟩ := criticalTrialFD_attained (D:=E) q
  have he : ‖criticalTrialE A‖=1 := by
    rw [← criticalLargestSingular_eq_l2Norm]
    exact hA
  have hb : ‖criticalTrialB q A‖=criticalTrialFD D q := by
    rwa [← criticalLargestSingular_eq_l2Norm]
  have hp := hmax (fun a => criticalPadMatrix e (A a))
  unfold criticalTrialObjective at hp
  rw [criticalTrialE_padding,criticalTrialB_padding,criticalPadMatrix_norm,criticalPadMatrix_norm,
    he,hb,div_one] at hp
  exact hp

end CornerActualScan
end IsingInAField
