import IsingInAField.CriticalSingularNorm

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Input singular modes lying strictly above the specified threshold. -/
noncomputable def criticalSingularHigh (A : Matrix ι κ ℝ) (t : ℝ) : Finset κ :=
  Finset.univ.filter (fun i => t < criticalRightSingularValue A i)

theorem criticalSingularHigh_mem (A : Matrix ι κ ℝ) (t : ℝ) (i : κ) :
    i ∈ criticalSingularHigh A t ↔ t < criticalRightSingularValue A i := by
  simp [criticalSingularHigh]

/-- Coordinate projection onto the high singular modes of A. -/
noncomputable def criticalSingularRestrict (A : Matrix ι κ ℝ) (t : ℝ) :
    EuclideanSpace ℝ κ →ₗ[ℝ] (criticalSingularHigh A t → ℝ) where
  toFun x i := (criticalRightSingularBasis A).repr x i.val
  map_add' x y := by ext i; simp
  map_smul' α x := by ext i; simp

/-- Isometric inclusion of the high singular coordinates into the
physical column space. -/
noncomputable def criticalSingularExpand (A : Matrix ι κ ℝ) (t : ℝ) :
    (criticalSingularHigh A t → ℝ) →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun x := ∑ i, x i • criticalRightSingularBasis A i.val
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' α x := by simp [Finset.smul_sum,MulAction.mul_smul]

private theorem criticalSingular_repr_sq (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    (∑ i, ((criticalRightSingularBasis A).repr x i)^2) = ‖x‖^2 := by
  simpa only [OrthonormalBasis.repr_apply_apply,Real.norm_eq_abs,sq_abs] using
    (criticalRightSingularBasis A).sum_sq_norm_inner x

theorem criticalSingularExpand_repr (A : Matrix ι κ ℝ) (t : ℝ)
    (x : criticalSingularHigh A t → ℝ) (i : κ) :
    (criticalRightSingularBasis A).repr (criticalSingularExpand A t x) i =
      if hi : i ∈ criticalSingularHigh A t then x ⟨i,hi⟩ else 0 := by
  classical
  change (criticalRightSingularBasis A).repr (∑ j, x j • criticalRightSingularBasis A j.val) i = _
  simp only [map_sum,map_smul,OrthonormalBasis.repr_self]
  change (PiLp.projₗ 2 (fun _ : κ => ℝ) i : EuclideanSpace ℝ κ →ₗ[ℝ] ℝ)
    (∑ j, x j • EuclideanSpace.single j.val 1) = _
  simp only [map_sum,map_smul,PiLp.projₗ_apply,EuclideanSpace.single_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases hi : i ∈ criticalSingularHigh A t
  · rw [dif_pos hi,Finset.sum_eq_single ⟨i,hi⟩]
    · simp
    · intro j _ hj
      have hji : j.val ≠ i := fun h => hj (Subtype.ext h)
      simp [hji,Ne.symm hji]
    · simp
  · rw [dif_neg hi]
    apply Finset.sum_eq_zero
    intro j _
    have hji : j.val ≠ i := fun h => hi (h ▸ j.property)
    simp [hji,Ne.symm hji]

theorem criticalSingularExpand_injective (A : Matrix ι κ ℝ) (t : ℝ) :
    Function.Injective (criticalSingularExpand A t) := by
  intro x y h
  funext i
  have he := congrArg (fun z => (criticalRightSingularBasis A).repr z i.val) h
  simpa only [criticalSingularExpand_repr,dif_pos i.property] using he

theorem criticalSingular_le_of_restrict_zero (A : Matrix ι κ ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ κ) (hx : criticalSingularRestrict A t x = 0) :
    ‖Matrix.toEuclideanLin A x‖ ≤ t*‖x‖ := by
  have hs : ‖Matrix.toEuclideanLin A x‖^2 ≤ (t*‖x‖)^2 := by
    rw [criticalRightSingular_norm_sq,mul_pow,← criticalSingular_repr_sq A x,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ criticalSingularHigh A t
    · have he : (criticalRightSingularBasis A).repr x i = 0 :=
        congrFun hx ⟨i,hi⟩
      rw [he]; simp
    · have he : criticalRightSingularValue A i ≤ t := le_of_not_gt fun h =>
        hi ((criticalSingularHigh_mem A t i).mpr h)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2) (sq_nonneg _)
  nlinarith [mul_nonneg ht (norm_nonneg x)]

theorem criticalSingular_expand_lt (A : Matrix ι κ ℝ) {t : ℝ} (ht : 0 ≤ t)
    {x : criticalSingularHigh A t → ℝ} (hx : x ≠ 0) :
    t*‖criticalSingularExpand A t x‖ < ‖Matrix.toEuclideanLin A (criticalSingularExpand A t x)‖ := by
  let X := criticalSingularExpand A t x
  have hs : (t*‖X‖)^2 < ‖Matrix.toEuclideanLin A X‖^2 := by
    rw [criticalRightSingular_norm_sq,mul_pow,← criticalSingular_repr_sq A X,Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i ∈ criticalSingularHigh A t
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ht ((criticalSingularHigh_mem A t i).mp hi).le 2) (sq_nonneg _)
      · simp [X,criticalSingularExpand_repr,hi]
    · obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp (fun h => hx (funext h))
      refine ⟨i.val,Finset.mem_univ _,?_⟩
      have hlt := (criticalSingularHigh_mem A t i.val).mp i.property
      have hp := pow_lt_pow_left₀ hlt ht (by decide : (2 : ℕ) ≠ 0)
      rw [show (criticalRightSingularBasis A).repr X i.val = x i by
        simp [X,criticalSingularExpand_repr,i.property]]
      exact mul_lt_mul_of_pos_right hp (sq_pos_of_ne_zero hi)
  exact (sq_lt_sq₀ (mul_nonneg ht (norm_nonneg X)) (norm_nonneg _)).mp hs

end CornerActualScan
end IsingInAField
