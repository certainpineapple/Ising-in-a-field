import IsingInAField.CriticalTrialOperatorNorm

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Isometric zero extension along a coordinate embedding. -/
noncomputable def criticalPadIsometry {I J : Type*} [DecidableEq J] (e : I ↪ J) :
    Matrix J I ℂ := Matrix.of fun j i => if j=e i then 1 else 0

noncomputable def criticalPadMatrix {I J : Type*} [Fintype I] [DecidableEq J]
    (e : I ↪ J) (M : Matrix I I ℂ) : Matrix J J ℂ :=
  criticalPadIsometry e * M * (criticalPadIsometry e)ᴴ

theorem criticalPadIsometry_star_mul {I J : Type*} [Fintype J] [DecidableEq J] [DecidableEq I]
    (e : I ↪ J) : (criticalPadIsometry e)ᴴ * criticalPadIsometry e = 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,criticalPadIsometry,Matrix.of_apply]
  rw [Finset.sum_eq_single (e i)]
  · simp [Matrix.one_apply,e.injective.eq_iff]
  · intro a _ ha
    simp [ha]
  · simp

theorem criticalPadMatrix_on {I J : Type*} [Fintype I] [DecidableEq J]
    (e : I ↪ J) (M : Matrix I I ℂ) (i j : I) : criticalPadMatrix e M (e i) (e j) = M i j := by
  classical
  have hleft (b : I) : (criticalPadIsometry e * M) (e i) b = M i b := by
    simp only [Matrix.mul_apply,criticalPadIsometry,Matrix.of_apply,e.injective.eq_iff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      simp [ha.symm]
    · simp
  unfold criticalPadMatrix
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,criticalPadIsometry, Matrix.of_apply,
    e.injective.eq_iff]
  rw [Finset.sum_eq_single j]
  · simpa only [if_true,star_one,mul_one,Matrix.mul_apply,criticalPadIsometry,Matrix.of_apply,e.injective.eq_iff] using hleft j
  · intro a _ ha
    simp [ha.symm]
  · simp

theorem criticalPadMatrix_left_off {I J : Type*} [Fintype I] [DecidableEq J]
    (e : I ↪ J) (M : Matrix I I ℂ) {a : J} (ha : a ∉ Set.range e) (b : J) :
    criticalPadMatrix e M a b = 0 := by
  unfold criticalPadMatrix
  have hx : ∀ i, a ≠ e i := fun i h => ha ⟨i,h.symm⟩
  simp [Matrix.mul_apply,criticalPadIsometry,hx]

theorem criticalPadMatrix_right_off {I J : Type*} [Fintype I] [DecidableEq J]
    (e : I ↪ J) (M : Matrix I I ℂ) (a : J) {b : J} (hb : b ∉ Set.range e) :
    criticalPadMatrix e M a b = 0 := by
  unfold criticalPadMatrix
  have hx : ∀ i, b ≠ e i := fun i h => hb ⟨i,h.symm⟩
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,criticalPadIsometry,hx]

theorem criticalPadMatrix_norm {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] [Nonempty I] (e : I ↪ J) (M : Matrix I I ℂ) :
    ‖criticalPadMatrix e M‖ = ‖M‖ := by
  let U := criticalPadIsometry e
  have hU : Uᴴ*U=1 := criticalPadIsometry_star_mul e
  have hn : ‖U‖=1 := by
    have hs := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [hU,norm_one] at hs
    nlinarith [norm_nonneg U, sq_nonneg (‖U‖-1)]
  have hn' : ‖Uᴴ‖=1 := (Matrix.l2_opNorm_conjTranspose U).trans hn
  have hcontract : ∀ (B : Matrix J J ℂ), ‖Uᴴ * B * U‖ ≤ ‖B‖ := by
    intro B
    calc
      _ ≤ ‖Uᴴ*B‖*‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖*‖B‖)*‖U‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = _ := by rw [hn,hn',one_mul,mul_one]
  have hback : Uᴴ*(U*M*Uᴴ)*U=M := by
    rw [← Matrix.mul_assoc Uᴴ (U*M),← Matrix.mul_assoc Uᴴ U,hU,one_mul,
      Matrix.mul_assoc M Uᴴ U,hU,mul_one]
  change ‖U*M*Uᴴ‖ = ‖M‖
  apply le_antisymm
  · calc
      _ ≤ ‖U*M‖*‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖*‖M‖)*‖Uᴴ‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = _ := by rw [hn,hn',one_mul,mul_one]
  · have hh := hcontract (U*M*Uᴴ)
    rwa [hback] at hh

end CornerActualScan
end IsingInAField
