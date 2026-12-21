import IsingInAField.CriticalTrialPadNorm

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder BigOperators
namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalPadRect {I J I' J' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I'] [DecidableEq J']
    (e : I ↪ I') (f : J ↪ J') (M : Matrix I J ℂ) : Matrix I' J' ℂ :=
  criticalPadIsometry e * M * (criticalPadIsometry f)ᴴ

theorem criticalPadRect_on {I J I' J' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I'] [DecidableEq J']
    (e : I ↪ I') (f : J ↪ J') (M : Matrix I J ℂ) (i : I) (j : J) :
    criticalPadRect e f M (e i) (f j) = M i j := by
  classical
  unfold criticalPadRect
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,criticalPadIsometry,Matrix.of_apply,
    e.injective.eq_iff,f.injective.eq_iff]
  rw [Finset.sum_eq_single j]
  · simp only [if_true,star_one,mul_one]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      simp [ha.symm]
    · simp
  · intro a _ ha
    simp [ha.symm]
  · simp

theorem criticalPadRect_left_off {I J I' J' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I'] [DecidableEq J']
    (e : I ↪ I') (f : J ↪ J') (M : Matrix I J ℂ) {a : I'} (ha : a ∉ Set.range e) (b : J') :
    criticalPadRect e f M a b = 0 := by
  have hx : ∀ i, a ≠ e i := fun i h => ha ⟨i,h.symm⟩
  simp [criticalPadRect,Matrix.mul_apply,criticalPadIsometry,hx]

theorem criticalPadRect_right_off {I J I' J' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I'] [DecidableEq J']
    (e : I ↪ I') (f : J ↪ J') (M : Matrix I J ℂ) (a : I') {b : J'} (hb : b ∉ Set.range f) :
    criticalPadRect e f M a b = 0 := by
  have hx : ∀ i, b ≠ f i := fun i h => hb ⟨i,h.symm⟩
  simp [criticalPadRect,Matrix.mul_apply,Matrix.conjTranspose_apply,criticalPadIsometry,hx]

theorem criticalPadRect_eq_of_entries {I J I' J' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I'] [DecidableEq J']
    (e : I ↪ I') (f : J ↪ J') (M : Matrix I J ℂ) (N : Matrix I' J' ℂ)
    (h₀ : ∀ i j, N (e i) (f j)=M i j)
    (h₁ : ∀ a b, a ∉ Set.range e → N a b=0)
    (h₂ : ∀ a b, b ∉ Set.range f → N a b=0) :
    N=criticalPadRect e f M := by
  classical
  ext a b
  by_cases ha : a ∈ Set.range e
  · obtain ⟨i,rfl⟩ := ha
    by_cases hb : b ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hb
      rw [h₀,criticalPadRect_on]
    · rw [h₂ _ _ hb,criticalPadRect_right_off _ _ _ _ hb]
  · rw [h₁ _ _ ha,criticalPadRect_left_off _ _ _ ha]

private theorem criticalPadIsometry_norm {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Nonempty I] (e : I↪J) :
    ‖criticalPadIsometry e‖=1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (criticalPadIsometry e)
  rw [criticalPadIsometry_star_mul,norm_one] at hh
  nlinarith [norm_nonneg (criticalPadIsometry e),sq_nonneg (‖criticalPadIsometry e‖-1)]

theorem criticalPadRect_norm {I J I' J' : Type*}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [DecidableEq I] [DecidableEq J]
    [DecidableEq I'] [DecidableEq J'] [Nonempty I] [Nonempty J]
    (e : I↪I') (f : J↪J') (M : Matrix I J ℂ) : ‖criticalPadRect e f M‖=‖M‖ := by
  let U := criticalPadIsometry e
  let V := criticalPadIsometry f
  have hu : Uᴴ*U=1 := criticalPadIsometry_star_mul e
  have hv : Vᴴ*V=1 := criticalPadIsometry_star_mul f
  have hU : ‖U‖=1 := criticalPadIsometry_norm e
  have hV : ‖V‖=1 := criticalPadIsometry_norm f
  have hU' : ‖Uᴴ‖=1 := (Matrix.l2_opNorm_conjTranspose U).trans hU
  have hV' : ‖Vᴴ‖=1 := (Matrix.l2_opNorm_conjTranspose V).trans hV
  have hcontract : ∀ (B : Matrix I' J' ℂ), ‖Uᴴ*B*V‖≤‖B‖ := by
    intro B
    calc
      _ ≤ ‖Uᴴ*B‖*‖V‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖*‖B‖)*‖V‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = _ := by rw [hU',hV,one_mul,mul_one]
  have hback : Uᴴ*(U*M*Vᴴ)*V=M := by
    rw [← Matrix.mul_assoc Uᴴ (U*M),← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,
      Matrix.mul_assoc M Vᴴ V,hv,Matrix.mul_one]
  change ‖U*M*Vᴴ‖=‖M‖
  apply le_antisymm
  · calc
      _ ≤ ‖U*M‖*‖Vᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖*‖M‖)*‖Vᴴ‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = _ := by rw [hU,hV',one_mul,mul_one]
  · have hh := hcontract (U*M*Vᴴ)
    rwa [hback] at hh

end CornerActualScan
end IsingInAField
