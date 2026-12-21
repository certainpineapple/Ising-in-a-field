import IsingInAField.CriticalPhasePolynomialRemainder
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

open Complex Filter Metric Set
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

private noncomputable def criticalCosecantComplexRaw (z : ℂ) : ℂ :=
  1/Complex.sin ((Real.pi : ℂ)*z)-1/((Real.pi : ℂ)*z)-1/((Real.pi : ℂ)*(1-z))

private noncomputable def criticalCosecantSine (z : ℂ) : ℂ :=
  Complex.sin ((Real.pi : ℂ)*z)

private noncomputable def criticalCosecantPoleRemoved (z : ℂ) : ℂ :=
  1/(dslope criticalCosecantSine 0 z) - 1/(Real.pi : ℂ) - z/((Real.pi : ℂ)*(1-z))

private theorem criticalCosecantSine_deriv_zero :
    deriv criticalCosecantSine 0 = (Real.pi : ℂ) := by
  have h := (Complex.hasDerivAt_sin ((Real.pi : ℂ)*0)).comp 0
    ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ))
  simpa [criticalCosecantSine, Function.comp_def] using h.deriv

private theorem criticalCosecantSine_zero_iff (z : ℂ) :
    criticalCosecantSine z = 0 ↔ ∃ j : ℤ, z = (j : ℂ) := by
  unfold criticalCosecantSine
  rw [Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_⟩
    rwa [mul_comm ((Real.pi : ℝ) : ℂ) (j : ℂ)]
  · rintro ⟨j,rfl⟩
    exact ⟨j,mul_comm _ _⟩

private theorem criticalCosecantSine_ball_zero {z : ℂ}
    (hz : z ∈ ball (1/2 : ℂ) 1) (h : criticalCosecantSine z = 0) :
    z = 0 ∨ z = 1 := by
  obtain ⟨j,rfl⟩ := (criticalCosecantSine_zero_iff z).mp h
  rw [mem_ball,dist_eq_norm,← Complex.ofReal_intCast,← Complex.ofReal_one,
    ← Complex.ofReal_ofNat,← Complex.ofReal_div,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_lt] at hz
  have ha : (-1 : ℤ) < j := by exact_mod_cast (show (-1 : ℝ)<j by linarith [hz.1])
  have hb : j < 2 := by exact_mod_cast (show (j : ℝ)<2 by linarith [hz.2])
  have hv : j = 0 ∨ j = 1 := by omega
  rcases hv with rfl | hj
  · left; simp
  · right; simp [hj]

private theorem criticalCosecantPoleRemoved_zero : criticalCosecantPoleRemoved 0 = 0 := by
  simp [criticalCosecantPoleRemoved,dslope_same,criticalCosecantSine_deriv_zero]

private theorem criticalCosecantPoleRemoved_differentiableOn :
    DifferentiableOn ℂ criticalCosecantPoleRemoved (ball 0 (1/2)) := by
  let U := ball (0 : ℂ) (1/2)
  have hU : U ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by norm_num)
  have hS : Differentiable ℂ criticalCosecantSine := by unfold criticalCosecantSine; fun_prop
  have hq : DifferentiableOn ℂ (dslope criticalCosecantSine 0) U :=
    (Complex.differentiableOn_dslope hU).mpr hS.differentiableOn
  have hU' (z : ℂ) (hz : z ∈ U) : z ∈ ball (1/2 : ℂ) 1 := by
    have h := dist_triangle z (0 : ℂ) (1/2 : ℂ)
    have h' : dist (0 : ℂ) (1/2 : ℂ) = 1/2 := by norm_num [dist_eq_norm,Complex.norm_div]
    rw [h'] at h
    exact mem_ball.mpr (h.trans_lt (by have hh := mem_ball.mp hz; linarith))
  have h1 (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    rintro rfl
    norm_num [U,mem_ball,dist_eq_norm] at hz
  have hn (z : ℂ) (hz : z ∈ U) : dslope criticalCosecantSine 0 z ≠ 0 := by
    by_cases h0 : z = 0
    · subst z
      rw [dslope_same,criticalCosecantSine_deriv_zero]
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · rw [dslope_of_ne _ h0,slope_def_field,sub_zero]
      simp only [criticalCosecantSine,mul_zero,Complex.sin_zero,sub_zero]
      apply div_ne_zero _ h0
      intro he
      exact (criticalCosecantSine_ball_zero (hU' z hz) he).elim h0 (h1 z hz)
  exact (((differentiableOn_const _).div hq hn).sub (differentiableOn_const _)).sub
    (differentiableOn_id.div ((differentiableOn_const _).mul ((differentiableOn_const _).sub differentiableOn_id))
      (fun z hz => mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (sub_ne_zero.mpr (h1 z hz).symm)))

private theorem criticalCosecantLocal_agrees {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1)
    (hs : criticalCosecantSine z ≠ 0) :
    dslope criticalCosecantPoleRemoved 0 z = criticalCosecantComplexRaw z := by
  rw [dslope_of_ne _ hz,slope_def_field,sub_zero,criticalCosecantPoleRemoved_zero,sub_zero]
  unfold criticalCosecantPoleRemoved criticalCosecantComplexRaw
  rw [dslope_of_ne _ hz,slope_def_field,sub_zero]
  simp only [criticalCosecantSine,mul_zero,Complex.sin_zero,sub_zero]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change Complex.sin ((Real.pi : ℂ)*z) ≠ 0 at hs
  field_simp [hz,sub_ne_zero.mpr h1.symm,hp,hs]
  ring

private theorem criticalCosecantComplexRaw_reflect (z : ℂ) :
    criticalCosecantComplexRaw (1-z) = criticalCosecantComplexRaw z := by
  unfold criticalCosecantComplexRaw
  rw [show (Real.pi : ℂ)*(1-z) = (Real.pi : ℂ)-(Real.pi : ℂ)*z by ring,
    Complex.sin_pi_sub,show (1:ℂ)-(1-z)=z by ring]
  ring

/-- The analytic extension of the cosecant remainder across both of its
removed endpoint poles. -/
noncomputable def criticalCosecantComplexExtension (z : ℂ) : ℂ :=
  if z = 0 ∨ z = 1 then deriv criticalCosecantPoleRemoved 0 else criticalCosecantComplexRaw z

theorem criticalCosecantComplexExtension_differentiableOn :
    DifferentiableOn ℂ criticalCosecantComplexExtension (ball (1/2 : ℂ) 1) := by
  have hl : DifferentiableOn ℂ (dslope criticalCosecantPoleRemoved 0) (ball 0 (1/2)) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ (by norm_num))).mpr
      criticalCosecantPoleRemoved_differentiableOn
  have he (z : ℂ) (hz : z ∈ ball 0 (1/2)) :
      criticalCosecantComplexExtension z = dslope criticalCosecantPoleRemoved 0 z := by
    by_cases h : z = 0
    · subst z; simp [criticalCosecantComplexExtension,dslope_same]
    have h1 : z ≠ 1 := by rintro rfl; norm_num [mem_ball,dist_eq_norm] at hz
    have hB : z ∈ ball (1/2 : ℂ) 1 := by
      have hD := dist_triangle z (0 : ℂ) (1/2 : ℂ)
      have he : dist (0 : ℂ) (1/2 : ℂ) = 1/2 := by norm_num [dist_eq_norm,Complex.norm_div]
      rw [he] at hD
      exact mem_ball.mpr (hD.trans_lt (by have := mem_ball.mp hz; linarith))
    rw [criticalCosecantComplexExtension,if_neg (not_or.mpr ⟨h,h1⟩)]
    exact (criticalCosecantLocal_agrees h h1
      (fun hh => (criticalCosecantSine_ball_zero hB hh).elim h h1)).symm
  have h0 : DifferentiableAt ℂ criticalCosecantComplexExtension 0 :=
    (hl.congr he).differentiableAt (ball_mem_nhds _ (by norm_num))
  have hsym (z : ℂ) : criticalCosecantComplexExtension (1-z) = criticalCosecantComplexExtension z := by
    have h : 1-z = 0 ∨ 1-z = 1 ↔ z = 0 ∨ z = 1 := by
      constructor
      · rintro (h|h)
        · right; linear_combination -h
        · left; linear_combination -h
      · rintro (h|h)
        · right; linear_combination -h
        · left; linear_combination -h
    simp only [criticalCosecantComplexExtension,h,criticalCosecantComplexRaw_reflect]
  intro z hz
  rcases eq_or_ne z 0 with rfl | hn₀
  · exact h0.differentiableWithinAt
  rcases eq_or_ne z 1 with rfl | hn₁
  · have h0₁ : DifferentiableAt ℂ criticalCosecantComplexExtension (1-(1:ℂ)) := by simpa using h0
    have h0' : DifferentiableAt ℂ (fun z : ℂ => criticalCosecantComplexExtension (1-z)) 1 :=
      h0₁.comp 1 ((differentiableAt_const (1:ℂ)).sub differentiableAt_id)
    exact (by simpa only [hsym] using h0' : DifferentiableAt ℂ criticalCosecantComplexExtension 1).differentiableWithinAt
  · apply DifferentiableAt.differentiableWithinAt
    have hnS : criticalCosecantSine z ≠ 0 := fun h =>
      (criticalCosecantSine_ball_zero hz h).elim hn₀ hn₁
    have hraw : DifferentiableAt ℂ criticalCosecantComplexRaw z := by
      unfold criticalCosecantComplexRaw
      have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact (((differentiableAt_const _).div (by unfold criticalCosecantSine; fun_prop) hnS).sub
         ((differentiableAt_const _).div (by fun_prop) (mul_ne_zero hπ hn₀))).sub
         ((differentiableAt_const _).div (by fun_prop) (mul_ne_zero hπ (sub_ne_zero.mpr hn₁.symm)))
    apply hraw.congr_of_eventuallyEq
    have hh : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 ∧ w ≠ 1 := by
      exact Filter.Eventually.and (isOpen_compl_singleton.mem_nhds hn₀)
        (isOpen_compl_singleton.mem_nhds hn₁)
    filter_upwards [hh] with w hw
    simp [criticalCosecantComplexExtension,hw.1,hw.2]

theorem criticalCosecantComplexExtension_re {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (criticalCosecantComplexExtension (t : ℂ)).re = criticalCosecantRegularPart t := by
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have h1 : (t : ℂ) ≠ 1 := by exact_mod_cast ht.2.ne
  rw [criticalCosecantComplexExtension,if_neg (not_or.mpr ⟨h0,h1⟩)]
  unfold criticalCosecantComplexRaw criticalCosecantRegularPart
  have he : 1-(t : ℂ) = ((1-t : ℝ) : ℂ) := by push_cast; rfl
  rw [he,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sin]
  simp only [← Complex.ofReal_one,← Complex.ofReal_div,← Complex.ofReal_sub,Complex.ofReal_re]

end CornerActualScan
end IsingInAField
