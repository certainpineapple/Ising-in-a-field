import IsingInAField.CriticalHilbertContinuousLimit

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace IsingInAField
namespace CornerActualScan

/-- The Hilbert spectral distribution tested against continuous
functions which vanish in a neighborhood of zero. -/
theorem criticalHilbertEigenvalue_continuous_away_zero {f : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hf : ContinuousOn f (Icc 0 (4/Real.pi)))
    (hzero : ∀ s ∈ Icc 0 δ, f s = 0) :
    Tendsto (fun n : ℕ => (∑ i, f (criticalHilbertEigenvalue n i)) / Real.log (n : ℝ)) atTop
      (𝓝 ((1/Real.pi^2) * ∫ x : ℝ in Ioi 0, f (criticalHilbertSech x))) := by
  let g (s : ℝ) := f s / max δ s
  have hg : ContinuousOn g (Icc 0 (4/Real.pi)) :=
    hf.div ((continuous_const.max continuous_id).continuousOn)
      (fun x _ => (hδ.trans_le (le_max_left δ x)).ne')
  have he (s : ℝ) (hs : 0 ≤ s) : s*g s = f s := by
    by_cases h : s ≤ δ
    · simp [g,max_eq_left h,hzero s ⟨hs,h⟩]
    · have hs' : s ≠ 0 := fun e => h (e.symm ▸ hδ.le)
      dsimp [g]
      rw [max_eq_right (le_of_not_ge h),mul_comm,div_mul_cancel₀ _ hs']
  have h := criticalHilbertEigenvalue_weighted_continuous hg
  simp_rw [he _ (criticalHilbertEigenvalue_mem _ _).1] at h
  simpa only [he _ (criticalHilbertSech_mem _).1] using h

end CornerActualScan
end IsingInAField
