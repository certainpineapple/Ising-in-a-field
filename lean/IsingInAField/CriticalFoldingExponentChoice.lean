import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalFoldingCost (α : ℝ) : ℝ :=
  2*α/(1-α)+(1+1/α)/12

/-- Exact optimum of the scalar tradeoff in revised E23 L306. -/
theorem criticalFoldingCost_minimizer :
    let α := (1+Real.sqrt 24)⁻¹
    α ∈ Set.Ioo (0 : ℝ) 1 ∧
      criticalFoldingCost α = (1+2*Real.sqrt 6)/6 ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, criticalFoldingCost α ≤ criticalFoldingCost t := by
  let k := Real.sqrt 24
  let u := Real.sqrt 6
  have hk : 0<k := Real.sqrt_pos.2 (by norm_num)
  have hu : 0≤u := Real.sqrt_nonneg _
  have hk2 : k^2=24 := Real.sq_sqrt (by norm_num)
  have hu2 : u^2=6 := Real.sq_sqrt (by norm_num)
  have hku : k=2*u := by
    apply (sq_eq_sq₀ hk.le (by positivity)).mp
    nlinarith
  let α := (1+k)⁻¹
  have hα0 : 0<α := inv_pos.mpr (by linarith)
  have hα1 : α<1 := (inv_lt_one₀ (by linarith : 0<1+k)).mpr (by linarith)
  have hform {t : ℝ} (ht0 : 0<t) (ht1 : t<1) :
      criticalFoldingCost t - (1+k)/6 =
        (k*(t/(1-t))-1)^2 / (12*(t/(1-t))) := by
    unfold criticalFoldingCost
    field_simp [ht0.ne',show 1-t≠0 by linarith]
    ring_nf
    rw [hk2]
    ring
  have hαx : k*(α/(1-α))=1 := by
    dsimp [α]
    field_simp [show 1+k≠0 by linarith, show 1-(1+k)⁻¹≠0 by exact sub_ne_zero.mpr hα1.ne.symm]
  have he : criticalFoldingCost α = (1+k)/6 := by
    have h := hform hα0 hα1
    rw [hαx] at h
    exact sub_eq_zero.mp (by simpa using h)
  refine ⟨⟨hα0,hα1⟩,he.trans (by rw [hku]),?_⟩
  intro t ht
  rw [he,← sub_nonneg,hform ht.1 ht.2]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (div_nonneg ht.1.le (by linarith [ht.2])))

end CornerActualScan
end IsingInAField
