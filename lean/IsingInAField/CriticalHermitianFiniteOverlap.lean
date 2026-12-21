import IsingInAField.CriticalHermitianTrialMoments

open Matrix
open scoped ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- Finite spectral implication in the original logarithmic
normalizations δ=g−log F and f=log Λ−Lg. The only remaining lower-bound
input is the physical unnormalized transfer moment ≥ F^(Lj). -/
theorem criticalPositiveHermitian_overlap_exp {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : M.PosSemidef) (ψ : B → ℂ) (top : B)
    {Λ F : ℝ} (hΛ : 0 < Λ) (hF : 0 < F) (g Δ : ℝ) (L j : ℕ) (b : ℝ)
    (htop : hM.isHermitian.eigenvalues top=Λ)
    (hrest : ∀ i ≠ top, hM.isHermitian.eigenvalues i ≤ Λ * Real.exp (-Δ))
    (hb : (∑ i, Complex.normSq (ψ i)) ≤ b)
    (hm : (F^L)^j ≤ (∑ i, star (ψ i)*((M^j).mulVec ψ) i).re) :
    let δ := g-Real.log F
    let f := Real.log Λ-(L : ℝ)*g
    Real.exp (-(j : ℝ)*((L : ℝ)*δ+f))-b*Real.exp (-(j : ℝ)*Δ) ≤
      criticalHermitianWeights hM.isHermitian ψ top := by
  dsimp
  let mus := hM.isHermitian.eigenvalues
  let w := criticalHermitianWeights hM.isHermitian ψ
  let δ := g-Real.log F
  let f := Real.log Λ-(L : ℝ)*g
  have hm' : (F^L)^j ≤ criticalSpectralMoment mus w j := by
    rw [criticalHermitianMoment_eq_spectral hM.isHermitian ψ,Complex.ofReal_re] at hm
    exact hm
  have hnorm :
      criticalSpectralMoment (fun i => mus i/Λ) w j =
        criticalSpectralMoment mus w j / Λ^j := by
    unfold criticalSpectralMoment
    simp only [div_pow,Finset.sum_div,mul_div_assoc]
  have he : Real.exp (-(j : ℝ)*((L : ℝ)*δ+f)) = (F^L)^j/Λ^j := by
    have hz : -((L : ℝ)*δ+f) = (L : ℝ)*Real.log F-Real.log Λ := by
      unfold δ f
      ring
    rw [show -(j : ℝ)*((L : ℝ)*δ+f) = (j : ℝ)*(-((L : ℝ)*δ+f)) by ring,
      Real.exp_nat_mul,hz,Real.exp_sub,Real.exp_nat_mul,Real.exp_log hF,Real.exp_log hΛ,div_pow]
  have hnormlb :
      Real.exp (-(j : ℝ)*((L : ℝ)*δ+f)) ≤ criticalSpectralMoment (fun i => mus i/Λ) w j := by
    rw [he,hnorm]
    exact div_le_div_of_nonneg_right hm' (pow_nonneg hΛ.le j)
  have hn (i : B) : 0 ≤ mus i/Λ := div_nonneg (hM.eigenvalues_nonneg i) hΛ.le
  have ht : mus top/Λ=1 := by dsimp [mus]; rw [htop,div_self hΛ.ne']
  have hr (i : B) (hi : i≠top) : mus i/Λ ≤ Real.exp (-Δ) := by
    exact (div_le_iff₀ hΛ).mpr (by simpa [mul_comm] using hrest i hi)
  have hw (i : B) : 0 ≤ w i := criticalHermitianWeights_nonneg hM.isHermitian ψ i
  have hb' : (∑ i, w i) ≤ b := by
    unfold w
    rwa [criticalHermitianWeights_sum]
  exact criticalSpectralMoment_overlap_exp _ w top hn hw ht Δ δ f L j b hr hb' hnormlb

end CornerActualScan
end IsingInAField
