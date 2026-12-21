import IsingInAField.CriticalTrialMomentLower
import IsingInAField.CriticalHermitianFiniteOverlap
import IsingInAField.CriticalHermitianOverlapWeights
import IsingInAField.CriticalPhysicalGap

open Matrix
open scoped ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- The unrotated finite critical transfer, complexified on the actual
trial-vector index set. -/
noncomputable def criticalComplexPhysicalTransfer (L : ℕ) : Matrix (Bits L) (Bits L) ℂ :=
  (criticalPeriodicTransfer L (Real.exp (-2*criticalSquareCoupling))).map Complex.ofRealHom

theorem criticalComplexPhysicalTransfer_posSemidef (L : ℕ) :
    (criticalComplexPhysicalTransfer L).PosSemidef :=
  criticalPeriodicTransfer_complex_posSemidef L _ (Real.exp_pos _).le

/-- E23 L238 exponential overlap for the actual transfer and trial
pair once the leading eigen-index and second-eigenvalue bounds have
been identified. At an optimizer the base F is exactly F_D. -/
theorem criticalPhysicalTrial_overlap_of_spectralGap {D : ℕ} [NeZero D]
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (hA : criticalTrialE_singularNorm A=1)
    (k j : ℕ) (top : Bits (2*(k+1))) {Λ s : ℝ} (hΛ : 0<Λ) (hs : 0<s)
    (htop : (criticalComplexPhysicalTransfer_posSemidef (2*(k+1))).isHermitian.eigenvalues top=Λ)
    (hrest : ∀ i ≠ top,
      (criticalComplexPhysicalTransfer_posSemidef (2*(k+1))).isHermitian.eigenvalues i ≤ s) :
    let q := Real.exp (-2*criticalSquareCoupling)
    let F := criticalLargestSingular (criticalTrialB q A)
    let g := criticalBulkSpectralPressure
    let δ := g-Real.log F
    let f := Real.log Λ-((2*(k+1) : ℕ) : ℝ)*g
    let Δ := Real.log (Λ/s)
    let w := (criticalComplexPhysicalTransfer_posSemidef (2*(k+1))).isHermitian.eigenvectorBasis top
    0 < F →
    Real.exp (-(j : ℝ)*(((2*(k+1) : ℕ) : ℝ)*δ+f))-(D : ℝ)^2*Real.exp (-(j : ℝ)*Δ) ≤
      Complex.normSq (∑ i, star (w i)*criticalAlternatingTrial A (k+1) i) := by
  dsimp
  intro hF
  let q := Real.exp (-2*criticalSquareCoupling)
  let T := criticalComplexPhysicalTransfer (2*(k+1))
  let hT := criticalComplexPhysicalTransfer_posSemidef (2*(k+1))
  let ψ := criticalAlternatingTrial A (k+1)
  have hq₀ : 0<q := Real.exp_pos _
  have hq₁ : q<1 := Real.exp_lt_one_iff.mpr (by linarith [criticalSquareCoupling_pos])
  have hq : q^2≤1 := le_of_lt (by nlinarith only [mul_pos hq₀ (sub_pos.mpr hq₁),hq₁])
  have hrest' (i) (hi : i≠top) :
      hT.isHermitian.eigenvalues i ≤ Λ * Real.exp (-Real.log (Λ/s)) := by
    rw [Real.exp_neg,Real.exp_log (div_pos hΛ hs), inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hΛ.ne']
    exact hrest i hi
  have hh := criticalPositiveHermitian_overlap_exp hT ψ top hΛ hF criticalBulkSpectralPressure
    (Real.log (Λ/s)) (2*(k+1)) j ((D : ℝ)^2) htop hrest'
    (criticalAlternatingTrial_normSq_bounds A hA k).2
    (criticalAlternatingTrialMoment_geometric_lower q hq₀.le hq A hA j k)
  rw [criticalHermitianWeights_eq_overlap] at hh
  exact hh

end CornerActualScan
end IsingInAField
