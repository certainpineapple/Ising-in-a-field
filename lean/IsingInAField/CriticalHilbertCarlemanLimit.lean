import IsingInAField.CriticalHilbertCarlemanCycle
import IsingInAField.CriticalHilbertConvolutionInversion
import IsingInAField.CriticalHilbertCycleConvolution

open Filter MeasureTheory Set
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- All positive-order normalized Carleman moments on the actual
expanding positive boxes converge to the explicit Hilbert density. -/
theorem criticalHilbertCarlemanCycle_limit {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Tendsto (fun T : ℝ =>
      (∫ x : Fin (m+1) → ℝ in Set.univ.pi (fun _ => Icc a (a*Real.exp T)),
        criticalHilbertCarlemanCycle x) / T) atTop
      (𝓝 ((1/Real.pi^2) * ∫ x : ℝ in Ioi 0, (1/Real.cosh x)^(m+1))) := by
  simp_rw [criticalHilbertCarlemanCycle_integral ha]
  rw [← criticalHilbertConvolutionPower_at_zero,← criticalHilbertCycleDensity_eq_convolution]
  exact criticalHilbertWindowMoment_normalized m

end CornerActualScan
end IsingInAField
