import IsingInAField.CriticalHilbertCellKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace IsingInAField
namespace CornerActualScan

/-- The analytic Hilbert kernel becomes a convolution kernel after the
logarithmic unitary change of variables. -/
theorem criticalHilbertKernel_exp_coordinates (u v : ℝ) :
    Real.exp (u/2) * (1/(Real.pi*(Real.exp u+Real.exp v))) * Real.exp (v/2) =
      1/(2*Real.pi*Real.cosh ((u-v)/2)) := by
  have hp := Real.pi_pos
  have hsum : 0 < Real.exp u+Real.exp v := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hcosh := Real.cosh_pos ((u-v)/2)
  field_simp [hp.ne',hsum.ne',hcosh.ne']
  rw [Real.cosh_eq]
  have h1 : Real.exp (u/2) * Real.exp (v/2) * Real.exp ((u-v)/2) = Real.exp u := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (u/2) * Real.exp (v/2) * Real.exp (-((u-v)/2)) = Real.exp v := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  linear_combination Real.pi*h1 + Real.pi*h2

end CornerActualScan
end IsingInAField
