import IsingInAField.CriticalPhaseFarPower

open Complex Metric Set
open scoped BigOperators Polynomial NNReal

namespace IsingInAField
namespace CornerActualScan

/-- The far aliases of any fixed inverse power have real polynomial
approximants of geometric accuracy on the full separation interval. -/
theorem criticalPhaseFarPower_geometric (p : ℕ) (hp : 2 ≤ p) (a : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∃ P : ℝ[X], P.natDegree ≤ d ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |(a*criticalPhaseFarPower p t).re - P.eval (t-1/2)| ≤ C*(3/4 : ℝ)^d := by
  have hD : DifferentiableOn ℂ (fun z => a*criticalPhaseFarPower p z)
      (closedBall ((1/2 : ℝ) : ℂ) ((3/4 : ℝ≥0) : ℝ)) := by
    apply ((differentiableOn_const a).mul (criticalPhaseFarPower_differentiableOn p hp)).mono
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    apply closedBall_subset_ball
    change ((3/4 : ℝ≥0) : ℝ) < 1
    norm_num
  obtain ⟨C,hC,H⟩ := critical_polynomial_geometric_of_differentiable
    (r := 2/3) (R := 3/4) (q := 3/4) (c := 1/2)
    (by norm_num) (by exact_mod_cast (show (2/3:ℝ)<3/4 by norm_num))
    (by norm_num) (by norm_num) hD
  refine ⟨C,hC,fun d => ?_⟩
  obtain ⟨P,hP,h⟩ := H d
  refine ⟨P,hP,fun t ht => h t ?_⟩
  norm_num
  rw [abs_le]
  constructor <;> linarith [ht.1,ht.2]

end CornerActualScan
end IsingInAField
