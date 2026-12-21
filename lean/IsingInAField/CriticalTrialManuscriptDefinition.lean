import IsingInAField.CriticalTrialStrictness

open Matrix Filter
open scoped Topology Matrix.L2OpNorm
namespace IsingInAField
namespace CornerActualScan

/-- Revised E23 equation (def): the critical optimum is a maximum over
nonzero pairs in the Euclidean largest-singular-value metric, and the
deficit is measured against the actual normalized torus pressure. -/
theorem criticalTrial_manuscript_definition (D : ℕ) [NeZero D] :
    let q := Real.exp (-2*criticalSquareCoupling)
    let ratio (A : Bool → Matrix (Fin D) (Fin D) ℂ) :=
      criticalLargestSingular (criticalTrialB q A) / criticalLargestSingular (criticalTrialE A)
    IsGreatest {v : ℝ | ∃ A : Bool → Matrix (Fin D) (Fin D) ℂ, A ≠ 0 ∧ ratio A = v}
      (criticalTrialFD D q) ∧
    ∃ p : ℝ, Tendsto (fun L : ℕ => windingTorusPressure L L 0 criticalSquareCoupling 0)
      atTop (𝓝 p) ∧ criticalTrialDelta D = p-(2*criticalSquareCoupling+Real.log (criticalTrialFD D q)) := by
  dsimp only
  let q := Real.exp (-2*criticalSquareCoupling)
  obtain ⟨A,hA,hB,hmax⟩ := criticalTrialFD_attained (D:=D) q
  have hNE : A≠0 := by
    intro ha
    have hZ := (criticalTrialE_eq_zero_iff A).mpr ha
    change criticalLargestSingular (criticalTrialE A)=1 at hA
    rw [hZ,criticalLargestSingular_eq_l2Norm,norm_zero] at hA
    exact zero_ne_one hA
  refine ⟨⟨⟨A,hNE,?_⟩,?_⟩, criticalTrialDelta_eq_pressure D⟩
  · change criticalLargestSingular (criticalTrialE A)=1 at hA
    rw [hA,hB,div_one]
  · rintro v ⟨B,hB0,rfl⟩
    simpa only [criticalLargestSingular_eq_l2Norm,criticalTrialObjective] using hmax B

end CornerActualScan
end IsingInAField
