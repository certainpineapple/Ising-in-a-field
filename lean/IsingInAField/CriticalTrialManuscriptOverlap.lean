import IsingInAField.CriticalPhysicalTopIndex
import IsingInAField.CriticalTrialOptimizer

open Matrix Filter
open scoped Topology ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- Revised E23 L238: at a single fixed normalized optimizing pair,
for all sufficiently large even widths and every nonnegative height,
the actual leading-state overlap obeys the displayed lower bound.
The exact physical leading/runner-up eigenvalues are used. -/
theorem criticalTrial_manuscript_overlap (D : ℕ) [NeZero D] :
    let q := Real.exp (-2*criticalSquareCoupling)
    let F := criticalTrialFD D q
    let g := criticalBulkSpectralPressure
    let δ := g-Real.log F
    ∃ A : Bool → Matrix (Fin D) (Fin D) ℂ,
      criticalTrialE_singularNorm A=1 ∧ criticalLargestSingular (criticalTrialB q A)=F ∧
      ∀ᶠ k : ℕ in atTop,
        let L := 2*(k+1)
        let Λ := criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos
        let second := criticalPhysicalGridValue L false
        let f := Real.log Λ-(L : ℝ)*g
        let Δ := Real.log (Λ/second)
        ∃ w : Bits L → ℂ,
          (∑ i, star (w i)*w i=1) ∧
          (criticalComplexPhysicalTransfer L).mulVec w=(Λ : ℂ) • w ∧
          ∀ j : ℕ,
            Real.exp (-(j : ℝ)*((L : ℝ)*δ+f))-(D : ℝ)^2*Real.exp (-(j : ℝ)*Δ) ≤
              Complex.normSq (∑ i, star (w i)*criticalAlternatingTrial A (k+1) i) := by
  dsimp only
  let q := Real.exp (-2*criticalSquareCoupling)
  obtain ⟨A,hA,hB,_⟩ := criticalTrialFD_attained (D:=D) q
  refine ⟨A,hA,hB,?_⟩
  have hk : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k≤2*k; omega) tendsto_id
  filter_upwards [hk.eventually criticalPhysicalTopIndex_eventually,
    hk.eventually criticalPeriodicTopEigenvalue_eq_grid_eventually] with k hspec htop
  dsimp only at hspec htop ⊢
  let L := 2*(k+1)
  let hT := criticalComplexPhysicalTransfer_posSemidef L
  let Λ := criticalPhysicalGridValue L true
  let second := criticalPhysicalGridValue L false
  change criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos=Λ at htop
  obtain ⟨i,j,hij,hi,hj,hrest⟩ := hspec
  rw [htop]
  let w : Bits L → ℂ := ⇑(hT.isHermitian.eigenvectorBasis i)
  have hu : ∑ j, star (w j)*w j=1 := by
    change dotProduct (star w) w=1
    simpa only [if_pos rfl] using criticalUnitary_basis_dot hT.isHermitian i i
  have he : (criticalComplexPhysicalTransfer L).mulVec w=(Λ : ℂ) • w := by
    have hh := hT.isHermitian.mulVec_eigenvectorBasis i
    rw [hi] at hh
    exact hh
  refine ⟨w,hu,he,?_⟩
  intro height
  have hF : 0 < criticalLargestSingular (criticalTrialB q A) := by
    rw [hB]
    exact criticalTrialFD_pos q
  have h := criticalPhysicalTrial_overlap_of_spectralGap A hA k height i
    (criticalPhysicalGridValue_pos L true) (criticalPhysicalGridValue_pos L false)
    hi hrest hF
  dsimp only at h
  rwa [hB] at h

end CornerActualScan
end IsingInAField
