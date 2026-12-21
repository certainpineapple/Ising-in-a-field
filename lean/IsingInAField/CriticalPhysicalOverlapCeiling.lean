import IsingInAField.CriticalOverlapCeiling
import IsingInAField.CriticalPhysicalTopOverlapInvariant

open Matrix Filter
open scoped Topology ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- One physical width cutoff controls the two finite-size errors independently
of the bond dimension and its optimizing pair. -/
theorem criticalPhysical_overlap_gap_scalars_eventually :
    ∀ᶠ k : ℕ in atTop,
      let L := 2*(k+1)
      let Λ := criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos
      let second := criticalPhysicalGridValue L false
      let f := Real.log Λ-(L : ℝ)*criticalBulkSpectralPressure
      let Δ := Real.log (Λ/second)
      f ≤ 5*Real.pi/(48*(L : ℝ)) ∧ Real.pi/(5*(L : ℝ)) ≤ Δ := by
  obtain ⟨C,hC,hest⟩ := criticalPeriodic_spec_gap
  obtain ⟨N,hN⟩ := exists_nat_gt (48*C/Real.pi)
  have hp := Real.pi_pos
  have hk : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k≤2*k; omega) tendsto_id
  filter_upwards [hk.eventually hest, eventually_ge_atTop N] with k H hkN
  dsimp only at H ⊢
  let L : ℝ := ((2*(k+1) : ℕ) : ℝ)
  have hNL : (N : ℝ) ≤ L := by dsimp [L]; exact_mod_cast (show N ≤ 2*(k+1) by omega)
  have hL : (1 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast (show 1 ≤ 2*(k+1) by omega)
  have hLp : 0 < L := by linarith
  have hCL : 48*C ≤ Real.pi*L := by
    have hc' := (div_lt_iff₀ hp).mp hN
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hNL)]
  have herr : C/L^3 ≤ Real.pi/(48*L) := by
    apply (div_le_div_iff₀ (pow_pos hLp 3) (by positivity : 0 < 48*L)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hCL) hLp.le,
      mul_nonneg (mul_nonneg hp.le (sq_nonneg L)) (sub_nonneg.mpr hL)]
  change _ ≤ 5*Real.pi/(48*L) ∧ Real.pi/(5*L) ≤ _
  have h1 := (le_abs_self _).trans (H.1.trans herr)
  have h2 := (neg_le_abs _).trans (H.2.trans herr)
  constructor
  · calc
      _ ≤ Real.pi/(12*L) + Real.pi/(48*L) := by exact (sub_le_iff_le_add.mp h1).trans_eq (add_comm _ _)
      _ = _ := by ring
  · have hh : Real.pi/(5*L) ≤ Real.pi/(4*L) - Real.pi/(48*L) := by
      calc
        _ ≤ (11/48 : ℝ)*(Real.pi/L) := by
          rw [show Real.pi/(5*L) = (1/5 : ℝ)*(Real.pi/L) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring
    let G := Real.log (criticalPeriodicTopEigenvalue (2*(k+1)) criticalSquareCoupling
      criticalSquareCoupling_pos / criticalPhysicalGridValue (2*(k+1)) false)
    change -(G - Real.pi/(4*L)) ≤ Real.pi/(48*L) at h2
    change Real.pi/(5*L) ≤ G
    exact hh.trans (by linarith only [h2])

/-- Revised manuscript line 243: the overlap bound at the literal ceiling
height, with a width threshold independent of the bond dimension. -/
theorem criticalPhysical_ceiling_overlap_uniform :
    ∀ᶠ k : ℕ in atTop,
      ∀ (D : ℕ) (hD : 3 ≤ D),
      letI : NeZero D := ⟨by omega⟩
      let q := Real.exp (-2*criticalSquareCoupling)
      let F := criticalTrialFD D q
      let g := criticalBulkSpectralPressure
      let δ := g-Real.log F
      let L := 2*(k+1)
      let Λ := criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos
      ∃ A : Bool → Matrix (Fin D) (Fin D) ℂ,
        criticalTrialE_singularNorm A=1 ∧ criticalLargestSingular (criticalTrialB q A)=F ∧
        ∃ w : Bits L → ℂ,
          (∑ i, star (w i)*w i=1) ∧
          (criticalComplexPhysicalTransfer L).mulVec w=(Λ : ℂ) • w ∧
          (δ ≤ Real.pi/(48*(L : ℝ)^2) →
            ((D : ℝ)^11)⁻¹ ≤
              Complex.normSq (∑ i, star (w i)*criticalAlternatingTrial A (k+1) i)) := by
  have hk : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k≤2*k; omega) tendsto_id
  filter_upwards [hk.eventually criticalPhysicalTopIndex_eventually,
    hk.eventually criticalPeriodicTopEigenvalue_eq_grid_eventually,
    criticalPhysical_overlap_gap_scalars_eventually] with k hspec htop hgap
  dsimp only at hspec htop hgap ⊢
  intro D hD
  letI : NeZero D := ⟨by omega⟩
  let q := Real.exp (-2*criticalSquareCoupling)
  obtain ⟨A,hA,hB,_⟩ := criticalTrialFD_attained (D:=D) q
  refine ⟨A,hA,hB,?_⟩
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
  intro hδ
  let f := Real.log Λ - (L : ℝ)*criticalBulkSpectralPressure
  let δ := criticalBulkSpectralPressure - Real.log (criticalTrialFD D q)
  let Δ := Real.log (Λ/second)
  have hL : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by dsimp [L]; omega)
  have hLp : (0 : ℝ) < (L : ℝ) := by linarith
  change Real.log (criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos) -
    (L : ℝ)*criticalBulkSpectralPressure ≤ 5*Real.pi/(48*(L : ℝ)) ∧
    Real.pi/(5*(L : ℝ)) ≤ Real.log
      (criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos / second)
    at hgap
  rw [htop] at hgap
  have hf : f ≤ 5*Real.pi/(48*(L : ℝ)) := hgap.1
  have hg : Real.pi/(5*(L : ℝ)) ≤ Δ := hgap.2
  have hA' : (L : ℝ)*δ+f ≤ Real.pi/(8*(L : ℝ)) := calc
    _ ≤ (L : ℝ)*(Real.pi/(48*(L : ℝ)^2)) + 5*Real.pi/(48*(L : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hδ hLp.le) hf
    _ = _ := by field_simp [hLp.ne'] <;> ring
  have hF : 0 < criticalLargestSingular (criticalTrialB q A) := by
    rw [hB]
    exact criticalTrialFD_pos q
  let height := ⌈24*(L : ℝ)*Real.log (D : ℝ)⌉₊
  have h := criticalPhysicalTrial_overlap_of_spectralGap A hA k height i
    (criticalPhysicalGridValue_pos L true) (criticalPhysicalGridValue_pos L false)
    hi hrest hF
  dsimp only at h
  rw [hB] at h
  exact (criticalOverlapCeiling_lower (by exact_mod_cast hD) hL hA' hg).trans h

end CornerActualScan
end IsingInAField
