import IsingInAField.CriticalPhysicalTopLevels
import IsingInAField.CriticalLeadingPressure

open Matrix Filter
open scoped Topology BigOperators

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalBulkSpectralPressure : ℝ :=
  Real.log (Real.exp (-criticalSquareCoupling) / Real.cosh criticalSquareCoupling) +
    criticalDispersionCosineCoeff 0 / 2

private theorem criticalPhysicalGridValue_log (L : ℕ) (anti : Bool) :
    Real.log (criticalPhysicalGridValue L anti) =
      (L : ℝ) * Real.log (Real.exp (-criticalSquareCoupling) / Real.cosh criticalSquareCoupling) +
        criticalGridTopEnergy L anti := by
  unfold criticalPhysicalGridValue
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp]

theorem criticalPeriodicTopEigenvalue_eq_grid_eventually :
    ∀ᶠ n : ℕ in atTop,
      criticalPeriodicTopEigenvalue (n+2) criticalSquareCoupling criticalSquareCoupling_pos =
        criticalPhysicalGridValue (n+2) true := by
  filter_upwards [criticalPeriodic_top_two_and_projector] with n h
  dsimp only at h
  let C := criticalPeriodicTransfer (n+2) (Real.exp (-2*criticalSquareCoupling))
  let H : C.IsHermitian := (criticalPeriodicTransfer_posDef _ _ (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith [criticalSquareCoupling_pos]))).isHermitian
  change finiteRealMaximum H.eigenvalues = _
  have hSpec (z : ℂ) := critical_real_matrix_complex_eigenvalue_iff C H z
  obtain ⟨i,hi⟩ := (hSpec _).mp h.2.1
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty H.eigenvalues
  have hmax : finiteRealMaximum H.eigenvalues = H.eigenvalues j := hj
  have hlow : criticalPhysicalGridValue (n+2) true ≤ finiteRealMaximum H.eigenvalues :=
    (Complex.ofReal_injective hi) ▸ le_finiteRealMaximum H.eigenvalues i
  have hEig : criticalPeriodicHasEigenvalue (n+2) (H.eigenvalues j) :=
    (hSpec _).mpr ⟨j,rfl⟩
  rcases h.2.2.2.1 _ hEig with he | he
  · rw [hmax]
    exact Complex.ofReal_injective he
  · rw [Complex.ofReal_re] at he
    rw [hmax] at hlow
    exact False.elim (not_le_of_gt h.1 (hlow.trans he))

/-- The paper's finite-size corrections for the physical leading eigenvalue
and the logarithmic gap to the second eigenvalue. -/
theorem criticalPeriodic_spec_gap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      let L := n+2
      let largest := criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos
      let second := criticalPhysicalGridValue L false
      |Real.log largest - (L : ℝ) * criticalBulkSpectralPressure - Real.pi/(12*(L : ℝ))| ≤
        C/(L : ℝ)^3 ∧
      |Real.log (largest/second) - Real.pi/(4*(L : ℝ))| ≤ C/(L : ℝ)^3 := by
  obtain ⟨C₁,h₁,H₁⟩ := criticalGridTopEnergy_expansion
  obtain ⟨C₂,h₂,H₂⟩ := criticalGridTopEnergy_gap_bound
  refine ⟨max C₁ C₂,h₁.trans (le_max_left _ _),?_⟩
  filter_upwards [criticalPeriodicTopEigenvalue_eq_grid_eventually] with n hn
  dsimp only
  rw [hn,Real.log_div (criticalPhysicalGridValue_pos _ _).ne'
    (criticalPhysicalGridValue_pos _ _).ne',criticalPhysicalGridValue_log,criticalPhysicalGridValue_log]
  have ht := H₁ (n+2) (by omega) true
  have hgap := H₂ (n+2) (by omega)
  simp only [if_true] at ht
  constructor
  · unfold criticalBulkSpectralPressure
    rw [show (↑(n+2 : ℕ) * Real.log (Real.exp (-criticalSquareCoupling) /
          Real.cosh criticalSquareCoupling) + criticalGridTopEnergy (n+2) true) -
        ↑(n+2 : ℕ) * (Real.log (Real.exp (-criticalSquareCoupling) /
          Real.cosh criticalSquareCoupling) + criticalDispersionCosineCoeff 0 / 2) =
        criticalGridTopEnergy (n+2) true - (↑(n+2 : ℕ) : ℝ) / 2 *
          criticalDispersionCosineCoeff 0 by ring]
    exact ht.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [add_sub_add_left_eq_sub]
    exact hgap.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))


theorem criticalBulkSpectralPressure_eq_physical :
    ∃ p : ℝ, Tendsto (fun L : ℕ => windingTorusPressure L L 0 criticalSquareCoupling 0)
      atTop (𝓝 p) ∧ criticalBulkSpectralPressure = p - 2*criticalSquareCoupling := by
  obtain ⟨p,hp,hlim⟩ :=
    exists_criticalPeriodicTopEigenvalue_pressure_limit criticalSquareCoupling criticalSquareCoupling_pos
  refine ⟨p,hp,?_⟩
  let f (n : ℕ) := Real.log
    (criticalPeriodicTopEigenvalue (n+2) criticalSquareCoupling criticalSquareCoupling_pos) /
      (↑(n+2 : ℕ) : ℝ)
  have hn : Tendsto (fun n : ℕ => n+2) atTop atTop := (tendsto_add_atTop_iff_nat 2).2 tendsto_id
  have hf : Tendsto f atTop (𝓝 (p-2*criticalSquareCoupling)) := hlim.comp hn
  obtain ⟨C,hC,H⟩ := criticalPeriodic_spec_gap
  have hb : Tendsto (fun n : ℕ =>
      C/(↑(n+2 : ℕ) : ℝ)^4 + (Real.pi/12)/(↑(n+2 : ℕ) : ℝ)^2) atTop (𝓝 0) := by
    have h₁ := (tendsto_const_div_atTop_nhds_zero_nat 1).comp hn
    have h₂ := (h₁.pow 4).const_mul C
    have h₃ := (h₁.pow 2).const_mul (Real.pi/12)
    convert h₂.add h₃ using 1
    · funext n
      dsimp only [Function.comp_def]
      rw [div_pow,div_pow,one_pow,one_pow,mul_one_div,mul_one_div]
    · simp
  have hnorm : Tendsto (fun n : ℕ => |f n - criticalBulkSpectralPressure|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [H] with n h
    dsimp only at h
    let L : ℝ := ↑(n+2 : ℕ)
    have hL : 0 < L := by unfold L; positivity
    have hfL : |f n - criticalBulkSpectralPressure| =
        |Real.log (criticalPeriodicTopEigenvalue (n+2) criticalSquareCoupling
          criticalSquareCoupling_pos) - L * criticalBulkSpectralPressure| / L := by
      let b := Real.log (criticalPeriodicTopEigenvalue (n+2) criticalSquareCoupling
        criticalSquareCoupling_pos)
      change |b/L - criticalBulkSpectralPressure| = |b-L*criticalBulkSpectralPressure|/L
      rw [show b/L - criticalBulkSpectralPressure = (b-L*criticalBulkSpectralPressure)/L
        by field_simp [hL.ne'] ,abs_div,abs_of_pos hL]
    rw [hfL]
    refine (div_le_div_of_nonneg_right (?_ : _ ≤ C/L^3 + Real.pi/(12*L)) hL.le).trans_eq ?_
    · let x := Real.log (criticalPeriodicTopEigenvalue (n+2) criticalSquareCoupling
          criticalSquareCoupling_pos) - L * criticalBulkSpectralPressure
      let y := Real.pi/(12*L)
      have hy : 0 ≤ y := by unfold y; positivity
      change |x| ≤ C/L^3+y
      calc
        _ = |x-y+y| := by rw [sub_add_cancel]
        _ ≤ |x-y| + |y| := abs_add_le _ _
        _ ≤ _ := by rw [abs_of_nonneg hy]; exact add_le_add_right h.1 y
    · change _ = C/L^4 + (Real.pi/12)/L^2
      field_simp
      ring
  have hlimabs : Tendsto (fun n : ℕ => |f n - criticalBulkSpectralPressure|) atTop
      (𝓝 |(p-2*criticalSquareCoupling) - criticalBulkSpectralPressure|) :=
    (hf.sub tendsto_const_nhds).abs
  exact (sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hlimabs hnorm))).symm
end CornerActualScan
end IsingInAField
