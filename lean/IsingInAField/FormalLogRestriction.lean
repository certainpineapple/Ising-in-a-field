import IsingInAField.FormalLogSeries
import IsingInAField.PowerSeriesRestriction

/-! Setting variables to zero commutes with the normalized formal logarithm. -/

namespace IsingInAField

variable {V K : Type*} [DecidableEq V] [Field K]

theorem restrictSeries_inv (S : Finset V) (f : MvPowerSeries V K)
    (hf : MvPowerSeries.constantCoeff V K f ≠ 0) :
    restrictSeries S f⁻¹ = (restrictSeries S f)⁻¹ := by
  apply (MvPowerSeries.eq_inv_iff_mul_eq_one (by simpa using hf)).mpr
  rw [← map_mul, f.inv_mul_cancel hf, map_one]

theorem restrictSeries_seriesEuler (S : Finset V) (f : MvPowerSeries V K) :
    restrictSeries S (seriesEuler f) = seriesEuler (restrictSeries S f) := by
  apply MvPowerSeries.ext
  intro d
  simp only [coeff_restrictSeries, coeff_seriesEuler]
  by_cases h : d.support ⊆ S <;> simp [h]

theorem restrictSeries_formalLog (S : Finset V) (f : MvPowerSeries V K)
    (hf : MvPowerSeries.constantCoeff V K f ≠ 0) :
    restrictSeries S (formalLog f) = formalLog (restrictSeries S f) := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_restrictSeries, coeff_formalLog, coeff_formalLog, ← restrictSeries_seriesEuler,
    ← restrictSeries_inv S f hf, ← map_mul, coeff_restrictSeries]
  by_cases h : d.support ⊆ S <;> simp [h]

/-- A series that uses only variables from S has the same property after taking the logarithm. -/
theorem coeff_formalLog_eq_zero_off_support (S : Finset V) (f : MvPowerSeries V K)
    (hf : MvPowerSeries.constantCoeff V K f ≠ 0) (hS : restrictSeries S f = f)
    {d : V →₀ ℕ} (hd : ¬d.support ⊆ S) :
    MvPowerSeries.coeff K d (formalLog f) = 0 := by
  have h := coeff_restrictSeries S d (formalLog f)
  rw [restrictSeries_formalLog S f hf, hS, if_neg hd] at h
  exact h

end IsingInAField
