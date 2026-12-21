import IsingInAField.CriticalHilbertExponentialCount
import IsingInAField.CriticalHilbertSpectralMoments

namespace IsingInAField
namespace CornerActualScan

/-- Explicit logarithmic count bound at every positive threshold
below the prefactor of the finite Hilbert exponential estimate. -/
theorem criticalHilbertCorner_logarithmic_count {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ 8/Real.pi) :
    ((Finset.univ.filter (fun i => t < criticalHilbertEigenvalue n i)).card : ℝ) ≤
      Real.log (2*(n : ℝ))*Real.log ((8/Real.pi)/t)/(Real.log 2)^2+1 := by
  let H := Real.log (2*(n : ℝ))
  let K := 8/Real.pi
  let a := (Real.log 2)^2
  let z := H*Real.log (K/t)/a
  let r := ⌈z⌉₊
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH : 0 < H := by unfold H; exact Real.log_pos (by linarith)
  have hK : 0 < K := by unfold K; positivity
  have ha : 0 < a := by unfold a; exact sq_pos_of_pos (Real.log_pos (by norm_num))
  have hZ : 0 ≤ z := by
    unfold z
    exact div_nonneg (mul_nonneg hH.le (Real.log_nonneg ((le_div_iff₀ ht).mpr (by simpa using ht')))) ha.le
  have hr : z ≤ (r : ℝ) := Nat.le_ceil _
  have hr' : (r : ℝ) < z+1 := Nat.ceil_lt_add_one hZ
  have hgate : K * Real.exp (-a*r/H) ≤ t := by
    have hh : -a*(r : ℝ)/H ≤ -Real.log (K/t) := by
      apply (div_le_iff₀ hH).mpr
      have hr0 := (div_le_iff₀ ha).mp hr
      nlinarith only [hr0]
    calc
      _ ≤ K*Real.exp (-Real.log (K/t)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) hK.le
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by positivity)]; field_simp
  have hcount := criticalHilbertCorner_exponential_count hn.ne' r
  change (Finset.univ.filter (fun i => K * Real.exp (-a*r/H) < criticalHilbertEigenvalue n i)).card ≤ r at hcount
  have hsub : Finset.univ.filter (fun i => t < criticalHilbertEigenvalue n i) ⊆
      Finset.univ.filter (fun i => K * Real.exp (-a*r/H) < criticalHilbertEigenvalue n i) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgate.trans_lt (Finset.mem_filter.mp hi).2⟩
  exact (by exact_mod_cast (Finset.card_le_card hsub).trans hcount :
    ((Finset.univ.filter (fun i => t < criticalHilbertEigenvalue n i)).card : ℝ) ≤ (r : ℝ)).trans hr'.le

end CornerActualScan
end IsingInAField
