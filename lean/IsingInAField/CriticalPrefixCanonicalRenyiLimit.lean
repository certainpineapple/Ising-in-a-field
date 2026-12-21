import IsingInAField.CriticalModeRenyiDifference
import IsingInAField.CriticalPhysicalCanonicalModes
import IsingInAField.CriticalPrefixCrossCountLimit
import IsingInAField.CriticalPrefixCountDomination
import IsingInAField.CriticalHilbertRenyiLimit

open Filter Set
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

private noncomputable def prefixReferenceModes (b : ℕ) (i : Fin 2 × Fin b) : ℝ :=
  min 1 (criticalHilbertEigenvalue b i.2)

private theorem prefixReference_count (b : ℕ) {t : ℝ} (ht : t < 1) :
    criticalModeCount (prefixReferenceModes b) t = 2*criticalHilbertThresholdCount b t := by
  unfold criticalModeCount criticalHilbertThresholdCount prefixReferenceModes
  simp only [lt_min_iff, ht, true_and]
  rw [← Finset.sum_boole, Fintype.sum_prod_type]
  simp [Finset.sum_boole, mul_comm]

private theorem criticalCrossRenyi_clip_one (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    criticalCrossRenyi α (min 1 s) = criticalCrossRenyi α s := by
  by_cases h : s ≤ 1
  · rw [min_eq_right h]
  have h₀ : 1-s^2 ≤ 0 := by nlinarith
  rw [min_eq_left (le_of_not_ge h),criticalCrossRenyi,criticalCrossRenyi,Real.sqrt_eq_zero_of_nonpos h₀]
  norm_num

/-- Each actual prefix with growing short side contributes the two
interface terms to the leading Rényi entropy. The other side can
grow independently of the short side. -/
theorem criticalPrefixCanonical_renyi_limit {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    (m n : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (hn : ∀ k, m k ≤ n k)
    (hmInf : Tendsto m atTop atTop)
    (hmLog : Tendsto (fun k => Real.log (m k : ℝ)/Real.log (k : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun k => (∑ i, criticalCrossRenyi α
      (criticalPhysicalCrossModes (Equiv.refl (Fin (m k+n k))) i))/Real.log (k : ℝ))
      atTop (𝓝 ((1+1/α)/12)) := by
  let b (k : ℕ) := m k/2
  let v (k : ℕ) := prefixReferenceModes (b k)
  let s (k : ℕ) := criticalPhysicalCrossModes (Equiv.refl (Fin (m k+n k)))
  let g (k : ℕ) := Real.log (k : ℝ)
  have hη : 0 < min α 1/2 := by have := lt_min hα zero_lt_one; positivity
  have hs (k i) : s k i ∈ Icc (0 : ℝ) 1 :=
    criticalPhysicalCrossModes_mem (by have := hm k; omega) _ i
  have hv (k i) : v k i ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (criticalHilbertEigenvalue_mem _ _).1,min_le_left _ _⟩
  have hg : ∀ᶠ k in atTop, 0 < g k := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hb : Tendsto b atTop atTop := (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)).comp hmInf
  have hnorm : Tendsto (fun k => Real.log (b k : ℝ)/g k) atTop (𝓝 1) := by
    have hh := (critical_log_half_nat_ratio.comp hmInf).mul hmLog
    simp only [mul_one] at hh
    apply hh.congr'
    refine Filter.Eventually.of_forall (fun k => ?_)
    have hl : Real.log (m k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < m k by have := hm k; omega))).ne'
    change (Real.log (b k : ℝ)/Real.log (m k : ℝ))*(Real.log (m k : ℝ)/g k) = _
    field_simp [hl]
  have vnorm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun k => criticalModeCount (v k) t/g k) atTop (𝓝 (2*criticalHilbertThresholdDensity t)) := by
    have hh := (((criticalHilbertThresholdCount_tendsto ht.1).comp hb).mul hnorm).const_mul 2
    simp only [mul_one] at hh
    apply hh.congr'
    filter_upwards [hb.eventually (eventually_ge_atTop (2 : ℕ))] with k hk
    have hl : Real.log (b k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < b k by omega))).ne'
    rw [show criticalModeCount (v k) t = _ from prefixReference_count _ ht.2]
    change 2*(((criticalHilbertThresholdCount (b k) t : ℝ)/Real.log (b k : ℝ))*
      (Real.log (b k : ℝ)/g k)) = _
    field_simp [hl]
  have snorm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun k => criticalModeCount (s k) t/g k) atTop (𝓝 (2*criticalHilbertThresholdDensity t)) := by
    simpa only [criticalModeCount,s,criticalPhysicalCrossModes_count _ ht.1.le] using
      criticalPrefixCross_count_limit m n hm hn hmInf hmLog ht.1
  have hlim (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun k => (criticalModeCount (s k) t-criticalModeCount (v k) t)/g k)
        atTop (𝓝 0) := by
    simpa only [sub_div,sub_self] using (snorm t ht).sub (vnorm t ht)
  obtain ⟨D,hD,hP⟩ := criticalPrefixCross_log_power_count hη
  obtain ⟨K,hK,hH⟩ := criticalHilbertCorner_log_power_count hη
  have hlNorm : Tendsto (fun k => Real.log (2*(m k : ℝ))/g k) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun k => Real.log 2/g k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hh := hsmall.add hmLog
    simp only [zero_add] at hh
    apply hh.congr'
    refine Filter.Eventually.of_forall (fun k => ?_)
    have hmk : (0 : ℝ) < m k := by exact_mod_cast (show 0 < m k by have := hm k; omega)
    change Real.log 2/g k+Real.log (m k : ℝ)/g k = Real.log (2*(m k : ℝ))/g k
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hmk.ne',add_div]
  have hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ t ∈ Ioo (0 : ℝ) 1,
      criticalModeCount (s k) t/g k+criticalModeCount (v k) t/g k ≤
        C*t^(-(min α 1/2)) := by
    refine ⟨2*(D+2*K), by positivity, ?_⟩
    filter_upwards [hg,hlNorm.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with k hgk hmk
    intro t ht
    have hp := hP (hm k) (hn k) ht.1 ht.2.le
    have hk : 0 < b k := by unfold b; have := hm k; omega
    have hmk' : (b k : ℝ) ≤ m k := by exact_mod_cast (show b k ≤ m k by unfold b; omega)
    have hh := hH hk ht.1 ht.2.le
    have hbk : (0 : ℝ) < b k := by exact_mod_cast hk
    have hlog := Real.log_le_log (show 0 < 2*(b k : ℝ) by positivity) (show
      2*(b k : ℝ) ≤ 2*(m k : ℝ) by linarith)
    have hp' : criticalModeCount (s k) t ≤ D*Real.log (2*(m k : ℝ))*t^(-(min α 1/2)) := by
      simpa only [criticalModeCount,s,criticalPhysicalCrossModes_count _ ht.1.le] using hp
    have hh' : criticalModeCount (v k) t ≤ (2*K)*Real.log (2*(m k : ℝ))*t^(-(min α 1/2)) := by
      rw [show criticalModeCount (v k) t = _ from prefixReference_count _ ht.2]
      have hu := hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog hK) (Real.rpow_nonneg ht.1.le _))
      unfold criticalHilbertThresholdCount
      linarith
    calc
      _ ≤ (D*Real.log (2*(m k : ℝ))*t^(-(min α 1/2)) +
          (2*K)*Real.log (2*(m k : ℝ))*t^(-(min α 1/2)))/g k := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (add_le_add hp' hh') hgk.le
      _ = ((D+2*K)*t^(-(min α 1/2)))*(Real.log (2*(m k : ℝ))/g k) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hmk.le (mul_nonneg (add_nonneg hD (mul_nonneg (by norm_num) hK)) (Real.rpow_nonneg ht.1.le _))).trans_eq (by ring)
  have hDiff := critical_mode_renyi_difference hα s v hs hv g hg hlim hdom
  have hV : Tendsto (fun k => (∑ i, criticalCrossRenyi α (v k i))/g k)
      atTop (𝓝 ((1+1/α)/12)) := by
    have hh := (((criticalHilbertRenyi_single_corner_limit hα hα₁).comp hb).mul hnorm).const_mul 2
    have he : (2 : ℝ)*(((1+1/α)/24)*1)=(1+1/α)/12 := by ring
    rw [he] at hh
    apply hh.congr'
    filter_upwards [hb.eventually (eventually_ge_atTop (2 : ℕ))] with k hk
    have hl : Real.log (b k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < b k by omega))).ne'
    change 2*((∑ i, criticalCrossRenyi α (criticalHilbertEigenvalue (b k) i))/Real.log (b k : ℝ) *
      (Real.log (b k : ℝ)/g k)) = _
    unfold v prefixReferenceModes
    simp only [criticalCrossRenyi_clip_one α (criticalHilbertEigenvalue_mem _ _).1,
      Fintype.sum_prod_type,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    field_simp [hl]
  have hf := hDiff.add hV
  simp only [zero_add] at hf
  apply hf.congr'
  refine Filter.Eventually.of_forall (fun k => ?_)
  change ((∑ i, criticalCrossRenyi α (s k i)) - ∑ i, criticalCrossRenyi α (v k i))/g k +
      (∑ i, criticalCrossRenyi α (v k i))/g k = (∑ i, criticalCrossRenyi α (s k i))/g k
  rw [sub_div,sub_add_cancel]

end CornerActualScan
end IsingInAField
