import IsingInAField.CriticalEqualArcCountDomination
import IsingInAField.CriticalEqualArcCountLimit
import IsingInAField.CriticalPrefixCanonicalRenyiLimit

open Filter Set Matrix
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

private noncomputable def equalArcReferenceModes (m b : ℕ) (i : Fin (2*m) × Fin b) : ℝ :=
  min 1 (criticalHilbertEigenvalue b i.2)

private theorem equalArcReference_count (m b : ℕ) {t : ℝ} (ht : t < 1) :
    criticalModeCount (equalArcReferenceModes m b) t = (2*(m : ℝ))*criticalHilbertThresholdCount b t := by
  unfold criticalModeCount criticalHilbertThresholdCount equalArcReferenceModes
  simp only [lt_min_iff, ht, true_and]
  rw [← Finset.sum_boole, Fintype.sum_prod_type]
  simp [Finset.sum_boole, mul_comm, Nat.cast_mul]

private theorem equalArc_renyi_clip_one (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    criticalCrossRenyi α (min 1 s) = criticalCrossRenyi α s := by
  by_cases h : s ≤ 1
  · rw [min_eq_right h]
  have h₀ : 1-s^2 ≤ 0 := by nlinarith
  rw [min_eq_left (le_of_not_ge h),criticalCrossRenyi,criticalCrossRenyi,Real.sqrt_eq_zero_of_nonpos h₀]
  norm_num

/-- Left singular modes of the exact physical crossing matrix for the
alternating cut, in its fermionic ordering with selected arcs first. -/
noncomputable def criticalEqualArcPhysicalModes (m n : ℕ) : Fin (m*n) → ℝ :=
  criticalPhysicalCrossModes (criticalEqualArcOldOrder m n).symm

theorem criticalEqualArcPhysicalModes_count (m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    criticalModeCount (criticalEqualArcPhysicalModes m n) t =
      ((criticalSingularHigh (criticalEqualArcCross m n) t).card : ℝ) := by
  unfold criticalModeCount criticalEqualArcPhysicalModes
  rw [criticalPhysicalCrossModes_count _ ht]
  let p : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  have he : criticalEqualArcCross m n =
      Matrix.reindex p.symm p.symm (criticalReorderedPhaseCross (criticalEqualArcOldOrder m n).symm) := by
    ext i j
    rfl
  rw [he,criticalSingularHigh_reindex _ _ _ ht]

/-- The alternating physical singular-mode Rényi sum gives one
interface contribution per corner, normalized by log n. -/
theorem criticalEqualArcCanonical_renyi_limit {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1)
    (m : ℕ) :
    Tendsto (fun n : ℕ => (∑ i, criticalCrossRenyi α
      (criticalEqualArcPhysicalModes m n i))/Real.log (n : ℝ))
      atTop (𝓝 ((m : ℝ)*((1+1/α)/12))) := by
  let b (n : ℕ) := n/2
  let v (n : ℕ) := equalArcReferenceModes m (b n)
  let s (n : ℕ) := criticalEqualArcPhysicalModes m n
  let g (n : ℕ) := Real.log (n : ℝ)
  have hη : 0 < min α 1/2 := by have := lt_min hα zero_lt_one; positivity
  have hs (n i) : s n i ∈ Icc (0 : ℝ) 1 :=
    criticalPhysicalCrossModes_mem (by have := i.isLt; omega) _ i
  have hv (n i) : v n i ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (criticalHilbertEigenvalue_mem _ _).1,min_le_left _ _⟩
  have hg : ∀ᶠ n in atTop, 0 < g n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hb : Tendsto b atTop atTop := Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)
  have hnorm : Tendsto (fun n => Real.log (b n : ℝ)/g n) atTop (𝓝 1) := critical_log_half_nat_ratio
  have vnorm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun n => criticalModeCount (v n) t/g n)
        atTop (𝓝 ((2*(m : ℝ))*criticalHilbertThresholdDensity t)) := by
    have hh := (((criticalHilbertThresholdCount_tendsto ht.1).comp hb).mul hnorm).const_mul (2*(m : ℝ))
    simp only [mul_one] at hh
    apply hh.congr'
    filter_upwards [hb.eventually (eventually_ge_atTop (2 : ℕ))] with n hn
    have hl : Real.log (b n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < b n by omega))).ne'
    rw [show criticalModeCount (v n) t = _ from equalArcReference_count m _ ht.2]
    change (2*(m : ℝ))*(((criticalHilbertThresholdCount (b n) t : ℝ)/Real.log (b n : ℝ))*
      (Real.log (b n : ℝ)/g n)) = _
    field_simp [hl]
  have snorm (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun n => criticalModeCount (s n) t/g n)
        atTop (𝓝 ((2*(m : ℝ))*criticalHilbertThresholdDensity t)) := by
    simpa only [s,criticalEqualArcPhysicalModes_count _ _ ht.1.le] using
      criticalEqualArcCross_count_limit m ht.1
  have hlim (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun n => (criticalModeCount (s n) t-criticalModeCount (v n) t)/g n)
        atTop (𝓝 0) := by
    simpa only [sub_div,sub_self] using (snorm t ht).sub (vnorm t ht)
  obtain ⟨D,hD,hP⟩ := criticalEqualArcCross_log_power_count hη m
  obtain ⟨K,hK,hH⟩ := criticalHilbertCorner_log_power_count hη
  have hlNorm : Tendsto (fun n : ℕ => Real.log (2*(n : ℝ))/g n) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun n => Real.log 2/g n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hh := hsmall.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    simp only [zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnk : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
    change Real.log 2/g n+1 = Real.log (2*(n : ℝ))/g n
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnk.ne',add_div,show Real.log (n : ℝ)/g n=1 by
      unfold g; exact div_self hlog]
  have hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioo (0 : ℝ) 1,
      criticalModeCount (s n) t/g n+criticalModeCount (v n) t/g n ≤
        C*t^(-(min α 1/2)) := by
    refine ⟨2*(D+(2*(m : ℝ))*K), by positivity, ?_⟩
    filter_upwards [hg,hlNorm.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      eventually_ge_atTop (2 : ℕ)] with n hgn hnorm hn
    intro t ht
    have hp := hP hn ht.1 ht.2.le
    have hk : 0 < b n := by unfold b; omega
    have hbn : (b n : ℝ) ≤ n := by exact_mod_cast (show b n ≤ n by unfold b; omega)
    have hh := hH hk ht.1 ht.2.le
    have hbR : (0 : ℝ) < b n := by exact_mod_cast hk
    have hlog := Real.log_le_log (show 0 < 2*(b n : ℝ) by positivity) (show
      2*(b n : ℝ) ≤ 2*(n : ℝ) by linarith)
    have hp' : criticalModeCount (s n) t ≤ D*Real.log (2*(n : ℝ))*t^(-(min α 1/2)) := by
      simpa only [s,criticalEqualArcPhysicalModes_count _ _ ht.1.le] using hp
    have hh' : criticalModeCount (v n) t ≤ ((2*(m : ℝ))*K)*Real.log (2*(n : ℝ))*t^(-(min α 1/2)) := by
      rw [show criticalModeCount (v n) t = _ from equalArcReference_count m _ ht.2]
      have hu := hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog hK) (Real.rpow_nonneg ht.1.le _))
      unfold criticalHilbertThresholdCount
      have hu' := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2*m)
      convert hu' using 1 <;> ring
    calc
      _ ≤ (D*Real.log (2*(n : ℝ))*t^(-(min α 1/2)) +
          ((2*(m : ℝ))*K)*Real.log (2*(n : ℝ))*t^(-(min α 1/2)))/g n := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (add_le_add hp' hh') hgn.le
      _ = ((D+(2*(m : ℝ))*K)*t^(-(min α 1/2)))*(Real.log (2*(n : ℝ))/g n) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hnorm.le (mul_nonneg
        (add_nonneg hD (mul_nonneg (by positivity) hK)) (Real.rpow_nonneg ht.1.le _))).trans_eq (by ring)
  have hDiff := critical_mode_renyi_difference hα s v hs hv g hg hlim hdom
  have hV : Tendsto (fun n => (∑ i, criticalCrossRenyi α (v n i))/g n)
      atTop (𝓝 ((m : ℝ)*((1+1/α)/12))) := by
    have hh := (((criticalHilbertRenyi_single_corner_limit hα hα₁).comp hb).mul hnorm).const_mul (2*(m : ℝ))
    have he : (2*(m : ℝ))*(((1+1/α)/24)*1)=(m : ℝ)*((1+1/α)/12) := by ring
    rw [he] at hh
    apply hh.congr'
    filter_upwards [hb.eventually (eventually_ge_atTop (2 : ℕ))] with n hn
    have hl : Real.log (b n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < b n by omega))).ne'
    change (2*(m : ℝ))*((∑ i, criticalCrossRenyi α (criticalHilbertEigenvalue (b n) i))/Real.log (b n : ℝ) *
      (Real.log (b n : ℝ)/g n)) = _
    unfold v equalArcReferenceModes
    simp only [equalArc_renyi_clip_one α (criticalHilbertEigenvalue_mem _ _).1,
      Fintype.sum_prod_type,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_mul]
    field_simp [hl]
  have hf := hDiff.add hV
  simp only [zero_add] at hf
  apply hf.congr'
  refine Filter.Eventually.of_forall (fun n => ?_)
  change ((∑ i, criticalCrossRenyi α (s n i)) - ∑ i, criticalCrossRenyi α (v n i))/g n +
      (∑ i, criticalCrossRenyi α (v n i))/g n = (∑ i, criticalCrossRenyi α (s n i))/g n
  rw [sub_div,sub_add_cancel]

end CornerActualScan
end IsingInAField
