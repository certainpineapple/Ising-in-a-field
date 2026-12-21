import IsingInAField.CriticalModeWeightedDifference
import IsingInAField.CriticalRenyiSmallMode
import IsingInAField.CriticalRenyiModeContinuity

open Set Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- Dividing the single-mode Rényi function by the weaker power
s^min(α,1) gives a continuous weight, including its zero endpoint. -/
theorem criticalCrossRenyi_weighted_continuous {α : ℝ} (hα : 0 < α) :
    let b := min α 1
    let f (s : ℝ) := criticalCrossRenyi α s/s^b
    ContinuousOn f (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, s^b*f s = criticalCrossRenyi α s := by
  dsimp only
  let b := min α 1
  let f (s : ℝ) := criticalCrossRenyi α s/s^b
  let D := |(1-α)⁻¹| *(1+α)
  have hb : 0 < b := lt_min hα zero_lt_one
  have hD : 0 ≤ D := by unfold D; positivity
  have hzero : f 0 = 0 := by unfold f; simp [criticalCrossRenyi_zero hα]
  change ContinuousOn f (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, s^b*f s = criticalCrossRenyi α s
  refine ⟨fun s hs => ?_,fun s hs => ?_⟩
  · by_cases h : s=0
    · subst s
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hCont : ContinuousAt (fun x : ℝ => D*x^b) 0 :=
        (continuous_const.mul (Real.continuous_rpow_const hb.le)).continuousAt
      have hP := Metric.continuousAt_iff.mp hCont ε hε
      obtain ⟨δ,hδ,hP⟩ := hP
      refine ⟨δ,hδ,?_⟩
      intro x hx hxd
      rw [hzero,Real.dist_eq,sub_zero]
      have hdom : |f x| ≤ D*x^b := by
        by_cases hx₀ : x=0
        · simp [hx₀,hzero,hD,Real.zero_rpow hb.ne']
        have hxP : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx₀)
        have hxB : 0 < x^b := Real.rpow_pos_of_pos hxP _
        unfold f
        rw [abs_div,abs_of_pos hxB,div_le_iff₀ hxB]
        have hh := criticalCrossRenyi_rpow_bound hα hx.1 hx.2
        change |criticalCrossRenyi α x| ≤ D*x^(2*b) at hh
        rw [two_mul,Real.rpow_add hxP,mul_assoc] at *
        simpa only [D,mul_assoc] using hh
      apply hdom.trans_lt
      have hnear := hP hxd
      rw [Real.dist_eq,Real.zero_rpow hb.ne',mul_zero,sub_zero,
        abs_of_nonneg (mul_nonneg hD (Real.rpow_nonneg hx.1 _))] at hnear
      exact hnear
    · exact (((criticalCrossRenyi_continuous hα).continuousAt.div
        ((Real.continuous_rpow_const hb.le).continuousAt)
        (Real.rpow_pos_of_pos (lt_of_le_of_ne hs.1 (Ne.symm h)) _).ne').continuousWithinAt)
  · by_cases h : s=0
    · simp [h,hzero,criticalCrossRenyi_zero hα]
    · unfold f
      exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos (lt_of_le_of_ne hs.1 (Ne.symm h)) _).ne'

/-- Under a common normalized count bound and pointwise agreement,
finite physical mode families have the same leading Rényi entropy. -/
theorem critical_mode_renyi_difference {α : ℝ} (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    (s : ∀ n, ι n → ℝ) (v : ∀ n, κ n → ℝ)
    (hs : ∀ n i, s n i ∈ Icc (0 : ℝ) 1) (hv : ∀ n i, v n i ∈ Icc (0 : ℝ) 1)
    (g : ℕ → ℝ) (hg : ∀ᶠ n in atTop, 0 < g n)
    (hlim : ∀ t ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n => (criticalModeCount (s n) t-criticalModeCount (v n) t)/g n)
        atTop (𝓝 0))
    (hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Ioo (0 : ℝ) 1,
      criticalModeCount (s n) t/g n + criticalModeCount (v n) t/g n ≤ C*t^(-(min α 1/2))) :
    Tendsto (fun n => ((∑ i, criticalCrossRenyi α (s n i)) -
        ∑ i, criticalCrossRenyi α (v n i))/g n) atTop (𝓝 0) := by
  let b := min α 1
  let a := b/2
  have hb : 0 < b := lt_min hα zero_lt_one
  have ha₀ : 0 ≤ a := by unfold a; positivity
  have hab : a < b := by unfold a; linarith
  obtain ⟨C,hC,hdom⟩ := hdom
  have habs : ∀ᶠ n in atTop, ∀ t ∈ Ioo (0 : ℝ) 1,
      |(criticalModeCount (s n) t-criticalModeCount (v n) t)/g n| ≤ C*t^(-a) := by
    filter_upwards [hg,hdom] with n hn h
    intro t ht
    rw [sub_div]
    have hS : 0 ≤ criticalModeCount (s n) t/g n := div_nonneg (Nat.cast_nonneg _) hn.le
    have hV : 0 ≤ criticalModeCount (v n) t/g n := div_nonneg (Nat.cast_nonneg _) hn.le
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hS,abs_of_nonneg hV]; exact h t ht)
  have hm (k : ℕ) : Tendsto
      (fun n => ((∑ i, (s n i)^(b+(k : ℝ))) - ∑ i, (v n i)^(b+(k : ℝ)))/g n)
      atTop (𝓝 0) :=
    critical_mode_moment_difference s v hs hv g hC ha₀
      (hab.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))) hlim habs
  let M := 2*(C*b/(b-a))+1
  have hM : 0 < M := by
    unfold M
    have hh := div_nonneg (mul_nonneg hC hb.le) (sub_pos.mpr hab).le
    linarith
  have hmass : ∀ᶠ n in atTop, ((∑ i, (s n i)^b)+(∑ i, (v n i)^b))/g n ≤ M := by
    filter_upwards [hg,hdom] with n hn h
    have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        criticalModeCount (s n) t ≤ (C*g n)*t^(-a) ∧ criticalModeCount (v n) t ≤ (C*g n)*t^(-a) := by
      have h' := h t ht
      rw [← add_div,div_le_iff₀ hn] at h'
      have he : C*t^(-a)*g n = C*g n*t^(-a) := by ring
      rw [he] at h'
      exact ⟨(le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h',
        (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h'⟩
    have hS := critical_mode_fractional_moment (s n) (fun i => (hs n i).1) (fun i => (hs n i).2)
      ha₀ hab (fun t ht => (hbound t ht).1)
    have hV := critical_mode_fractional_moment (v n) (fun i => (hv n i).1) (fun i => (hv n i).2)
      ha₀ hab (fun t ht => (hbound t ht).2)
    calc
      _ ≤ ((C*g n)*b/(b-a)+(C*g n)*b/(b-a))/g n :=
        div_le_div_of_nonneg_right (add_le_add hS hV) hn.le
      _ = 2*(C*b/(b-a)) := by
        field_simp [hn.ne', (sub_pos.mpr hab).ne'] <;> ring
      _ ≤ _ := by unfold M; linarith
  obtain ⟨hf,he⟩ := criticalCrossRenyi_weighted_continuous hα
  have h := critical_mode_weighted_test_difference s v hs hv g hg hb hM hmass hm hf
  have hS (n i) : (s n i)^b*(criticalCrossRenyi α (s n i)/(s n i)^b) = criticalCrossRenyi α (s n i) :=
    he _ (hs n i)
  have hV (n i) : (v n i)^b*(criticalCrossRenyi α (v n i)/(v n i)^b) = criticalCrossRenyi α (v n i) :=
    he _ (hv n i)
  change Tendsto (fun n => ((∑ i, (s n i)^b*(criticalCrossRenyi α (s n i)/(s n i)^b)) -
    ∑ i, (v n i)^b*(criticalCrossRenyi α (v n i)/(v n i)^b))/g n) atTop (𝓝 0) at h
  simp_rw [hS,hV] at h
  exact h

end CornerActualScan
end IsingInAField
