import IsingInAField.CriticalSingularCountComparison
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Matrix
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

set_option maxHeartbeats 1000000 in
theorem criticalSingularHigh_neg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (t : ℝ) :
    criticalSingularHigh (-A) t = criticalSingularHigh A t := by
  classical
  have hh : criticalRightGram (-A) = criticalRightGram A := by
    simp [criticalRightGram]
  ext i
  simp only [criticalSingularHigh_mem]
  let f (G : {G : Matrix κ κ ℝ // G.PosSemidef}) := Real.sqrt (G.property.isHermitian.eigenvalues i)
  have he : (⟨criticalRightGram (-A),criticalRightGram_posSemidef (-A)⟩ :
      {G : Matrix κ κ ℝ // G.PosSemidef}) =
      ⟨criticalRightGram A,criticalRightGram_posSemidef A⟩ := Subtype.ext hh
  change t < f ⟨criticalRightGram (-A),criticalRightGram_posSemidef (-A)⟩ ↔
    t < f ⟨criticalRightGram A,criticalRightGram_posSemidef A⟩
  rw [he]

/-- The actual threshold count in the presence of an additive remainder
sits between the two shifted reference counts up to the remainder count. -/
theorem criticalSingularHigh_shift_compare {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℝ) {t δ : ℝ} (hδ : 0 ≤ δ) (htδ : δ ≤ t) :
    (criticalSingularHigh B (t+δ)).card ≤
      (criticalSingularHigh A t).card + (criticalSingularHigh (A-B) δ).card ∧
    (criticalSingularHigh A t).card ≤
      (criticalSingularHigh B (t-δ)).card + (criticalSingularHigh (A-B) δ).card := by
  have he := criticalSingular_sum_count A (-(A-B)) (hδ.trans htδ) hδ
  rw [criticalSingularHigh_neg,show A + -(A-B) = B by abel] at he
  have hu := criticalSingular_sum_count B (A-B) (sub_nonneg.mpr htδ) hδ
  rw [sub_add_cancel,show B+(A-B)=A by abel] at hu
  exact ⟨he,hu⟩

/-- Uniformly bounded absolute-threshold counts of a matrix remainder
cannot change a continuous, logarithmically normalized count limit. -/
theorem criticalSingular_count_perturbation_limit {ι κ : ℕ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (A B : (n : ℕ) → Matrix (ι n) (κ n) ℝ) (D : ℝ → ℝ)
    (hB : ∀ t > 0, Tendsto (fun n : ℕ =>
      ((criticalSingularHigh (B n) t).card : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (D t)))
    (hR : ∀ δ > 0, ∃ K : ℕ, ∀ n, (criticalSingularHigh (A n-B n) δ).card ≤ K)
    {t : ℝ} (ht : 0 < t) (hc : ContinuousAt D t) :
    Tendsto (fun n : ℕ => ((criticalSingularHigh (A n) t).card : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 (D t)) := by
  let a (n : ℕ) := ((criticalSingularHigh (A n) t).card : ℝ) / Real.log (n : ℝ)
  let b (s : ℝ) (n : ℕ) := ((criticalSingularHigh (B n) s).card : ℝ) / Real.log (n : ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d,hd,hD⟩ := Metric.continuousAt_iff.mp hc (ε/4) (by positivity)
  let δ := min (d/2) (t/2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have htδ : δ < t := (min_le_right _ _).trans_lt (by linarith)
  have hdδ : δ < d := (min_le_left _ _).trans_lt (by linarith)
  have hD' (s : ℝ) (hs : |s-t| = δ) : |D s-D t| < ε/4 :=
    (by simpa only [Real.dist_eq] using hD (show dist s t < d by rw [Real.dist_eq,hs]; exact hdδ))
  have h₁ := hD' (t+δ) (by rw [show t+δ-t=δ by ring,abs_of_pos hδ])
  have h₂ := hD' (t-δ) (by rw [show t-δ-t= -δ by ring,abs_neg,abs_of_pos hδ])
  obtain ⟨K,hK⟩ := hR δ hδ
  have hsmall : Tendsto (fun n : ℕ => (K : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Metric.tendsto_nhds.mp (hB (t+δ) (by positivity)) (ε/4) (by positivity),
    Metric.tendsto_nhds.mp (hB (t-δ) (sub_pos.mpr htδ)) (ε/4) (by positivity),
    hsmall.eventually (gt_mem_nhds (by positivity : 0 < ε/4)),
    eventually_ge_atTop (2 : ℕ)] with n hn₁ hn₂ herr hn
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have ⟨hl₁,hl₂⟩ := criticalSingularHigh_shift_compare (A n) (B n) hδ.le htδ.le
  have h₃ : b (t+δ) n ≤ a n + (K : ℝ)/Real.log (n : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl₁.trans (Nat.add_le_add_left (hK n) _)) hl.le
  have h₄ : a n ≤ b (t-δ) n + (K : ℝ)/Real.log (n : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl₂.trans (Nat.add_le_add_left (hK n) _)) hl.le
  change dist (b (t+δ) n) (D (t+δ)) < ε/4 at hn₁
  change dist (b (t-δ) n) (D (t-δ)) < ε/4 at hn₂
  change dist (a n) (D t) < ε
  rw [Real.dist_eq,abs_lt] at hn₁ hn₂ ⊢
  rw [abs_lt] at h₁ h₂
  exact ⟨by linarith [hn₁.1,h₁.1],by linarith [hn₂.2,h₂.2]⟩

end CornerActualScan
end IsingInAField
