import IsingInAField.CornerLargestEigenvalue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- The even-row trace root of a fixed nonnegative spectrum converges
to its largest singular value (square root of its largest Gram mode).
The zero-spectrum case is covered by the same finite sandwich. -/
theorem criticalFiniteGramTraceRoot_limit {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (d : B → ℝ) (hd : ∀ i, 0 ≤ d i) :
    Tendsto (fun n : ℕ => (∑ i, d i^(n+1))^(1/(2*((n+1 : ℕ) : ℝ))))
      atTop (𝓝 (Real.sqrt (finiteRealMaximum d))) := by
  let M := finiteRealMaximum d
  let N := (Fintype.card B : ℝ)
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hM : 0 ≤ M := (hd i).trans (le_finiteRealMaximum d i)
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos (α := B)
  have hs (n : ℕ) : M^(n+1) ≤ ∑ i, d i^(n+1) := by
    have he : M=d i := hi
    rw [he]
    exact Finset.single_le_sum (f := fun i => d i^(n+1))
      (fun i _ => pow_nonneg (hd i) _) (Finset.mem_univ i)
  have ht (n : ℕ) : (∑ i, d i^(n+1)) ≤ N*M^(n+1) := by
    calc
      _ ≤ ∑ _ : B, M^(n+1) := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (hd i) (le_finiteRealMaximum d i) _
      _ = _ := by simp [N, nsmul_eq_mul]
  let r (n : ℕ) : ℝ := 1/(2*((n+1 : ℕ) : ℝ))
  have hr (n : ℕ) : 0 ≤ r n := by dsimp [r]; positivity
  have hp (n : ℕ) : (M^(n+1))^(r n) = Real.sqrt M := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hM,Real.sqrt_eq_rpow]
    congr 1
    have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    unfold r
    field_simp <;> ring
  have h0 : Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id))
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    have he (n : ℕ) : (2:ℝ)⁻¹ * (((n+1 : ℕ) : ℝ))⁻¹ = r n := by
      unfold r
      have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
      field_simp <;> ring
    simpa only [he,mul_zero] using h0.const_mul (2 : ℝ)⁻¹
  have hupper : Tendsto (fun n : ℕ => N^(r n)*Real.sqrt M) atTop (𝓝 (Real.sqrt M)) := by
    have h := ((Real.continuous_exp.tendsto _).comp (hr₀.const_mul (Real.log N))).mul_const (Real.sqrt M)
    simpa only [Real.rpow_def_of_pos hN,mul_zero,Real.exp_zero,one_mul] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro n
    exact (hp n).symm.trans_le (Real.rpow_le_rpow (pow_nonneg hM _) (hs n) (hr n))
  · intro n
    have h := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (hd i) _) (ht n) (hr n)
    rwa [Real.mul_rpow hN.le (pow_nonneg hM _),hp] at h

end CornerActualScan
end IsingInAField
