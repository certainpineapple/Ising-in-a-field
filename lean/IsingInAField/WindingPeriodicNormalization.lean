import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import IsingInAField.WindingTracePressure

namespace IsingInAField

open Matrix

/-- Scaling each row factor by the same constant scales the periodic trace by
that constant to the number of rows. -/
theorem winding_scaledTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (s : ℝ) (l : ℕ) :
    trace ((s • M)^l) = s^l * trace (M^l) := by
  rw [smul_pow, trace_smul]
  rfl

/-- Rectangular periodic pressure for a reduced cyclic row weight and a common
per-site reference term. -/
noncomputable def windingPeriodicPressure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (w l : ℕ) (reference : ℝ) : ℝ :=
  reference + Real.log (trace (M^l)) / (w*l : ℕ)

theorem windingPeriodicPressure_eq_tracePressure
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (w l t : ℕ) (reference : ℝ)
    (ht : trace (((128 : ℝ)^w • M)^l) = (t : ℝ)) :
    windingPeriodicPressure M w l reference = windingTracePressure w l t reference := by
  rw [winding_scaledTrace, ← pow_mul] at ht
  unfold windingPeriodicPressure windingTracePressure
  rw [← ht, mul_div_cancel_left₀ _ (by positivity : (128 : ℝ)^(w*l) ≠ 0)]

/-- Scaling a row with the three bond and spin counts used at the obstruction
parameters q = 1/2 and X = 31/32 gives an integer. -/
theorem winding_scaledWeight (w vertical horizontal minus : ℕ)
    (hcost : vertical + horizontal + 5*minus ≤ 7*w) :
    (128 : ℝ)^w * (1/2)^vertical * (1/2)^horizontal * (31/32)^minus =
      (31 : ℝ)^minus * (2 : ℝ)^(7*w-vertical-horizontal-5*minus) := by
  have h128 : (128 : ℝ) = 2^7 := by norm_num
  have h32 : (32 : ℝ) = 2^5 := by norm_num
  rw [h128, h32, ← pow_mul, div_pow, div_pow, div_pow, one_pow, one_pow, ← pow_mul]
  have hexp : (7*w-vertical-horizontal-5*minus) + (vertical + horizontal + 5*minus) = 7*w := by omega
  field_simp
  rw [mul_assoc, ← pow_add, ← pow_add, ← pow_add, hexp]
  ring

end IsingInAField
