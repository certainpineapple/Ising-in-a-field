import IsingInAField.CriticalTrialMomentManuscript
import IsingInAField.CriticalPhysicalTrialLogConvex
import IsingInAField.CriticalFiniteTraceRoot
import IsingInAField.CriticalMomentRootLimit
import Mathlib.LinearAlgebra.Matrix.Reindex

open Matrix Filter
open scoped ComplexOrder Topology

namespace IsingInAField
namespace CornerActualScan

/-- Largest Euclidean singular value, expressed by the largest
eigenvalue of the positive left Gram matrix. -/
noncomputable def criticalLargestSingular {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (C : Matrix B B ℂ) : ℝ :=
  Real.sqrt (finiteRealMaximum (Matrix.posSemidef_self_mul_conjTranspose C).isHermitian.eigenvalues)

theorem criticalGramPower_traceRpow_limit {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (C : Matrix B B ℂ) :
    Tendsto (fun n : ℕ => ((Matrix.trace ((C*Cᴴ)^(n+1))).re)^(1/(2*((n+1 : ℕ) : ℝ))))
      atTop (𝓝 (criticalLargestSingular C)) := by
  let hd := Matrix.posSemidef_self_mul_conjTranspose C
  have h := criticalFiniteGramTraceRoot_limit hd.isHermitian.eigenvalues hd.eigenvalues_nonneg
  apply h.congr
  intro n
  rw [criticalComplex_trace_power _ hd.isHermitian]
  have he : (∑ i, (hd.isHermitian.eigenvalues i : ℂ)^(n+1)) =
      (((∑ i, hd.isHermitian.eigenvalues i^(n+1)) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [he,Complex.ofReal_re]

private theorem criticalGramPower_trace_nonneg {B : Type*} [Fintype B] [DecidableEq B]
    (C : Matrix B B ℂ) (n : ℕ) : 0 ≤ (Matrix.trace ((C*Cᴴ)^(n+1))).re := by
  let hd := Matrix.posSemidef_self_mul_conjTranspose C
  rw [criticalComplex_trace_power _ hd.isHermitian]
  have he : (∑ i, (hd.isHermitian.eigenvalues i : ℂ)^(n+1)) =
      (((∑ i, hd.isHermitian.eigenvalues i^(n+1)) : ℝ) : ℂ) := by push_cast; rfl
  rw [he,Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hd.eigenvalues_nonneg i) _

private theorem criticalLargestSingular_reindex {B B' : Type*}
    [Fintype B] [Fintype B'] [DecidableEq B] [DecidableEq B'] [Nonempty B] [Nonempty B']
    (e : B ≃ B') (C : Matrix B B ℂ) :
    criticalLargestSingular (Matrix.reindex e e C) = criticalLargestSingular C := by
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  have hstar (M : Matrix B B ℂ) : (R M)ᴴ = R Mᴴ := by ext a b; rfl
  have htr (M : Matrix B B ℂ) : (R M).trace = M.trace := by
    unfold Matrix.trace
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  apply tendsto_nhds_unique (criticalGramPower_traceRpow_limit (R C))
  apply (criticalGramPower_traceRpow_limit C).congr
  intro n
  change _ = (Matrix.trace (((R C)*(R C)ᴴ)^(n+1))).re ^ _
  rw [hstar,← map_mul,← map_pow,htr]

private theorem criticalTrialColumn_zero_norm {D : ℕ} [NeZero D]
    (q : ℝ) (hq : q^2≤1) (A : Bool → Matrix (Fin D) (Fin D) ℂ) :
    criticalLargestSingular (criticalTrialColumn q A 0) = criticalTrialE_singularNorm A := by
  let E := criticalTrialE A
  apply tendsto_nhds_unique (criticalGramPower_traceRpow_limit (criticalTrialColumn q A 0))
  apply (criticalGramPower_traceRpow_limit E).congr
  intro n
  rw [← criticalAlternatingTrial_norm_eq_column_trace]
  have h := criticalAlternatingTrial_transferMoment_trace q hq A 0 n
  simp only [pow_zero,one_mulVec] at h
  simpa [mul_comm] using congrArg
    (fun z : ℂ => z.re^(1/(2*((n+1 : ℕ) : ℝ)))) h

private theorem criticalTrialColumn_one_norm {D : ℕ} [NeZero D]
    (q : ℝ) (A : Bool → Matrix (Fin D) (Fin D) ℂ) :
    criticalLargestSingular (criticalTrialColumn q A 1) =
      criticalLargestSingular (criticalTrialB q A) := by
  let e : (Bits 1 × (Fin D × Fin D)) ≃ (Bool × (Fin D × Fin D)) :=
    (Equiv.funUnique (Fin 1) Bool).prodCongr (Equiv.refl _)
  have he : criticalTrialColumn q A 1 = Matrix.reindex e.symm e.symm (criticalTrialB q A) := by
    ext x y
    exact criticalTrialColumn_one q A x y
  rw [he,criticalLargestSingular_reindex]

/-- The column norm grows at least geometrically with the trial-pair
value.  At a normalized optimizing pair the base equals F_D. -/
theorem criticalTrialColumn_singularNorm_geometric {D : ℕ} [NeZero D]
    (q : ℝ) (hq₀ : 0≤q) (hq : q^2≤1)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ)
    (hA : criticalTrialE_singularNorm A = 1) (j : ℕ) :
    (criticalLargestSingular (criticalTrialB q A))^j ≤
      criticalLargestSingular (criticalTrialColumn q A j) := by
  let M (n j : ℕ) :=
    (∑ a, star (criticalAlternatingTrial A (n+1) a) *
      ((((criticalPeriodicTransfer (2*(n+1)) q).map Complex.ofRealHom)^j).mulVec
          (criticalAlternatingTrial A (n+1))) a).re
  let r (n : ℕ) := (1 : ℝ)/(2*((n+1 : ℕ) : ℝ))
  let x (j : ℕ) := criticalLargestSingular (criticalTrialColumn q A j)
  have he (n j : ℕ) :
      M n j = (Matrix.trace ((criticalTrialColumn q A j*(criticalTrialColumn q A j)ᴴ)^(n+1))).re :=
    congrArg Complex.re (criticalAlternatingTrial_transferMoment_trace q hq A j n)
  have hM (n j : ℕ) : 0 ≤ M n j := by
    rw [he]
    exact criticalGramPower_trace_nonneg _ n
  have hr (n : ℕ) : 0 ≤ r n := by dsimp [r]; positivity
  have hc (n j : ℕ) : (M n (j+1))^2 ≤ M n j*M n (j+2) :=
    criticalAlternatingTrialMoment_logConvex q hq₀ A n j
  have hx (j : ℕ) : Tendsto (fun n => (M n j)^(r n)) atTop (𝓝 (x j)) := by
    apply (criticalGramPower_traceRpow_limit (criticalTrialColumn q A j)).congr
    intro n
    rw [he]
  have hx₀ : x 0=1 := (criticalTrialColumn_zero_norm q hq A).trans hA
  have hxn (j : ℕ) : 0 ≤ x j := Real.sqrt_nonneg _
  have hxc := criticalLogConvex_root_limit M r x
    (Eventually.of_forall hM) (Eventually.of_forall hr) (Eventually.of_forall hc) hx
  have h := criticalLogConvex_geometric_lower_nonneg x hx₀ hxn hxc j
  dsimp [x] at h
  rwa [criticalTrialColumn_one_norm] at h

end CornerActualScan
end IsingInAField
