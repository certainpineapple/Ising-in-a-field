import IsingInAField.CriticalPhysicalColumnGrowth

open Matrix
open scoped ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- A fixed positive column Gram moment is bounded below by its
largest singular mode raised to the entire even row length. -/
theorem criticalGramPower_trace_lower {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (C : Matrix B B ℂ) (k : ℕ) :
    (criticalLargestSingular C)^(2*(k+1)) ≤ (Matrix.trace ((C*Cᴴ)^(k+1))).re := by
  let p := Matrix.posSemidef_self_mul_conjTranspose C
  let d := p.isHermitian.eigenvalues
  let μ := finiteRealMaximum d
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have he : μ=d i := hi
  have hμ : 0 ≤ μ := he.symm ▸ p.eigenvalues_nonneg i
  have h : μ^(k+1) ≤ ∑ i, d i^(k+1) := by
    rw [he]
    exact Finset.single_le_sum (f := fun i => d i^(k+1))
      (fun i _ => pow_nonneg (p.eigenvalues_nonneg i) _) (Finset.mem_univ i)
  unfold criticalLargestSingular
  change (Real.sqrt μ)^(2*(k+1)) ≤ _
  rw [pow_mul, Real.sq_sqrt hμ, criticalComplex_trace_power _ p.isHermitian]
  have hc : (∑ i, (d i : ℂ)^(k+1)) = (((∑ i, d i^(k+1)) : ℝ) : ℂ) := by push_cast; rfl
  change _ ≤ (∑ i, (d i : ℂ)^(k+1)).re
  rwa [hc, Complex.ofReal_re]

/-- The F^(Lj) moment input to the overlap bound, specialized to the
actual normalized pair and the actual transfer at q. At an optimizing
pair the Euclidean singular norm of B_A equals F_D. -/
theorem criticalAlternatingTrialMoment_geometric_lower {D : ℕ} [NeZero D]
    (q : ℝ) (hq₀ : 0≤q) (hq : q^2≤1)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (hA : criticalTrialE_singularNorm A=1)
    (j k : ℕ) :
    ((criticalLargestSingular (criticalTrialB q A))^(2*(k+1)))^j ≤
      (∑ a, star (criticalAlternatingTrial A (k+1) a) *
        ((((criticalPeriodicTransfer (2*(k+1)) q).map Complex.ofRealHom)^j).mulVec
          (criticalAlternatingTrial A (k+1))) a).re := by
  rw [criticalAlternatingTrial_transferMoment_trace q hq A j k]
  have h := criticalTrialColumn_singularNorm_geometric q hq₀ hq A hA j
  rw [← pow_mul,mul_comm (2*(k+1)) j,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (Real.sqrt_nonneg _) _) h _).trans
    (criticalGramPower_trace_lower _ k)

end CornerActualScan
end IsingInAField
