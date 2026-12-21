import IsingInAField.CriticalAlternatingTrialNorm
import IsingInAField.CornerLargestEigenvalue

open Matrix
open scoped ComplexOrder

namespace IsingInAField
namespace CornerActualScan

theorem criticalComplex_trace_power {B : Type*} [Fintype B] [DecidableEq B]
    (A : Matrix B B ℂ) (hA : A.IsHermitian) (k : ℕ) :
    Matrix.trace (A^(k+1)) = ∑ i, (hA.eigenvalues i : ℂ)^(k+1) := by
  let U : Matrix B B ℂ := hA.eigenvectorUnitary
  let d (i : B) : ℂ := hA.eigenvalues i
  have hU : Uᴴ*U=1 := by
    simpa only [U,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : A=U*diagonal d*Uᴴ := by
    simpa only [U,d,Matrix.star_eq_conjTranspose,Function.comp_apply] using hA.spectral_theorem
  have hp (n : ℕ) : A^(n+1)=U*diagonal (fun i => d i^(n+1))*Uᴴ := by
    induction n with
    | zero => simpa using hdiag
    | succ n ih =>
      rw [pow_succ,ih]
      conv_lhs => rw [hdiag]
      simp only [mul_assoc, ← mul_assoc Uᴴ U, hU, one_mul]
      rw [← mul_assoc (diagonal _) (diagonal d) Uᴴ, diagonal_mul_diagonal]
      rfl
  rw [hp,trace_mul_cycle,hU,one_mul,trace_diagonal]

/-- Euclidean largest singular value, via the largest eigenvalue of
the positive left Gram matrix. This is not the entrywise matrix norm. -/
noncomputable def criticalTrialE_singularNorm {D : ℕ} [NeZero D]
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  Real.sqrt (finiteRealMaximum
    (Matrix.posSemidef_self_mul_conjTranspose (criticalTrialE A)).isHermitian.eigenvalues)

/-- The second half of the L232–234 display. The original hypothesis
is exactly norm E_A = 1 in largest-singular-value normalization. -/
theorem criticalAlternatingTrial_normSq_bounds {D : ℕ} [NeZero D]
    (A : Bool → Matrix (Fin D) (Fin D) ℂ)
    (hA : criticalTrialE_singularNorm A = 1) (k : ℕ) :
    1 ≤ (∑ a, Complex.normSq (criticalAlternatingTrial A (k+1) a)) ∧
      (∑ a, Complex.normSq (criticalAlternatingTrial A (k+1) a)) ≤ (D : ℝ)^2 := by
  let G := criticalTrialE A * (criticalTrialE A)ᴴ
  let hG := Matrix.posSemidef_self_mul_conjTranspose (criticalTrialE A)
  let d := hG.isHermitian.eigenvalues
  have hd₀ (i) : 0 ≤ d i := hG.eigenvalues_nonneg i
  have hmax₀ : 0 ≤ finiteRealMaximum d :=
    (hd₀ (default,default)).trans (le_finiteRealMaximum d _)
  have hmax : finiteRealMaximum d = 1 := by
    change Real.sqrt (finiteRealMaximum d)=1 at hA
    nlinarith [Real.sq_sqrt hmax₀]
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hi' : d i=1 := hi.symm.trans hmax
  have hd₁ (i) : d i≤1 := (le_finiteRealMaximum d i).trans_eq hmax
  have he : (∑ a, Complex.normSq (criticalAlternatingTrial A (k+1) a)) =
      ∑ i, d i^(k+1) := by
    apply Complex.ofReal_injective
    push_cast
    rw [← criticalComplex_trace_power G hG.isHermitian]
    rw [← criticalAlternatingTrial_norm_eq_column_trace]
    apply Finset.sum_congr rfl
    intro a _
    exact (Complex.mul_conj _).symm
  rw [he]
  constructor
  · simpa [hi'] using Finset.single_le_sum (fun j _ => pow_nonneg (hd₀ j) (k+1)) (Finset.mem_univ i)
  · calc
      _ ≤ ∑ _ : Fin D × Fin D, (1 : ℝ) := Finset.sum_le_sum fun i _ => pow_le_one₀ (hd₀ i) (hd₁ i)
      _ = _ := by simp [pow_two]

end CornerActualScan
end IsingInAField
