import IsingInAField.CriticalAlternatingTrialPairs
import Mathlib.Data.Matrix.Kronecker

open Matrix
open scoped Kronecker

namespace IsingInAField
namespace CornerActualScan

private noncomputable def amplify {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := A ⊗ₖ A.map (starRingEnd ℂ)

private theorem amplify_mul {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    amplify (A*B) = amplify A * amplify B := by
  unfold amplify
  rw [Matrix.map_mul,Matrix.mul_kronecker_mul]

private theorem amplify_adjoint {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    amplify Aᴴ = (amplify A)ᴴ := by
  ext x y
  simp [amplify,Matrix.kronecker_apply,Matrix.conjTranspose_apply,StarMul.star_mul,mul_comm]

private theorem amplify_scan {D : ℕ} (k : ℕ)
    (A : Fin k → Matrix (Fin D) (Fin D) ℂ) :
    amplify (scanMatrixProduct k A) = scanMatrixProduct k (fun i => amplify (A i)) := by
  induction k with
  | zero =>
    change amplify (1 : Matrix (Fin D) (Fin D) ℂ) = 1
    simp [amplify,Matrix.map_one,Matrix.one_kronecker_one]
  | succ k ih => rw [scanMatrixProduct,scanMatrixProduct,amplify_mul,ih]

private theorem trace_amplify {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.trace (amplify A) = Matrix.trace A * star (Matrix.trace A) := by
  rw [amplify,Matrix.trace_kronecker]
  congr 1
  unfold Matrix.trace
  simp [Matrix.diag_apply,star_sum]

private theorem trialE_mul_adjoint {D : ℕ} (A : Bool → Matrix (Fin D) (Fin D) ℂ) :
    criticalTrialE A * (criticalTrialE A)ᴴ =
      ∑ b : Bool × Bool, amplify (A b.1 * (A b.2)ᴴ) := by
  have hE : criticalTrialE A = ∑ b : Bool, amplify (A b) := by
    ext i j
    simp [criticalTrialE,amplify,Matrix.kronecker_apply]
  have hA : (∑ b : Bool, amplify (A b))ᴴ = ∑ b : Bool, (amplify (A b))ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply,star_sum]
  rw [hE,hA,Fintype.sum_prod_type]
  simp only [Finset.sum_mul,Finset.mul_sum,amplify_mul,amplify_adjoint]
  exact Finset.sum_comm

private def headTail {S : Type*} (n : ℕ) : (Fin (n+1) → S) ≃ S × (Fin n → S) where
  toFun x := (x 0, fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by funext i; exact Fin.cases (by simp) (fun i => by simp) i
  right_inv x := by cases x; simp

private theorem trialColumn_power_expand {D : ℕ} (k : ℕ)
    (B : Bool × Bool → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    (∑ b, B b)^k = ∑ p : Fin k → Bool × Bool, scanMatrixProduct k (fun i => B (p i)) := by
  induction k with
  | zero => simp [scanMatrixProduct,Fintype.sum_unique]
  | succ k ih =>
    rw [pow_succ',ih,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let f (p : (Bool × Bool) × (Fin k → Bool × Bool)) :=
      B p.1 * scanMatrixProduct k (fun i => B (p.2 i))
    change (∑ b, ∑ p, f (b,p)) = _
    rw [← Fintype.sum_prod_type f]
    apply Fintype.sum_equiv (headTail k).symm
    intro p
    simp [scanMatrixProduct, headTail, f]

/-- Exact j=0 case of the L220 moment identity on every even row,
with no normalization assumptions on A.  This is the squared norm of
the original alternating trace vector, not a Frobenius substitute. -/
theorem criticalAlternatingTrial_norm_eq_column_trace {D : ℕ}
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    (∑ a, criticalAlternatingTrial A k a * star (criticalAlternatingTrial A k a)) =
      Matrix.trace ((criticalTrialE A * (criticalTrialE A)ᴴ)^k) := by
  rw [trialE_mul_adjoint,trialColumn_power_expand,Matrix.trace_sum]
  apply Fintype.sum_equiv (criticalTrialPairWord k)
  intro a
  rw [criticalAlternatingTrial_eq_pairProduct,← amplify_scan,trace_amplify]

end CornerActualScan
end IsingInAField
