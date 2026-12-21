import IsingInAField.CriticalPrefixPartialTrace
import IsingInAField.CriticalFermionicReorder
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.Order

open Matrix
open scoped BigOperators ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- The coefficient matrix of the reordered vector, with rows on the
prefix side and columns on the complementary side. -/
noncomputable def criticalCutCoefficients (m n : ℕ) (w : Bits (m+n) → ℂ) :
    Matrix (Bits m) (Bits n) ℂ := Matrix.of fun a b => w (Fin.append a b)

/-- Reduced density matrix on one side of the actual fermionic cut. -/
noncomputable def criticalReducedDensity {m n : ℕ} (σ : Equiv.Perm (Fin (m+n)))
    (w : Bits (m+n) → ℂ) : Matrix (Bits m) (Bits m) ℂ :=
  let C := criticalCutCoefficients m n ((criticalFermionicReorder σ).mulVec w)
  C*C.conjTranspose

private theorem critical_reordered_outer {L : ℕ}
    (A : Matrix (Bits L) (Bits L) ℂ) (v : Bits L → ℂ) :
    A * vecMulVec v (fun j => star (v j)) * A.conjTranspose =
      vecMulVec (A.mulVec v) (fun j => star (A.mulVec v j)) := by
  have h : A * vecMulVec v (fun j => star (v j)) =
      vecMulVec (A.mulVec v) (fun j => star (v j)) := by
    ext a b
    simp only [Matrix.mul_apply,Matrix.vecMulVec_apply,Matrix.mulVec,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h]
  ext a b
  simp only [Matrix.mul_apply,Matrix.vecMulVec_apply,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,
    star_sum,StarMul.star_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_assoc _ _ _

/-- Taking the partial trace of the reordered physical pure-state
projector gives exactly the Gram matrix of its cut coefficients. -/
theorem criticalReducedDensity_eq_partialTrace {m n : ℕ} (σ : Equiv.Perm (Fin (m+n)))
    (w : Bits (m+n) → ℂ) :
    criticalReducedDensity (m := m) (n := n) σ w =
      criticalPartialTraceRight (criticalPrefixReindex m n
        (criticalFermionicReorder σ * vecMulVec w (fun j => star (w j)) *
          (criticalFermionicReorder σ).conjTranspose)) := by
  rw [critical_reordered_outer]
  ext a b
  simp only [criticalReducedDensity,Matrix.mul_apply,criticalCutCoefficients,Matrix.of_apply,
    Matrix.conjTranspose_apply,criticalPartialTraceRight,Matrix.vecMulVec_apply]
  rfl

theorem criticalReducedDensity_posSemidef {m n : ℕ} (σ : Equiv.Perm (Fin (m+n)))
    (w : Bits (m+n) → ℂ) : (criticalReducedDensity (m := m) (n := n) σ w).PosSemidef := by
  exact Matrix.posSemidef_self_mul_conjTranspose _

end CornerActualScan
end IsingInAField
