import IsingInAField.CriticalMajoranaTrace
import Mathlib.Data.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex

open Matrix
open scoped BigOperators Kronecker

namespace IsingInAField
namespace CornerActualScan

private def criticalZEntry (a b : Bool) : ℂ :=
  if a = b then (chainSpin a : ℂ) else 0

private def criticalMajoranaSiteEntry (y a b : Bool) : ℂ :=
  if a = b then 0 else if y then (if b then -Complex.I else Complex.I) else 1

theorem criticalMajorana_entries {L : ℕ} (j : Fin L) (y : Bool) (a b : Bits L) :
    criticalMajorana (j,y) a b =
      ∏ i : Fin L, if i < j then criticalZEntry (a i) (b i) else if i = j then
        criticalMajoranaSiteEntry y (a i) (b i) else if a i = b i then 1 else 0 := by
  change (∏ i : Fin L, (if i < j then diagonal (fun s : Bool => (chainSpin s : ℂ))
    else if i = j then Matrix.of (criticalMajoranaSiteEntry y) else 1) (a i) (b i)) = _
  apply Finset.prod_congr rfl
  intro i _
  by_cases h₁ : i < j
  · simp [h₁,criticalZEntry,Matrix.diagonal_apply]
  · by_cases h₂ : i = j <;> simp [h₁,h₂,Matrix.one_apply]

private theorem criticalSpinParity_entries {L : ℕ} (a b : Bits L) :
    criticalSpinParity L a b = ∏ i : Fin L, criticalZEntry (a i) (b i) := by
  rfl

/-- The ordinary tensor-product identification for a prefix of the spin row. -/
noncomputable def criticalPrefixReindex (m n : ℕ) :
    Matrix (Bits (m+n)) (Bits (m+n)) ℂ ≃ₐ[ℂ]
      Matrix (Bits m × Bits n) (Bits m × Bits n) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (Fin.appendEquiv m n).symm

private theorem criticalPrefixReindex_apply (m n : ℕ)
    (A : Matrix (Bits (m+n)) (Bits (m+n)) ℂ) (a b : Bits m × Bits n) :
    criticalPrefixReindex m n A a b = A (Fin.append a.1 a.2) (Fin.append b.1 b.2) := rfl

private theorem criticalBit_delta_prod {n : ℕ} (a b : Bits n) :
    (∏ i, (if a i = b i then 1 else 0 : ℂ)) =
      (1 : Matrix (Bits n) (Bits n) ℂ) a b := by
  classical
  by_cases h : a = b
  · subst b
    simp
  · obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := not_forall.mp (fun he => h (funext he))
    rw [Matrix.one_apply,if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem criticalPrefixReindex_majorana_left {m n : ℕ} (j : Fin m) (y : Bool) :
    criticalPrefixReindex m n (criticalMajorana (Fin.castAdd n j,y)) =
      criticalMajorana (j,y) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ) := by
  ext a b
  rw [criticalPrefixReindex_apply,Matrix.kronecker_apply,criticalMajorana_entries,
    criticalMajorana_entries,Fin.prod_univ_add,← criticalBit_delta_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hh : Fin.castAdd n i < Fin.castAdd n j ↔ i < j := Iff.rfl
    simp [hh]
  · apply Finset.prod_congr rfl
    intro i _
    have h₁ : ¬ Fin.natAdd m i < Fin.castAdd n j := by
      change ¬ m+i.val < j.val
      omega
    have h₂ : Fin.natAdd m i ≠ Fin.castAdd n j := by
      intro h
      have hh := congrArg Fin.val h
      change m+i.val = j.val at hh
      omega
    simp [h₁,h₂]

theorem criticalPrefixReindex_majorana_right {m n : ℕ} (j : Fin n) (y : Bool) :
    criticalPrefixReindex m n (criticalMajorana (Fin.natAdd m j,y)) =
      criticalSpinParity m ⊗ₖ criticalMajorana (j,y) := by
  ext a b
  rw [criticalPrefixReindex_apply,Matrix.kronecker_apply,criticalMajorana_entries,
    criticalMajorana_entries,criticalSpinParity_entries,Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hh : Fin.castAdd n i < Fin.natAdd m j := by
      change i.val < m+j.val
      omega
    simp [hh]
  · apply Finset.prod_congr rfl
    intro i _
    simp

/-- Trace over the suffix tensor factor of the given prefix bipartition. -/
noncomputable def criticalPartialTraceRight {m n : ℕ}
    (A : Matrix (Bits m × Bits n) (Bits m × Bits n) ℂ) : Matrix (Bits m) (Bits m) ℂ :=
  Matrix.of fun a b => ∑ c : Bits n, A (a,c) (b,c)

theorem criticalPartialTraceRight_kronecker {m n : ℕ} (A : Matrix (Bits m) (Bits m) ℂ)
    (B : Matrix (Bits n) (Bits n) ℂ) :
    criticalPartialTraceRight (A ⊗ₖ B) = trace B • A := by
  ext a b
  simp [criticalPartialTraceRight,Matrix.trace,Matrix.diag_apply,Matrix.kronecker_apply,
    Matrix.smul_apply,← Finset.mul_sum,mul_comm]

end CornerActualScan
end IsingInAField
