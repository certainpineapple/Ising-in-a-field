import IsingInAField.CriticalPrefixPartialTrace

open Matrix
open scoped BigOperators Kronecker

namespace IsingInAField
namespace CornerActualScan

def criticalPrefixMajoranaIndex (n : ℕ) {m : ℕ} (j : Fin m × Bool) : Fin (m+n) × Bool :=
  (Fin.castAdd n j.1,j.2)

def criticalSuffixMajoranaIndex (m : ℕ) {n : ℕ} (j : Fin n × Bool) : Fin (m+n) × Bool :=
  (Fin.natAdd m j.1,j.2)

private theorem criticalMajoranaMonomial_map_left {m n : ℕ} (U : List (Fin m × Bool)) :
    criticalPrefixReindex m n (criticalMajoranaMonomial (U.map (criticalPrefixMajoranaIndex n))) =
      criticalMajoranaMonomial U ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ) := by
  induction U with
  | nil => simp [criticalMajoranaMonomial,Matrix.one_kronecker_one]
  | cons x U ih =>
    change criticalPrefixReindex m n
      (criticalMajorana (criticalPrefixMajoranaIndex n x) *
        criticalMajoranaMonomial (U.map (criticalPrefixMajoranaIndex n))) =
      (criticalMajorana x * criticalMajoranaMonomial U) ⊗ₖ 1
    rw [map_mul,ih,criticalPrefixMajoranaIndex,criticalPrefixReindex_majorana_left,
      ← Matrix.mul_kronecker_mul,mul_one]

private theorem criticalMajoranaMonomial_map_right {m n : ℕ} (U : List (Fin n × Bool)) :
    criticalPrefixReindex m n (criticalMajoranaMonomial (U.map (criticalSuffixMajoranaIndex m))) =
      ((criticalSpinParity m)^U.length) ⊗ₖ criticalMajoranaMonomial U := by
  induction U with
  | nil => simp [criticalMajoranaMonomial,Matrix.one_kronecker_one]
  | cons x U ih =>
    change criticalPrefixReindex m n
      (criticalMajorana (criticalSuffixMajoranaIndex m x) *
        criticalMajoranaMonomial (U.map (criticalSuffixMajoranaIndex m))) =
      ((criticalSpinParity m)^(U.length+1)) ⊗ₖ (criticalMajorana x * criticalMajoranaMonomial U)
    rw [map_mul,ih,criticalSuffixMajoranaIndex,criticalPrefixReindex_majorana_right,
      ← Matrix.mul_kronecker_mul,pow_succ']

/-- For a monomial written in prefix-then-suffix order, partial trace
eliminates each term carrying any distinct suffix Majorana. -/
theorem criticalPrefixPartialTrace_monomial {m n : ℕ}
    (U : List (Fin m × Bool)) (J : List (Fin n × Bool)) (hJ : J.Nodup) :
    criticalPartialTraceRight (criticalPrefixReindex m n
      (criticalMajoranaMonomial (U.map (criticalPrefixMajoranaIndex n) ++
        J.map (criticalSuffixMajoranaIndex m)))) =
      if J = [] then (2 : ℂ)^n • criticalMajoranaMonomial U else 0 := by
  have h : criticalMajoranaMonomial (U.map (criticalPrefixMajoranaIndex n) ++
        J.map (criticalSuffixMajoranaIndex m)) =
      criticalMajoranaMonomial (U.map (criticalPrefixMajoranaIndex n)) *
        criticalMajoranaMonomial (J.map (criticalSuffixMajoranaIndex m)) := by
    simp only [criticalMajoranaMonomial,List.map_append,List.prod_append]
  rw [h,map_mul,criticalMajoranaMonomial_map_left,criticalMajoranaMonomial_map_right,
    ← Matrix.mul_kronecker_mul,one_mul,criticalPartialTraceRight_kronecker]
  split_ifs with hh
  · subst J
    simp [criticalMajoranaMonomial,Fintype.card_fun]
  · rw [criticalMajoranaMonomial_trace_zero J hJ hh,zero_smul]

end CornerActualScan
end IsingInAField
