import IsingInAField.CriticalPrefixMonomialTrace

open Matrix
open scoped BigOperators Kronecker

namespace IsingInAField
namespace CornerActualScan

def criticalCutIndexJoin {m n : ℕ} :
    (Fin m × Bool) ⊕ (Fin n × Bool) → Fin (m+n) × Bool :=
  Sum.elim (criticalPrefixMajoranaIndex n) (criticalSuffixMajoranaIndex m)

noncomputable def criticalCutLeftFactors {m n : ℕ}
    (w : List ((Fin m × Bool) ⊕ (Fin n × Bool))) : Matrix (Bits m) (Bits m) ℂ :=
  (w.map (Sum.elim criticalMajorana (fun _ => criticalSpinParity m))).prod

def criticalCutSuffixWord {m n : ℕ} (w : List ((Fin m × Bool) ⊕ (Fin n × Bool))) :
    List (Fin n × Bool) :=
  w.filterMap (Sum.elim (fun _ => none) some)

private theorem criticalPrefixReindex_word {m n : ℕ}
    (w : List ((Fin m × Bool) ⊕ (Fin n × Bool))) :
    criticalPrefixReindex m n (criticalMajoranaMonomial (w.map criticalCutIndexJoin)) =
      criticalCutLeftFactors w ⊗ₖ criticalMajoranaMonomial (criticalCutSuffixWord w) := by
  induction w with
  | nil =>
    simp [criticalMajoranaMonomial,criticalCutLeftFactors,criticalCutSuffixWord,Matrix.one_kronecker_one]
  | cons x w ih =>
    change criticalPrefixReindex m n
      (criticalMajorana (criticalCutIndexJoin x) * criticalMajoranaMonomial (w.map criticalCutIndexJoin)) = _
    rw [map_mul,ih]
    cases x with
    | inl x =>
      change (criticalPrefixReindex m n (criticalMajorana (Fin.castAdd n x.1,x.2))) *
        (criticalCutLeftFactors w ⊗ₖ criticalMajoranaMonomial (criticalCutSuffixWord w)) =
        ((criticalMajorana x * criticalCutLeftFactors w) ⊗ₖ
          criticalMajoranaMonomial (criticalCutSuffixWord w))
      rw [criticalPrefixReindex_majorana_left,← Matrix.mul_kronecker_mul,one_mul]
    | inr x =>
      change (criticalPrefixReindex m n (criticalMajorana (Fin.natAdd m x.1,x.2))) *
        (criticalCutLeftFactors w ⊗ₖ criticalMajoranaMonomial (criticalCutSuffixWord w)) =
        ((criticalSpinParity m * criticalCutLeftFactors w) ⊗ₖ
          (criticalMajorana x * criticalMajoranaMonomial (criticalCutSuffixWord w)))
      rw [criticalPrefixReindex_majorana_right,← Matrix.mul_kronecker_mul]

/-- Partial trace kills a Majorana word carrying any distinct suffix
modes, even when they are interleaved with the prefix generators. -/
theorem criticalPrefixPartialTrace_word {m n : ℕ}
    (w : List ((Fin m × Bool) ⊕ (Fin n × Bool)))
    (h : (criticalCutSuffixWord w).Nodup) :
    criticalPartialTraceRight (criticalPrefixReindex m n
      (criticalMajoranaMonomial (w.map criticalCutIndexJoin))) =
      if criticalCutSuffixWord w = [] then (2 : ℂ)^n • criticalCutLeftFactors w else 0 := by
  rw [criticalPrefixReindex_word,criticalPartialTraceRight_kronecker]
  split_ifs with h0
  · rw [h0]
    simp [criticalMajoranaMonomial,Fintype.card_fun]
  · rw [criticalMajoranaMonomial_trace_zero _ h h0,zero_smul]

end CornerActualScan
end IsingInAField
