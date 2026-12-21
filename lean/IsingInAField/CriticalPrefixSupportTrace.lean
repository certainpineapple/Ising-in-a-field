import IsingInAField.CriticalPrefixWordTrace

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private def criticalCutIndexSplit {m n : ℕ} (p : Fin (m+n) × Bool) :
    (Fin m × Bool) ⊕ (Fin n × Bool) :=
  Fin.addCases (fun i => Sum.inl (i,p.2)) (fun i => Sum.inr (i,p.2)) p.1

private theorem criticalCutIndexSplit_join {m n : ℕ} (p : Fin (m+n) × Bool) :
    criticalCutIndexJoin (criticalCutIndexSplit p) = p := by
  rcases p with ⟨i,b⟩
  induction i using Fin.addCases with
  | left i => simp [criticalCutIndexJoin,criticalCutIndexSplit,criticalPrefixMajoranaIndex]
  | right i => simp [criticalCutIndexJoin,criticalCutIndexSplit,criticalSuffixMajoranaIndex]

def criticalCutPrefixWord {m n : ℕ} (w : List (Fin (m+n) × Bool)) :
    List (Fin m × Bool) :=
  (w.map criticalCutIndexSplit).filterMap (Sum.elim some (fun _ => none))

private theorem criticalCutSuffix_empty_iff {m n : ℕ} (w : List (Fin (m+n) × Bool)) :
    criticalCutSuffixWord (w.map criticalCutIndexSplit) = [] ↔
      ∀ i ∈ w, i.1.val < m := by
  induction w with
  | nil => simp [criticalCutSuffixWord]
  | cons p w ih =>
    rcases p with ⟨i,b⟩
    induction i using Fin.addCases with
    | left i =>
      have hi : (Fin.castAdd n i).val < m := i.isLt
      rw [List.forall_mem_cons]
      simpa only [List.map_cons,criticalCutSuffixWord,criticalCutIndexSplit,Fin.addCases_left,
        Sum.elim_inl,List.filterMap_cons_none,hi,true_and] using ih
    | right i =>
      have hi : ¬ (Fin.natAdd m i).val < m := by simp
      simp [criticalCutSuffixWord,criticalCutIndexSplit,hi]

private theorem criticalCutLeftFactors_eq_monomial {m n : ℕ} (w : List (Fin (m+n) × Bool))
    (hw : ∀ i ∈ w, i.1.val < m) :
    criticalCutLeftFactors (w.map criticalCutIndexSplit) =
      criticalMajoranaMonomial (criticalCutPrefixWord w) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i,b⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [List.map_cons,criticalCutIndexSplit,Fin.addCases_left,criticalCutLeftFactors,
        Sum.elim_inl,List.prod_cons,criticalMajoranaMonomial,criticalCutPrefixWord,
        List.filterMap_cons_some]
      congr 1
      exact ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    | right i =>
      have h := hw (Fin.natAdd m i,b) (List.mem_cons_self)
      change m+i.val < m at h
      omega

/-- In the actual prefix tensor factorization, every distinct Majorana
monomial with support outside the prefix has zero partial trace. -/
theorem criticalPrefixPartialTrace_distinct_word {m n : ℕ}
    (w : List (Fin (m+n) × Bool)) (hw : w.Nodup) :
    criticalPartialTraceRight (criticalPrefixReindex m n (criticalMajoranaMonomial w)) =
      if ∀ i ∈ w, i.1.val < m then (2 : ℂ)^n • criticalMajoranaMonomial (criticalCutPrefixWord w)
      else 0 := by
  classical
  have hi : Function.Injective (criticalCutIndexSplit (m := m) (n := n)) :=
    Function.LeftInverse.injective criticalCutIndexSplit_join
  have hJ : (criticalCutSuffixWord (w.map criticalCutIndexSplit)).Nodup := by
    apply (hw.map hi).filterMap
    intro a b c ha hb
    cases a <;> cases b <;> simp_all
  have h := criticalPrefixPartialTrace_word (w.map criticalCutIndexSplit) hJ
  simp only [List.map_map] at h
  have hfun : criticalCutIndexJoin ∘ criticalCutIndexSplit = (id : Fin (m+n) × Bool → _) :=
    funext criticalCutIndexSplit_join
  rw [hfun,List.map_id] at h
  split_ifs with hp
  · rw [if_pos ((criticalCutSuffix_empty_iff w).mpr hp),
      criticalCutLeftFactors_eq_monomial w hp] at h
    exact h
  · rw [if_neg (fun hs => hp ((criticalCutSuffix_empty_iff w).mp hs))] at h
    exact h

end CornerActualScan
end IsingInAField
