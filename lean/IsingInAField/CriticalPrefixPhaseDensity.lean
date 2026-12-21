import IsingInAField.CriticalPhaseMinorExpansion
import IsingInAField.CriticalPrefixSupportTrace

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The partial trace as a linear map after the prefix tensor identification. -/
noncomputable def criticalPrefixPartialTraceLinear (m n : ℕ) :
    Matrix (Bits (m+n)) (Bits (m+n)) ℂ →ₗ[ℂ] Matrix (Bits m) (Bits m) ℂ where
  toFun A := criticalPartialTraceRight (criticalPrefixReindex m n A)
  map_add' A B := by
    rw [map_add]
    ext i j
    simp [criticalPartialTraceRight,Finset.sum_add_distrib]
  map_smul' c A := by
    rw [map_smul]
    ext i j
    simp [criticalPartialTraceRight,Finset.mul_sum,smul_eq_mul]

noncomputable def criticalPhaseMinorWord {L k : ℕ} (U J : CriticalColumnSet L k) : List (Fin L × Bool) :=
  List.ofFn (fun i => (criticalColumnOrder U i,false)) ++
    List.ofFn (fun i => (criticalColumnOrder J i,true))

private theorem criticalPhaseMinorWord_nodup {L k : ℕ} (U J : CriticalColumnSet L k) :
    (criticalPhaseMinorWord U J).Nodup := by
  rw [criticalPhaseMinorWord,List.nodup_append]
  refine ⟨List.nodup_ofFn_ofInjective (fun i j h =>
    (criticalColumnOrder U).injective (congrArg Prod.fst h)),
    List.nodup_ofFn_ofInjective (fun i j h =>
      (criticalColumnOrder J).injective (congrArg Prod.fst h)),?_⟩
  intro a ha hb
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hb
  have : false = true := congrArg Prod.snd (hi.trans hj.symm)
  cases this

/-- The actual finite reduced projector is the minor expansion with
all terms carrying a suffix mode removed by the partial trace. -/
theorem criticalPrefixPhase_minor_expansion {m n : ℕ}
    (O : Matrix (Fin (m+n)) (Fin (m+n)) ℝ) (hO : O*O.transpose = 1) :
    criticalPrefixPartialTraceLinear m n (criticalJointProjector 1 O (by simp) hO (fun _ => false)) =
      ((2 : ℂ)⁻¹)^(m+n) • ∑ U : Finset (Fin (m+n)),
        ∑ J : CriticalColumnSet (m+n) U.card,
          let S : CriticalColumnSet (m+n) U.card := ⟨U,rfl⟩
          let w := criticalPhaseMinorWord S J
          ((-Complex.I)^U.card * (-1 : ℂ)^(U.card.choose 2) *
            ((O.submatrix (criticalColumnOrder S) (criticalColumnOrder J)).det : ℂ)) •
            (if ∀ i ∈ w, i.1.val < m then
              (2 : ℂ)^n • criticalMajoranaMonomial (criticalCutPrefixWord w) else 0) := by
  classical
  rw [criticalPhase_allPlus_minor_expansion]
  simp only [LinearMap.map_smul,map_sum]
  apply congrArg (fun A : Matrix (Bits m) (Bits m) ℂ => ((2 : ℂ)⁻¹)^(m+n) • A)
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro J _
  let S : CriticalColumnSet (m+n) U.card := ⟨U,rfl⟩
  let c := (-Complex.I)^U.card * (-1 : ℂ)^(U.card.choose 2) *
    ((O.submatrix (criticalColumnOrder S) (criticalColumnOrder J)).det : ℂ)
  apply congrArg (fun A : Matrix (Bits m) (Bits m) ℂ => c • A)
  exact criticalPrefixPartialTrace_distinct_word _ (criticalPhaseMinorWord_nodup S J)

end CornerActualScan
end IsingInAField
