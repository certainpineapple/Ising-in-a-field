import IsingInAField.CriticalMajoranaWedge
import IsingInAField.CriticalCliffordPairOrder
import IsingInAField.CriticalGaussianExpandRows

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_list_prod_smul {A : Type*} [Ring A] [Algebra ℂ A]
    (z : ℂ) (a : List A) : (a.map (z • ·)).prod = z^a.length • a.prod := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,ih]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ']

private theorem critical_rotatedMajorana_left_id {L : ℕ}
    (O : Matrix (Fin L) (Fin L) ℝ) (i : Fin L) :
    criticalRotatedMajorana 1 O (i,false) = criticalMajorana (i,false) := by
  change criticalMajoranaMode (fun j => ((1 : Matrix (Fin L) (Fin L) ℝ) i j : ℂ)) false = _
  trans criticalMajoranaMode (Pi.single i 1) false
  · have hh : (fun j => ((1 : Matrix (Fin L) (Fin L) ℝ) i j : ℂ)) =
        Pi.single i 1 := by
      funext j
      by_cases h : i=j
      · subst j; simp
      · simp [Matrix.one_apply,Pi.single_apply,h,Ne.symm h]
    rw [hh]
  · simp [criticalMajoranaMode,Pi.single_apply,ite_smul]

/-- The coefficient of each ordered pair of Majorana row and column
sets in the all-plus projector is exactly its corresponding minor. -/
theorem criticalPhase_allPlus_minor_expansion {L : ℕ}
    (O : Matrix (Fin L) (Fin L) ℝ) (hO : O*O.transpose = 1) :
    criticalJointProjector 1 O (by simp) hO (fun _ => false) =
      ((2 : ℂ)⁻¹)^L • ∑ U : Finset (Fin L),
        ∑ J : CriticalColumnSet L U.card,
          ((-Complex.I)^U.card * (-1 : ℂ)^(U.card.choose 2) *
            ((O.submatrix (criticalColumnOrder (⟨U,rfl⟩ : CriticalColumnSet L U.card))
              (criticalColumnOrder J)).det : ℂ)) •
          criticalMajoranaMonomial
            (List.ofFn (fun i => (criticalColumnOrder (⟨U,rfl⟩ : CriticalColumnSet L U.card) i,false)) ++
              List.ofFn (fun i => (criticalColumnOrder J i,true))) := by
  classical
  rw [criticalJointProjector_expand_rows]
  congr 1
  rw [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro U _
  let e := criticalColumnOrder (⟨U,rfl⟩ : CriticalColumnSet L U.card)
  let A (i : Fin L) := criticalMajorana (i,false)
  let B (i : Fin L) := criticalRotatedMajorana 1 O (i,true)
  let rows := List.ofFn (fun i => e i)
  have hn : rows.Nodup := List.nodup_ofFn_ofInjective e.injective
  have hr : rows.toFinset = U := by
    ext j
    simp only [rows,List.mem_toFinset,List.mem_ofFn']
    change j ∈ Set.range (U.orderEmbOfFin (rfl : U.card = U.card)) ↔ j ∈ U
    rw [Finset.range_orderEmbOfFin]
    rfl
  have hl : rows.length = U.card := List.length_ofFn
  have hs :
      criticalRotatedSign (1 : Matrix (Fin L) (Fin L) ℝ) O =
        fun i => -Complex.I • (A i * B i) := by
    funext i
    unfold criticalRotatedSign
    rw [critical_rotatedMajorana_left_id]
  rw [← hr,Finset.noncommProd_toFinset _ _ _ hn,hr,hs]
  have hmap : rows.map (fun i => -Complex.I • (A i * B i)) =
      (rows.map (fun i => A i * B i)).map (-Complex.I • ·) := by
    simp [List.map_map,Function.comp_def]
  rw [hmap,critical_list_prod_smul,List.length_map,hl]
  have hf (i j : Fin L) (h : i ≠ j) : B i * A j = -(A j * B i) := by
    unfold A B
    rw [← critical_rotatedMajorana_left_id O j]
    exact criticalRotatedMajorana_swap 1 O (by simp) hO _ _ (by simp)
  rw [critical_clifford_group_pairs A B rows hn hf,hl,smul_smul]
  have hB : (rows.map B).prod =
      ∑ J : CriticalColumnSet L U.card, ((O.submatrix e (criticalColumnOrder J)).det : ℂ) •
        (List.ofFn (fun i => criticalMajorana (criticalColumnOrder J i,true))).prod := by
    rw [show rows.map B = List.ofFn (fun i => criticalRotatedMajorana O O (e i,true)) by
      simp only [rows,List.map_ofFn,Function.comp_def,B]
      rfl]
    exact criticalMajoranaWedge_rotated_minors true O hO e
  rw [hB,Matrix.mul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [Matrix.mul_smul,smul_smul]
  congr 1
  simp [criticalMajoranaMonomial,List.map_append,List.prod_append,rows,List.map_ofFn,A,Function.comp_def,e]

end CornerActualScan
end IsingInAField
