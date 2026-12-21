import IsingInAField.CriticalPrefixMinorIndex

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Density polynomial determined by the internal covariance block,
written in the local Majorana basis. -/
noncomputable def criticalMinorDensity {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Bits m) (Bits m) ℂ :=
  ((2 : ℂ)⁻¹)^m • ∑ k : Fin (m+1),
    ∑ U : CriticalColumnSet m k.val, ∑ J : CriticalColumnSet m k.val,
      ((-Complex.I)^k.val * (-1 : ℂ)^(k.val.choose 2) *
        ((A.submatrix (criticalColumnOrder U) (criticalColumnOrder J)).det : ℂ)) •
        criticalMajoranaMonomial (criticalPhaseMinorWord U J)

/-- The internal covariance of an ordered prefix cut. -/
noncomputable def criticalPrefixCovariance {m n : ℕ} (O : Matrix (Fin (m+n)) (Fin (m+n)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  O.submatrix (Fin.castAdd n) (Fin.castAdd n)

private theorem criticalPrefixColumnOrder_mem {L k : ℕ} (U : CriticalColumnSet L k) (i : Fin k) :
    criticalColumnOrder U i ∈ U.val :=
  U.val.orderEmbOfFin_mem U.property i

private theorem criticalPrefixWord_in_iff {m n k : ℕ} (U J : CriticalColumnSet (m+n) k) :
    (∀ i ∈ criticalPhaseMinorWord U J, i.1.val < m) ↔
      (∀ i ∈ U.val, i.val < m) ∧ (∀ i ∈ J.val, i.val < m) := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨j,hj⟩ := (U.val.orderIsoOfFin U.property).surjective ⟨i,hi⟩
      have he : criticalColumnOrder U j = i := congrArg Subtype.val hj
      apply h (i,false)
      exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,by rw [he]⟩)
    · intro i hi
      obtain ⟨j,hj⟩ := (J.val.orderIsoOfFin J.property).surjective ⟨i,hi⟩
      have he : criticalColumnOrder J j = i := congrArg Subtype.val hj
      apply h (i,true)
      exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,by rw [he]⟩)
  · rintro ⟨hU,hJ⟩ i hi
    cases List.mem_append.mp hi with
    | inl h =>
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      exact hU _ (criticalPrefixColumnOrder_mem U j)
    | inr h =>
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      exact hJ _ (criticalPrefixColumnOrder_mem J j)

private theorem criticalCutPrefixWord_map {m n : ℕ} (w : List (Fin m × Bool)) :
    criticalCutPrefixWord (w.map (criticalPrefixMajoranaIndex n)) = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i,b⟩
    change (List.filterMap (Sum.elim some (fun _ : Fin n × Bool => none))
      ((Fin.addCases (fun j => Sum.inl (j,b)) (fun j => Sum.inr (j,b))
        (Fin.castAdd n i)) :: _)) = _
    rw [Fin.addCases_left,List.filterMap_cons_some]
    · exact congrArg ((i,b) :: ·) ih
    · rfl

private theorem criticalPhaseMinorWord_map {m n k : ℕ} (U J : CriticalColumnSet m k) :
    criticalPhaseMinorWord (criticalPrefixColumnSet n U) (criticalPrefixColumnSet n J) =
      (criticalPhaseMinorWord U J).map (criticalPrefixMajoranaIndex n) := by
  simp only [criticalPhaseMinorWord,List.map_append,List.map_ofFn,Function.comp_def,
    criticalPrefixMajoranaIndex,criticalPrefixColumnSet_order]

private theorem critical_sum_prefix_columnSets {m n k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : CriticalColumnSet (m+n) k → M) :
    ∑ U, (if ∀ i ∈ U.val, i.val < m then f U else 0) =
      ∑ U : CriticalColumnSet m k, f (criticalPrefixColumnSet n U) := by
  classical
  let P (U : CriticalColumnSet (m+n) k) := ∀ i ∈ U.val, i.val < m
  let e := Equiv.ofBijective _ (criticalPrefixColumnSet_bij (m := m) (k := k) n)
  change ∑ U, (if P U then f U else 0) = _
  rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
  symm
  exact Fintype.sum_equiv e _ _ (fun U => rfl)

/-- The exact finite partial trace contains the local minors with their
local Majorana words and the normalization 2⁻ᵐ. -/
theorem criticalPrefixPhase_eq_minorDensity {m n : ℕ} (O : Matrix (Fin (m+n)) (Fin (m+n)) ℝ)
    (hO : O*O.transpose = 1) :
    criticalPrefixPartialTraceLinear m n (criticalJointProjector 1 O (by simp) hO (fun _ => false)) =
      criticalMinorDensity (criticalPrefixCovariance O) := by
  classical
  let A := criticalPrefixCovariance O
  let K (k : ℕ) (U J : CriticalColumnSet (m+n) k) : Matrix (Bits m) (Bits m) ℂ :=
    let w := criticalPhaseMinorWord U J
    ((-Complex.I)^k * (-1 : ℂ)^(k.choose 2) *
      ((O.submatrix (criticalColumnOrder U) (criticalColumnOrder J)).det : ℂ)) •
      (if ∀ i ∈ w, i.1.val < m then
        (2 : ℂ)^n • criticalMajoranaMonomial (criticalCutPrefixWord w) else 0)
  let K₀ (k : ℕ) (U J : CriticalColumnSet m k) : Matrix (Bits m) (Bits m) ℂ :=
    ((-Complex.I)^k * (-1 : ℂ)^(k.choose 2) *
      ((A.submatrix (criticalColumnOrder U) (criticalColumnOrder J)).det : ℂ)) •
        criticalMajoranaMonomial (criticalPhaseMinorWord U J)
  have hterm (k : ℕ) (U J : CriticalColumnSet m k) :
      K k (criticalPrefixColumnSet n U) (criticalPrefixColumnSet n J) =
        (2 : ℂ)^n • K₀ k U J := by
    have hw := criticalPhaseMinorWord_map (n := n) U J
    have hsup : ∀ i ∈ criticalPhaseMinorWord (criticalPrefixColumnSet n U)
        (criticalPrefixColumnSet n J), i.1.val < m := by
      rw [hw]
      intro i hi
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hi
      exact p.1.isLt
    have hdet : O.submatrix (criticalColumnOrder (criticalPrefixColumnSet n U))
        (criticalColumnOrder (criticalPrefixColumnSet n J)) =
      A.submatrix (criticalColumnOrder U) (criticalColumnOrder J) := by
      ext i j
      simp only [Matrix.submatrix_apply,criticalPrefixColumnSet_order,A,criticalPrefixCovariance]
    dsimp only [K,K₀]
    rw [hdet,if_pos hsup,hw,criticalCutPrefixWord_map,smul_smul,smul_smul,mul_comm]
  have hsum (k : ℕ) : (∑ U : CriticalColumnSet (m+n) k, ∑ J, K k U J) =
      (2 : ℂ)^n • ∑ U : CriticalColumnSet m k, ∑ J, K₀ k U J := by
    have hs (U J : CriticalColumnSet (m+n) k) :
        K k U J = if (∀ i ∈ U.val, i.val < m) then
          if ∀ i ∈ J.val, i.val < m then K k U J else 0 else 0 := by
      by_cases hu : ∀ i ∈ U.val, i.val < m
      · by_cases hj : ∀ i ∈ J.val, i.val < m
        · rw [if_pos hu,if_pos hj]
        · rw [if_pos hu,if_neg hj]
          dsimp only [K]
          rw [if_neg (fun h => hj ((criticalPrefixWord_in_iff U J).mp h).2),smul_zero]
      · rw [if_neg hu]
        dsimp only [K]
        rw [if_neg (fun h => hu ((criticalPrefixWord_in_iff U J).mp h).1),smul_zero]
    calc
      _ = ∑ U : CriticalColumnSet (m+n) k,
          if ∀ i ∈ U.val, i.val < m then
            ∑ J, (if ∀ i ∈ J.val, i.val < m then K k U J else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro U _
        by_cases hu : ∀ i ∈ U.val, i.val < m
        · rw [if_pos hu]
          exact Finset.sum_congr rfl (fun J _ => by simpa only [if_pos hu] using hs U J)
        · rw [if_neg hu]
          exact Finset.sum_eq_zero (fun J _ => by simpa only [if_neg hu] using hs U J)
      _ = ∑ U : CriticalColumnSet m k, ∑ J : CriticalColumnSet m k,
          K k (criticalPrefixColumnSet n U) (criticalPrefixColumnSet n J) := by
        rw [critical_sum_prefix_columnSets]
        exact Finset.sum_congr rfl (fun U _ => critical_sum_prefix_columnSets _)
      _ = _ := by simp only [hterm,Finset.smul_sum]
  rw [criticalPrefixPhase_minor_expansion]
  change ((2 : ℂ)⁻¹)^(m+n) • (∑ U : Finset (Fin (m+n)), ∑ J, K U.card ⟨U,rfl⟩ J) = _
  rw [critical_sum_columnSets_by_card (fun k U => ∑ J, K k U J)]
  simp_rw [hsum,← Finset.smul_sum,smul_smul]
  have hc : ((2 : ℂ)⁻¹)^(m+n)*(2 : ℂ)^n = ((2 : ℂ)⁻¹)^m := by
    rw [pow_add,mul_assoc,← mul_pow,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_pow,mul_one]
  rw [hc]
  apply congrArg (fun M : Matrix (Bits m) (Bits m) ℂ => ((2 : ℂ)⁻¹)^m • M)
  let g (k : ℕ) := ∑ U : CriticalColumnSet m k, ∑ J, K₀ k U J
  change (∑ k : Fin (m+n+1), g k.val) = (∑ k : Fin (m+1), g k.val)
  rw [Fin.sum_univ_eq_sum_range g,Fin.sum_univ_eq_sum_range g]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro k _ hk
  apply Finset.sum_eq_zero
  intro U _
  have hcard := Finset.card_le_univ U.val
  rw [Fintype.card_fin,U.property] at hcard
  exact False.elim (hk (Finset.mem_range.mpr (by omega)))

end CornerActualScan
end IsingInAField
