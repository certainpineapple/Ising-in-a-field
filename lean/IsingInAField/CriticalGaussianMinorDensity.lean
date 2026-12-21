import IsingInAField.CriticalGaussianMixedRows
import IsingInAField.CriticalLocalMinorDensity
import IsingInAField.CriticalWeightedCovarianceMinors

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_list_prod_smul' {A : Type*} [Ring A] [Algebra ℂ A]
    (z : ℂ) (a : List A) : (a.map (z • ·)).prod = z^a.length • a.prod := by
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,ih]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ']

private theorem criticalRotatedSigns_row_minor_expansion {L k : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1)
    (R : CriticalColumnSet L k) :
    R.val.noncommProd (criticalRotatedSign U V) (fun i _ j _ h =>
      criticalRotatedSign_pairwise U V hU hV i j h) =
      ∑ S : CriticalColumnSet L k, ∑ T : CriticalColumnSet L k,
        ((-Complex.I)^k * (-1 : ℂ)^(k.choose 2) *
          ((U.submatrix (criticalColumnOrder R) (criticalColumnOrder S)).det : ℂ) *
          ((V.submatrix (criticalColumnOrder R) (criticalColumnOrder T)).det : ℂ)) •
          criticalMajoranaMonomial (criticalPhaseMinorWord S T) := by
  classical
  let e := criticalColumnOrder R
  let a (i : Fin L) := criticalRotatedMajorana U V (i,false)
  let b (i : Fin L) := criticalRotatedMajorana U V (i,true)
  let rows := List.ofFn (fun i => e i)
  have hn : rows.Nodup := List.nodup_ofFn_ofInjective e.injective
  have hr : rows.toFinset = R.val := by
    ext j
    simp only [rows,List.mem_toFinset,List.mem_ofFn']
    change j ∈ Set.range (R.val.orderEmbOfFin R.property) ↔ j ∈ R.val
    rw [Finset.range_orderEmbOfFin]
    rfl
  have hl : rows.length = k := List.length_ofFn
  rw [← hr,Finset.noncommProd_toFinset _ _ _ hn]
  have hmap : rows.map (criticalRotatedSign U V) =
      (rows.map (fun i => a i*b i)).map (-Complex.I • ·) := by
    simp [List.map_map,Function.comp_def,criticalRotatedSign,a,b]
  rw [hmap,critical_list_prod_smul',List.length_map,hl,
    critical_clifford_group_pairs a b rows hn
      (fun i j h => criticalRotatedMajorana_swap U V hU hV _ _ (by simp)),hl,smul_smul]
  have ha : (rows.map a).prod =
      ∑ S : CriticalColumnSet L k, ((U.submatrix e (criticalColumnOrder S)).det : ℂ) •
        (List.ofFn (fun i => criticalMajorana (criticalColumnOrder S i,false))).prod := by
    simp only [rows,List.map_ofFn,Function.comp_def,a]
    exact criticalMajoranaWedge_rotated_minors false U hU e
  have hb : (rows.map b).prod =
      ∑ T : CriticalColumnSet L k, ((V.submatrix e (criticalColumnOrder T)).det : ℂ) •
        (List.ofFn (fun i => criticalMajorana (criticalColumnOrder T i,true))).prod := by
    simp only [rows,List.map_ofFn,Function.comp_def,b]
    exact criticalMajoranaWedge_rotated_minors true V hV e
  rw [ha,hb,Matrix.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Matrix.mul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,mul_assoc]
  congr 1
  simp [criticalPhaseMinorWord,criticalMajoranaMonomial,List.map_append,List.prod_append,
    List.map_ofFn,Function.comp_def]

/-- A local minor-density polynomial diagonalizes into the finite
Gaussian product with the singular values of its internal covariance. -/
theorem criticalMinorDensity_eq_mixed {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (v : Fin L → ℝ) :
    criticalMinorDensity (U.transpose*diagonal v*V) = criticalGaussianMixed U V hU hV v := by
  classical
  rw [criticalGaussianMixed_expand_rows]
  unfold criticalMinorDensity
  apply congrArg (fun A : Matrix (Bits L) (Bits L) ℂ => ((2 : ℂ)⁻¹)^L • A)
  rw [critical_sum_columnSets_by_card (fun k R =>
    (∏ j ∈ R.val, (v j : ℂ)) • R.val.noncommProd (criticalRotatedSign U V)
      (fun i _ j _ h => criticalRotatedSign_pairwise U V hU hV i j h))]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [criticalRotatedSigns_row_minor_expansion U V hU hV,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  simp only [smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  rw [critical_weighted_covariance_minor]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R _
  ring

end CornerActualScan
end IsingInAField
