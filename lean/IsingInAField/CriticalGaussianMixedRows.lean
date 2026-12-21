import IsingInAField.CriticalGaussianMixed
import IsingInAField.CriticalGaussianExpandRows

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The diagonal-mode mixed Gaussian expands as a finite subset sum of
rotated sign products, with the indicated product of mode weights. -/
theorem criticalGaussianMixed_expand_rows {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) (v : Fin L → ℝ) :
    criticalGaussianMixed U V hU hV v =
      ((2 : ℂ)⁻¹)^L • ∑ J : Finset (Fin L),
        (∏ j ∈ J, (v j : ℂ)) • J.noncommProd (criticalRotatedSign U V)
          (fun i _ j _ h => criticalRotatedSign_pairwise U V hU hV i j h) := by
  classical
  let S := criticalRotatedSign U V
  let W (j : Fin L) := (v j : ℂ) • S j
  let B (j : Fin L) := 1+W j
  let A (j : Fin L) := (2 : ℂ)⁻¹ • B j
  have hS (i j : Fin L) (h : i ≠ j) : Commute (S i) (S j) :=
    criticalRotatedSign_pairwise U V hU hV i j h
  have hW (i j : Fin L) (h : i ≠ j) : Commute (W i) (W j) :=
    ((hS i j h).smul_left _).smul_right _
  have hB (i j : Fin L) (h : i ≠ j) : Commute (B i) (B j) :=
    Commute.add_left (Commute.one_left _)
      (Commute.add_right (Commute.one_right _) (hW i j h))
  have hA (i j : Fin L) (h : i ≠ j) : Commute (A i) (A j) :=
    ((hB i j h).smul_left _).smul_right _
  let prodP (J : Finset (Fin L)) := J.noncommProd A (fun i _ j _ h => hA i j h)
  let prodB (J : Finset (Fin L)) := J.noncommProd B (fun i _ j _ h => hB i j h)
  let prodW (J : Finset (Fin L)) := J.noncommProd W (fun i _ j _ h => hW i j h)
  let prodS (J : Finset (Fin L)) := J.noncommProd S (fun i _ j _ h => hS i j h)
  have hp (J : Finset (Fin L)) : prodP J = ((2 : ℂ)⁻¹)^J.card • prodB J := by
    induction J using Finset.induction_on with
    | empty => simp [prodP,prodB]
    | insert j J hj ih =>
      rw [show prodP (insert j J) = A j * prodP J from Finset.noncommProd_insert_of_not_mem _ _ _ _ hj,
        show prodB (insert j J) = B j * prodB J from Finset.noncommProd_insert_of_not_mem _ _ _ _ hj,
        ih,Finset.card_insert_of_not_mem hj,pow_succ']
      simp only [A,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
  have hw (J : Finset (Fin L)) : prodW J =
      (∏ j ∈ J, (v j : ℂ)) • prodS J := by
    induction J using Finset.induction_on with
    | empty => simp [prodW,prodS]
    | insert j J hj ih =>
      rw [show prodW (insert j J) = W j * prodW J from Finset.noncommProd_insert_of_not_mem _ _ _ _ hj,
        show prodS (insert j J) = S j * prodS J from Finset.noncommProd_insert_of_not_mem _ _ _ _ hj,
        ih,Finset.prod_insert hj]
      simp only [W,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
  have he : prodB Finset.univ = ∑ J ∈ (Finset.univ : Finset (Fin L)).powerset, prodW J :=
    critical_noncommProd_one_add W hW Finset.univ
  change prodP Finset.univ = _
  rw [hp,he,Finset.powerset_univ,Finset.card_univ,Fintype.card_fin]
  simp_rw [hw]
  rfl

end CornerActualScan
end IsingInAField
