import IsingInAField.CriticalJointProjector
import Mathlib.Data.Finset.Powerset

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

theorem critical_noncommProd_one_add {ι A : Type*} [DecidableEq ι] [Ring A]
    (B : ι → A) (hB : ∀ i j, i ≠ j → Commute (B i) (B j)) (J : Finset ι) :
    J.noncommProd (fun i => 1+B i) (fun i _ j _ h =>
      Commute.add_left (Commute.one_left _) (Commute.add_right (Commute.one_right _) (hB i j h))) =
      ∑ I ∈ J.powerset, I.noncommProd B (fun i _ j _ h => hB i j h) := by
  let prod (I : Finset ι) := I.noncommProd B (fun i _ j _ h => hB i j h)
  let prod₁ (I : Finset ι) := I.noncommProd (fun i => 1+B i)
    (fun i _ j _ h => Commute.add_left (Commute.one_left _)
      (Commute.add_right (Commute.one_right _) (hB i j h)))
  change prod₁ J = ∑ I ∈ J.powerset, prod I
  induction J using Finset.induction_on with
  | empty => simp [prod,prod₁]
  | insert j J hj ih =>
    have hnot (I : Finset ι) (hI : I ∈ J.powerset) : j ∉ I :=
      Finset.not_mem_of_mem_powerset_of_not_mem hI hj
    have hdis : Disjoint J.powerset (J.powerset.image (insert j)) := by
      apply Finset.disjoint_left.mpr
      intro I hI hi
      rcases Finset.mem_image.mp hi with ⟨K,_,rfl⟩
      exact hnot _ hI (Finset.mem_insert_self _ _)
    have hins (I : Finset ι) (hI : I ∈ J.powerset) : prod (insert j I) = B j * prod I :=
      Finset.noncommProd_insert_of_not_mem _ _ _ _ (hnot I hI)
    rw [show prod₁ (insert j J) = (1+B j)*prod₁ J from
      Finset.noncommProd_insert_of_not_mem _ _ _ _ hj,ih,add_mul,one_mul,
      Finset.powerset_insert,Finset.sum_union hdis,Finset.sum_image]
    · congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun I hI => (hins I hI).symm
    · intro I hI K hK h
      simpa [hnot I hI,hnot K hK] using congrArg (fun S : Finset ι => S.erase j) h

/-- The all-positive projector expanded over subsets of occupied rows
before separating their two Majorana flavors. -/
theorem criticalJointProjector_expand_rows {L : ℕ} (U V : Matrix (Fin L) (Fin L) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) :
    criticalJointProjector U V hU hV (fun _ => false) =
      ((2 : ℂ)⁻¹)^L • ∑ J ∈ (Finset.univ : Finset (Fin L)).powerset,
        J.noncommProd (criticalRotatedSign U V)
          (fun i _ j _ h => criticalRotatedSign_pairwise U V hU hV i j h) := by
  let S := criticalRotatedSign U V
  have hS (i j : Fin L) (h : i ≠ j) : Commute (S i) (S j) :=
    criticalRotatedSign_pairwise U V hU hV i j h
  let P (J : Finset (Fin L)) := criticalJointPartialProjector U V hU hV (fun _ => false) J
  let Q (J : Finset (Fin L)) := J.noncommProd (fun i => 1+S i)
    (fun i _ j _ h => Commute.add_left (Commute.one_left _)
      (Commute.add_right (Commute.one_right _) (hS i j h)))
  have h (J : Finset (Fin L)) : P J = ((2 : ℂ)⁻¹)^J.card • Q J := by
    classical
    induction J using Finset.induction_on with
    | empty => simp [P,Q,criticalJointPartialProjector]
    | insert j J hj ih =>
      rw [show P (insert j J) = criticalJointFactor U V (fun _ => false) j * P J from
        Finset.noncommProd_insert_of_not_mem _ _ _ _ hj,
        show Q (insert j J) = (1+S j) * Q J from Finset.noncommProd_insert_of_not_mem _ _ _ _ hj,
        ih,Finset.card_insert_of_not_mem hj,pow_succ',← smul_smul,← Matrix.smul_mul,
        ← Matrix.mul_smul]
      simp only [criticalJointFactor,chainSpin,Bool.false_eq_true,if_false,Complex.ofReal_one,one_smul,S]
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
  simpa only [P,Q,criticalJointProjector,Finset.card_univ,Fintype.card_fin,
    critical_noncommProd_one_add S hS,S] using h Finset.univ

end CornerActualScan
end IsingInAField
