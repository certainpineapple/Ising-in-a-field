import IsingInAField.OddCountIntegral
import IsingInAField.OddCountMidpoint
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Lattice

open Real
open scoped BigOperators

namespace IsingInAField

/-- Odd subset weight with indices shifted down by one, so the item i has
weight 2i+1. -/
def oddSubsetWeight (S : Finset ℕ) : ℕ :=
  ∑ i ∈ S, (2*i+1)

def oddFamilyWeight (F : Finset (Finset ℕ)) : ℕ :=
  ∑ S ∈ F, oddSubsetWeight S

private theorem oddFamily_boltzmann_sum_le (F : Finset (Finset ℕ)) (t : ℝ) :
    ∃ N : ℕ, (∑ S ∈ F, exp (-t*(oddSubsetWeight S : ℝ))) ≤
      ∏ i ∈ Finset.range N, (1 + exp (-((2*(i : ℝ)+1)*t))) := by
  let N := (F.biUnion id).sup id + 1
  refine ⟨N,?_⟩
  have hF : F ⊆ (Finset.range N).powerset := by
    intro S hS
    apply Finset.mem_powerset.mpr
    intro i hi
    have hU : i ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨S,hS,hi⟩
    have hle : i ≤ (F.biUnion id).sup id := Finset.le_sup (f := id) hU
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [Finset.prod_one_add]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => (Real.exp_pos _).le)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro S _
  rw [← Real.exp_sum, oddSubsetWeight, Nat.cast_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private theorem oddFamily_jensen (F : Finset (Finset ℕ)) (hF : F.Nonempty) (t : ℝ) :
    exp (Real.log (F.card : ℝ) - t * ((oddFamilyWeight F : ℝ) / F.card)) ≤
      ∑ S ∈ F, exp (-t*(oddSubsetWeight S : ℝ)) := by
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hw : ∑ _S ∈ F, ((F.card : ℝ)⁻¹) = 1 := by simp [hc.ne']
  have hj := convexOn_exp.map_sum_le (t := F)
    (w := fun _ => (F.card : ℝ)⁻¹) (p := fun S => -t*(oddSubsetWeight S : ℝ))
    (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum, ← Nat.cast_sum] at hj
  change exp ((F.card : ℝ)⁻¹ * (-t * (oddFamilyWeight F : ℝ))) ≤ _ at hj
  have hb := mul_le_mul_of_nonneg_left hj hc.le
  have hcancel : ∀ y : ℝ, (F.card : ℝ) * ((F.card : ℝ)⁻¹ * y) = y := by
    intro y
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hcancel] at hb
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hc,
    show -(t * ((oddFamilyWeight F : ℝ) / (F.card : ℝ))) =
      (F.card : ℝ)⁻¹ * (-t * (oddFamilyWeight F : ℝ)) by rw [div_eq_mul_inv]; ring]
  exact hb

private theorem log_card_sub_mean_le (F : Finset (Finset ℕ)) (hF : F.Nonempty)
    {t : ℝ} (ht : 0 < t) :
    Real.log (F.card : ℝ) - t * ((oddFamilyWeight F : ℝ) / F.card) ≤ Real.pi^2 / (24*t) := by
  obtain ⟨N,hN⟩ := oddFamily_boltzmann_sum_le F t
  have he := (oddFamily_jensen F hF t).trans hN
  have hp : (∏ i ∈ Finset.range N, (1 + exp (-((2*(i : ℝ)+1)*t)))) =
      exp (∑ i ∈ Finset.range N, oddCountLogKernel ((2*(i : ℝ)+1)*t)) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [oddCountLogKernel, Real.exp_log (by positivity)]
  rw [hp, Real.exp_le_exp] at he
  refine he.trans ?_
  have hkernel := oddCountLogKernel_sum_le_integral N ht
  change _ ≤ ∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-x)) at hkernel
  rw [integral_log_one_add_exp_neg_Ioi] at hkernel
  have h : (∑ i ∈ Finset.range N, oddCountLogKernel ((2*(i : ℝ)+1)*t)) ≤
      (Real.pi^2 / 12) / (2*t) :=
    (le_div_iff₀ (show 0 < 2*t by positivity)).mpr ((mul_comm _ _).trans_le hkernel)
  rwa [div_div, show (12 : ℝ)*(2*t) = 24*t by ring] at h

/-- Every nonempty finite family of distinct subsets obeys the odd-weight
lower bound, before taking the minimum over families. -/
theorem oddFamily_meanWeight_lower_bound (F : Finset (Finset ℕ)) (hF : F.Nonempty) :
    6 * (Real.log (F.card : ℝ))^2 / Real.pi^2 ≤ (oddFamilyWeight F : ℝ) / F.card := by
  by_cases h₁ : F.card = 1
  · simp [h₁]
  · have hc : (1 : ℝ) < F.card := by exact_mod_cast (show 1 < F.card by have := hF.card_pos; omega)
    have hlog := Real.log_pos hc
    let t := Real.pi^2 / (12 * Real.log (F.card : ℝ))
    have ht : 0 < t := by dsimp [t]; positivity
    have h := log_card_sub_mean_le F hF ht
    have h' : (Real.log (F.card : ℝ) - Real.pi^2 / (24*t)) / t ≤
        (oddFamilyWeight F : ℝ) / F.card :=
      (div_le_iff₀ ht).mpr (by linarith)
    convert h' using 1
    dsimp [t]
    field_simp [Real.pi_ne_zero, hlog.ne']
    ring

/-- The attainable total weights for k distinct finite subsets of the
nonnegative integers, which index the positive odd weights. -/
def oddFamilyWeights (k : ℕ) : Set ℕ :=
  {j | ∃ F : Finset (Finset ℕ), F.card = k ∧ oddFamilyWeight F = j}

/-- The minimum total weight of k distinct finite subsets. -/
noncomputable def oddMinimumFamilyWeight (k : ℕ) : ℕ :=
  sInf (oddFamilyWeights k)

theorem exists_oddMinimumFamilyWeight_minimizer (k : ℕ) :
    ∃ F : Finset (Finset ℕ), F.card = k ∧ oddFamilyWeight F = oddMinimumFamilyWeight k := by
  let F := (Finset.range k).image (fun i => ({i} : Finset ℕ))
  have hc : F.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.mp h), Finset.card_range]
  exact Nat.sInf_mem (show (oddFamilyWeights k).Nonempty from ⟨oddFamilyWeight F,F,hc,rfl⟩)

theorem oddMinimumFamilyWeight_le (F : Finset (Finset ℕ)) :
    oddMinimumFamilyWeight F.card ≤ oddFamilyWeight F :=
  Nat.sInf_le (show oddFamilyWeight F ∈ oddFamilyWeights F.card from ⟨F,rfl,rfl⟩)

/-- The manuscript's E_k/k ≥ 6(log k)²/π², for the genuine minimum of
total weights of k distinct finite subsets. -/
theorem oddMinimumFamilyWeight_div_lower_bound (k : ℕ) (hk : 0 < k) :
    6 * (Real.log (k : ℝ))^2 / Real.pi^2 ≤ (oddMinimumFamilyWeight k : ℝ) / k := by
  obtain ⟨F,hc,hmin⟩ := exists_oddMinimumFamilyWeight_minimizer k
  have hF : F.Nonempty := Finset.card_pos.mp (hc ▸ hk)
  simpa [hc, hmin] using oddFamily_meanWeight_lower_bound F hF

end IsingInAField
