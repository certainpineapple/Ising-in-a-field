import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Data.Fintype.Pi

namespace IsingInAField

/-- Bool spin convention for finite zero-field expansion. -/
def chainSpin (b : Bool) : ℝ := if b then -1 else 1

private theorem chainSpin_xor (b c : Bool) :
    chainSpin (b ^^ c) = chainSpin b * chainSpin c := by
  cases b <;> cases c <;> norm_num [chainSpin]

private theorem chainSpin_sq (b : Bool) : chainSpin b ^ 2 = 1 := by
  cases b <;> norm_num [chainSpin]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Parity character of a vertex set and a selected edge set. -/
def chainSpinCharacter (S : Finset V) (F : Finset (V × V)) (s : V → Bool) : ℝ :=
  (∏ i ∈ S, chainSpin (s i)) * ∏ e ∈ F, chainSpin (s e.1) * chainSpin (s e.2)

theorem chainSpinCharacter_sum_nonneg (S : Finset V) (F : Finset (V × V)) :
    0 ≤ ∑ s : V → Bool, chainSpinCharacter S F s := by
  classical
  by_cases h : ∀ s, chainSpinCharacter S F s = 1
  · simp [h]
  · push_neg at h
    obtain ⟨t, ht⟩ := h
    let g : (V → Bool) ≃ (V → Bool) :=
      (show Function.Involutive (fun (s : V → Bool) i => t i ^^ s i) from by
        intro s
        funext i
        change (t i ^^ (t i ^^ s i)) = s i
        cases t i <;> cases s i <;> rfl).toPerm
    have hg (s : V → Bool) :
        chainSpinCharacter S F (g s) =
          chainSpinCharacter S F t * chainSpinCharacter S F s := by
      change chainSpinCharacter S F (fun i => t i ^^ s i) = _
      simp only [chainSpinCharacter, chainSpin_xor]
      conv_lhs =>
        congr
        · rw [Finset.prod_mul_distrib]
        · equals (∏ e ∈ F, (chainSpin (t e.1) * chainSpin (t e.2)) *
            (chainSpin (s e.1) * chainSpin (s e.2))) =>
              apply Finset.prod_congr rfl
              intro e he
              ring
      rw [Finset.prod_mul_distrib]
      ring
    have he := g.sum_comp (chainSpinCharacter S F)
    simp only [hg, ← Finset.mul_sum] at he
    have hz : (chainSpinCharacter S F t - 1) *
        (∑ s : V → Bool, chainSpinCharacter S F s) = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact he
    rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)]

end IsingInAField

namespace IsingInAField

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The half-imaginary-field partition function with the phase I^|V| removed. -/
noncomputable def chainGraphReducedPartition (E : Finset (V × V)) (K a : ℝ) : ℝ :=
  ∑ s : V → Bool,
    (∏ i : V, (chainSpin (s i) * Real.cosh a + Real.sinh a)) *
    ∏ e ∈ E, (chainSpin (s e.1) * chainSpin (s e.2) * Real.sinh K + Real.cosh K)

noncomputable def chainGraphExpansionCoeff (E : Finset (V × V)) (K : ℝ)
    (S : Finset V) : ℝ :=
  ∑ F ∈ E.powerset, (Real.sinh K ^ F.card * Real.cosh K ^ (E \ F).card) *
    ∑ s : V → Bool, chainSpinCharacter S F s

theorem chainGraphExpansionCoeff_nonneg (E : Finset (V × V)) {K : ℝ} (hK : 0 ≤ K)
    (S : Finset V) : 0 ≤ chainGraphExpansionCoeff E K S := by
  apply Finset.sum_nonneg
  intro F hF
  exact mul_nonneg (mul_nonneg (pow_nonneg (Real.sinh_nonneg_iff.mpr hK) _)
    (pow_nonneg (Real.cosh_pos K).le _)) (chainSpinCharacter_sum_nonneg S F)

theorem chainGraphReducedPartition_eq_sum (E : Finset (V × V)) (K a : ℝ) :
    chainGraphReducedPartition E K a =
      ∑ S ∈ (Finset.univ : Finset V).powerset,
        (Real.cosh a ^ S.card * Real.sinh a ^ (Finset.univ \ S).card) *
          chainGraphExpansionCoeff E K S := by
  classical
  simp only [chainGraphReducedPartition, Finset.prod_add, chainGraphExpansionCoeff,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext s
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F hF
  apply Finset.sum_congr rfl
  intro s hs
  rw [chainSpinCharacter, ← Finset.prod_mul_distrib]
  ring


theorem chainGraphReducedPartition_zero (E : Finset (V × V)) (K : ℝ) :
    chainGraphReducedPartition E K 0 = chainGraphExpansionCoeff E K Finset.univ := by
  rw [chainGraphReducedPartition_eq_sum]
  rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_powerset_self _)]
  · simp
  · intro S hS hne
    have hd : (Finset.univ \ S).card ≠ 0 := by
      intro hc
      exact hne (Finset.Subset.antisymm (Finset.subset_univ _)
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc)))
    simp [Real.sinh_zero, zero_pow hd]

theorem chainGraphReducedPartition_lower (E : Finset (V × V)) {K a : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) :
    Real.cosh a ^ Fintype.card V * chainGraphReducedPartition E K 0 ≤
      chainGraphReducedPartition E K a := by
  rw [chainGraphReducedPartition_zero, chainGraphReducedPartition_eq_sum]
  calc
    _ = (Real.cosh a ^ (Finset.univ : Finset V).card *
        Real.sinh a ^ (Finset.univ \ (Finset.univ : Finset V)).card) *
          chainGraphExpansionCoeff E K Finset.univ := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun S => (Real.cosh a ^ S.card *
      Real.sinh a ^ (Finset.univ \ S).card) * chainGraphExpansionCoeff E K S) (fun S _ => mul_nonneg
      (mul_nonneg (pow_nonneg (Real.cosh_pos a).le _)
        (pow_nonneg (Real.sinh_nonneg_iff.mpr ha) _))
      (chainGraphExpansionCoeff_nonneg E hK S)) (Finset.mem_powerset_self _)

theorem chainGraphReducedPartition_zero_pos (E : Finset (V × V)) {K : ℝ}
    (hK : 0 < K) {M : Finset (V × V)} (hM : M ⊆ E)
    (hparity : ∀ s, chainSpinCharacter Finset.univ M s = 1) :
    0 < chainGraphReducedPartition E K 0 := by
  rw [chainGraphReducedPartition_zero]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun F =>
    (Real.sinh K ^ F.card * Real.cosh K ^ (E \ F).card) *
      ∑ s : V → Bool, chainSpinCharacter Finset.univ F s) (fun F _ =>
        mul_nonneg (mul_nonneg (pow_nonneg (Real.sinh_pos_iff.mpr hK).le _)
          (pow_nonneg (Real.cosh_pos K).le _)) (chainSpinCharacter_sum_nonneg _ _))
      (Finset.mem_powerset.mpr hM))
  simp only [hparity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact mul_pos (mul_pos (pow_pos (Real.sinh_pos_iff.mpr hK) _)
    (pow_pos (Real.cosh_pos K) _)) (Nat.cast_pos.mpr Fintype.card_pos)

end

end IsingInAField
