import IsingInAField.CriticalSingularBlockCount
import IsingInAField.CriticalSingularUniformPower

open Matrix

namespace IsingInAField
namespace CornerActualScan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem criticalSingularHigh_smul (A : Matrix ι κ ℝ) {a t : ℝ}
    (ha : a ≠ 0) (ht : 0 ≤ t) :
    (criticalSingularHigh (a • A) t).card = (criticalSingularHigh A (t/|a|)).card := by
  classical
  let G := criticalRightGram A
  let hG := (criticalRightGram_posSemidef A).isHermitian
  let U := (hG.eigenvectorUnitary : Matrix κ κ ℝ)
  have hU : U * star U = 1 := unitary.coe_mul_star_self _
  have hU' : star U * U = 1 := unitary.coe_star_mul_self _
  have hdiag : star U * G * U = diagonal hG.eigenvalues := by
    simpa [U] using hG.star_mul_self_mul_eq_diagonal
  have hscaled : criticalRightGram (a • A) = a^2 • G := by
    simp [G,criticalRightGram,Matrix.conjTranspose_smul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,pow_two]
  have hdiag' : star U * criticalRightGram (a • A) * U =
      diagonal (fun i => a^2*hG.eigenvalues i) := by
    rw [hscaled,Matrix.mul_smul,Matrix.smul_mul,hdiag]
    ext i j
    by_cases hij : i=j <;> simp [Matrix.diagonal_apply,hij]
  have hA := criticalOrthogonal_charpoly_roots hU hU' hdiag
  have hB := criticalOrthogonal_charpoly_roots hU hU' hdiag'
  rw [criticalSingularHigh_card_eq_gram_roots _ ht,
    criticalSingularHigh_card_eq_gram_roots _ (div_nonneg ht (abs_nonneg a)),hA,hB]
  simp only [Multiset.filter_map,Multiset.card_map,Function.comp_def,div_pow,sq_abs]
  have hs : (0 : ℝ) < a^2 := sq_pos_of_ne_zero ha
  simp only [div_lt_iff₀ hs,mul_comm (a^2)]

theorem criticalSingularHigh_zero (t : ℝ) (ht : 0 ≤ t) :
    (criticalSingularHigh (0 : Matrix ι κ ℝ) t).card = 0 := by
  have h := criticalSingularHigh_card_le_rank_of_frobenius
    (0 : Matrix ι κ ℝ) 0 ht (by simp; positivity)
  simpa using h

variable {ν : Type*} {I K : ν → Type*}
  [∀ n, Fintype (I n)] [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]

theorem CriticalSingularHasPowerBound.smul {η : ℝ} (hη : 0 ≤ η)
    {A : ∀ n, Matrix (I n) (K n) ℝ}
    (hA : CriticalSingularHasPowerBound η A) (a : ℝ) :
    CriticalSingularHasPowerBound η (fun n => a • A n) := by
  by_cases ha : a = 0
  · subst a
    exact ⟨0,le_rfl,fun n t ht _ => by simp [criticalSingularHigh_zero t ht.le]⟩
  have ha₀ : 0 < |a| := abs_pos.mpr ha
  obtain ⟨C,hC,h⟩ := hA
  refine ⟨C*(max 1 |a|)^η,by positivity,?_⟩
  intro n t ht ht₁
  let D := max 1 |a|
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left ..)
  have htD : t/D ≤ t/|a| := div_le_div_of_nonneg_left ht.le ha₀ (le_max_right ..)
  have ht₀ : 0 < t/D := div_pos ht hD
  have htD₁ : t/D ≤ 1 := (div_le_one hD).mpr (ht₁.trans (le_max_left ..))
  rw [criticalSingularHigh_smul (A n) ha ht.le]
  have hsub : criticalSingularHigh (A n) (t/|a|) ⊆ criticalSingularHigh (A n) (t/D) :=
    fun i hi => (criticalSingularHigh_mem _ _ _).mpr
      (htD.trans_lt ((criticalSingularHigh_mem _ _ _).mp hi))
  exact (by exact_mod_cast Finset.card_le_card hsub :
    ((criticalSingularHigh (A n) (t/|a|)).card : ℝ) ≤
      ((criticalSingularHigh (A n) (t/D)).card : ℝ)).trans (by
      apply (h n (t/D) ht₀ htD₁).trans_eq
      rw [Real.div_rpow ht.le hD.le,Real.rpow_neg hD.le,div_eq_mul_inv,inv_inv]
      ring)

end CornerActualScan
end IsingInAField
