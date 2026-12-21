import IsingInAField.CriticalMajoranaMode
import IsingInAField.CriticalMajoranaHermitian

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalMajoranaMode_anticommutator_expand {L : ℕ} (f g : Fin L → ℂ)
    (a b : Bool) :
    criticalMajoranaMode f a * criticalMajoranaMode g b +
      criticalMajoranaMode g b * criticalMajoranaMode f a =
    ∑ j, ∑ k, (f j * g k) •
      (criticalMajorana (j,a) * criticalMajorana (k,b) +
        criticalMajorana (k,b) * criticalMajorana (j,a)) := by
  let A : Fin L → Matrix (Bits L) (Bits L) ℂ := fun j => criticalMajorana (j,a)
  let B : Fin L → Matrix (Bits L) (Bits L) ℂ := fun k => criticalMajorana (k,b)
  change (∑ j, f j • A j) * (∑ k, g k • B k) + (∑ k, g k • B k) * (∑ j, f j • A j) = _
  have h₁ : (∑ j, f j • A j) * (∑ k, g k • B k) =
      ∑ j, ∑ k, (f j * g k) • (A j * B k) := by
    rw [Matrix.sum_mul]
    simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (g k) (f j)]
  have h₂ : (∑ k, g k • B k) * (∑ j, f j • A j) =
      ∑ k, ∑ j, (g k * f j) • (B k * A j) := by
    rw [Matrix.sum_mul]
    simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (f j) (g k)]
  have hr : (∑ k, ∑ j, (g k * f j) • (B k * A j)) =
      ∑ j, ∑ k, (f j * g k) • (B k * A j) := by
    rw [Finset.sum_comm]
    simp only [mul_comm (f _)]
  rw [h₁,h₂,hr,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← smul_add]

theorem criticalMajoranaMode_anticommutator {L : ℕ} (f g : Fin L → ℂ) (a b : Bool) :
    criticalMajoranaMode f a * criticalMajoranaMode g b +
      criticalMajoranaMode g b * criticalMajoranaMode f a =
      if a = b then (2 * (f ⬝ᵥ g)) • (1 : Matrix (Bits L) (Bits L) ℂ) else 0 := by
  rw [criticalMajoranaMode_anticommutator_expand]
  simp_rw [criticalMajorana_anticommutator,Prod.mk.injEq]
  by_cases hab : a = b
  · subst b
    simp only [and_true,if_true]
    have hs (j : Fin L) :
        (∑ k, (f j * g k) •
          (if j = k then 2 • (1 : Matrix (Bits L) (Bits L) ℂ) else 0)) =
        (2 * (f j * g j)) • (1 : Matrix (Bits L) (Bits L) ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp [two_nsmul,two_smul,smul_add,mul_add,two_mul,add_smul]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    simp_rw [hs,dotProduct,Finset.mul_sum,Finset.sum_smul]
  · simp [hab]

theorem criticalMajoranaMode_real_hermitian (n : ℕ) (f : Fin (n+1) → ℝ) (a : Bool) :
    (criticalMajoranaMode (fun j => (f j : ℂ)) a).IsHermitian := by
  change (criticalMajoranaMode (fun j => (f j : ℂ)) a).conjTranspose = _
  have h (j : Fin (n+1)) : (criticalMajorana (j,a)).conjTranspose = criticalMajorana (j,a) :=
    criticalMajorana_isHermitian n (j,a)
  simp only [criticalMajoranaMode,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,h]

/-- Orthonormal row rotations of the two flavors, allowing different
rotations for a and b. -/
noncomputable def criticalRotatedMajorana {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (p : Fin L × Bool) : Matrix (Bits L) (Bits L) ℂ :=
  criticalMajoranaMode (fun k => ((if p.2 then V else U) p.1 k : ℝ)) p.2

theorem criticalRotatedMajorana_anticommutator {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U*U.transpose = 1) (hV : V*V.transpose = 1)
    (p q : Fin L × Bool) :
    criticalRotatedMajorana U V p * criticalRotatedMajorana U V q +
      criticalRotatedMajorana U V q * criticalRotatedMajorana U V p =
      if p = q then 2 • (1 : Matrix (Bits L) (Bits L) ℂ) else 0 := by
  obtain ⟨j,a⟩ := p
  obtain ⟨k,b⟩ := q
  unfold criticalRotatedMajorana
  rw [criticalMajoranaMode_anticommutator]
  have hrow (R : Matrix (Fin L) (Fin L) ℝ) (hR : R * R.transpose = 1) :
      ((fun l => (R j l : ℂ)) ⬝ᵥ (fun l => (R k l : ℂ))) =
        if j = k then (1 : ℂ) else 0 := by
    have he := congrFun (congrFun hR j) k
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] at he
    have hc := congrArg Complex.ofReal he
    by_cases h : j = k
    · simpa only [h,if_pos rfl,dotProduct,Complex.ofReal_sum,Complex.ofReal_one,
        Complex.ofReal_mul] using hc
    · simpa only [if_neg h,dotProduct,Complex.ofReal_sum,Complex.ofReal_zero,
        Complex.ofReal_mul] using hc
  cases a <;> cases b <;> simp [hrow U hU,hrow V hV,Prod.mk.injEq]
  all_goals split_ifs <;> norm_num [two_smul,two_nsmul]

theorem criticalRotatedMajorana_isHermitian (n : ℕ)
    (U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (p : Fin (n+1) × Bool) :
    (criticalRotatedMajorana U V p).IsHermitian :=
  criticalMajoranaMode_real_hermitian n _ _

end CornerActualScan
end IsingInAField
