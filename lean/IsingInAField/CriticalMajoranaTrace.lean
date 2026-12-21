import IsingInAField.CriticalMajorana

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- An ordered product of the actual Jordan–Wigner generators. -/
noncomputable def criticalMajoranaMonomial {L : ℕ} (w : List (Fin L × Bool)) :
    Matrix (Bits L) (Bits L) ℂ := (w.map criticalMajorana).prod

private theorem criticalMajoranaMonomial_cons {L : ℕ} (p : Fin L × Bool)
    (w : List (Fin L × Bool)) :
    criticalMajoranaMonomial (p :: w) = criticalMajorana p * criticalMajoranaMonomial w := rfl

private theorem criticalMajorana_monomial_swap {L : ℕ} (p : Fin L × Bool)
    (w : List (Fin L × Bool)) (hp : p ∉ w) :
    criticalMajorana p * criticalMajoranaMonomial w =
      (-1 : ℂ)^w.length • (criticalMajoranaMonomial w * criticalMajorana p) := by
  induction w with
  | nil => simp [criticalMajoranaMonomial]
  | cons x w ih =>
    have hp₁ : p ≠ x := fun h => hp (by simp [h])
    have hp₂ : p ∉ w := fun h => hp (List.mem_cons_of_mem x h)
    rw [criticalMajoranaMonomial_cons,List.length_cons,← Matrix.mul_assoc (criticalMajorana p),
      criticalMajorana_swap hp₁,Matrix.neg_mul,Matrix.mul_assoc,ih hp₂,
      Matrix.mul_smul,← neg_smul, pow_succ',neg_mul,one_mul,Matrix.mul_assoc]

private theorem criticalMajorana_monomial_swap_odd {L : ℕ} (p : Fin L × Bool)
    (w : List (Fin L × Bool)) (hp : p ∉ w) (hw : Odd w.length) :
    criticalMajorana p * criticalMajoranaMonomial w =
      -(criticalMajoranaMonomial w * criticalMajorana p) := by
  rw [criticalMajorana_monomial_swap _ _ hp,hw.neg_one_pow,neg_one_smul]

private theorem criticalMajorana_trace_eq_zero_of_conj {L : ℕ} (p : Fin L × Bool)
    (A : Matrix (Bits L) (Bits L) ℂ) (h : criticalMajorana p * A * criticalMajorana p = -A) :
    trace A = 0 := by
  have htr := congrArg trace h
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,criticalMajorana_sq,one_mul,Matrix.trace_neg] at htr
  linear_combination (1/2 : ℂ) * htr

private theorem criticalMajorana_not_mem_odd {L : ℕ} (w : List (Fin L × Bool))
    (hdup : w.Nodup) (hw : Odd w.length) : ∃ p : Fin L × Bool, p ∉ w := by
  classical
  by_contra! h
  have hset : w.toFinset = Finset.univ := by
    ext p
    simp [h p]
  have hcard : w.length = 2*L := by
    rw [← List.toFinset_card_of_nodup hdup,hset,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool,mul_comm]
  obtain ⟨k,hk⟩ := hw
  omega

/-- Every nonempty product of distinct Majoranas has trace zero. -/
theorem criticalMajoranaMonomial_trace_zero {L : ℕ}
    (w : List (Fin L × Bool)) (hdup : w.Nodup) (h₀ : w ≠ []) :
    trace (criticalMajoranaMonomial w) = 0 := by
  by_cases hw : Odd w.length
  · obtain ⟨p,hp⟩ := criticalMajorana_not_mem_odd w hdup hw
    apply criticalMajorana_trace_eq_zero_of_conj p
    rw [criticalMajorana_monomial_swap_odd _ _ hp hw,Matrix.neg_mul,Matrix.mul_assoc,
      criticalMajorana_sq,mul_one]
  · cases w with
    | nil => exact False.elim (h₀ rfl)
    | cons p w =>
      have hp : p ∉ w := (List.nodup_cons.mp hdup).1
      have ht : Odd w.length := by
        simpa only [List.length_cons,Nat.odd_add_one,not_not] using hw
      apply criticalMajorana_trace_eq_zero_of_conj p
      rw [criticalMajoranaMonomial_cons,← Matrix.mul_assoc,criticalMajorana_sq,one_mul,
        criticalMajorana_monomial_swap_odd _ _ hp ht,neg_neg]

end CornerActualScan
end IsingInAField
