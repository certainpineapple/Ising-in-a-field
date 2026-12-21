import IsingInAField.CriticalMajoranaCommutant

open Matrix
open scoped ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- Equal conjugation on the Jordan–Wigner generators identifies an
invertible implementing matrix up to one scalar. -/
theorem criticalMajorana_same_conjugation_scalar (n : ℕ)
    (A B : Matrix (Bits (n+1)) (Bits (n+1)) ℂ)
    (hA : IsUnit A.det) (hB : IsUnit B.det)
    (h : ∀ p, A * criticalMajorana p * A⁻¹ = B * criticalMajorana p * B⁻¹) :
    ∃ c : ℂ, A = c • B := by
  have hc (p : Fin (n+1) × Bool) : Commute (B⁻¹*A) (criticalMajorana p) := by
    let G := criticalMajorana p
    change (B⁻¹*A)*G = G*(B⁻¹*A)
    calc
      _ = B⁻¹ * ((A*G*A⁻¹)*A) := by
        rw [Matrix.mul_assoc B⁻¹ A G, Matrix.mul_assoc (A*G) A⁻¹ A,
          Matrix.nonsing_inv_mul A hA,mul_one]
      _ = B⁻¹ * ((B*G*B⁻¹)*A) := by rw [show A*G*A⁻¹ = B*G*B⁻¹ from h p]
      _ = _ := by
        rw [Matrix.mul_assoc (B*G) B⁻¹ A, ← Matrix.mul_assoc B⁻¹ (B*G) (B⁻¹*A),
          Matrix.nonsing_inv_mul_cancel_left B G hB]
  obtain ⟨c,hc⟩ := criticalMajorana_commutant_scalar n (B⁻¹*A) hc
  refine ⟨c,?_⟩
  calc
    _ = B*(B⁻¹*A) := by rw [Matrix.mul_nonsing_inv_cancel_left B A hB]
    _ = _ := by rw [hc,Matrix.mul_smul,mul_one]

private theorem criticalPosDef_entry_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (h : A.PosDef) (i : ι) :
    0 < (A i i).re := by
  let v : ι → ℂ := Pi.single i 1
  have hv : v ≠ 0 := by
    intro he
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congrFun he i)
  have hq := h.re_dotProduct_pos hv
  have hs : star v = v := by
    funext j
    by_cases hj : j = i <;> simp [v,Pi.single_apply,hj]
  rw [hs] at hq
  simpa [v,Matrix.mulVec_single_one,single_dotProduct] using hq

private theorem criticalHermitian_entry_real {ι : Type*}
    {A : Matrix ι ι ℂ} (h : A.IsHermitian) (i : ι) : (A i i).im = 0 := by
  have he := congrArg Complex.im (congrFun (congrFun h i) i)
  simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_im] at he
  linarith

/-- Among positive definite determinant-one matrices, the generator
conjugation fixes the scalar as well. -/
theorem criticalMajorana_same_conjugation_eq (n : ℕ)
    (A B : Matrix (Bits (n+1)) (Bits (n+1)) ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (hAd : A.det = 1) (hBd : B.det = 1)
    (h : ∀ p, A * criticalMajorana p * A⁻¹ = B * criticalMajorana p * B⁻¹) :
    A = B := by
  obtain ⟨c,hc⟩ := criticalMajorana_same_conjugation_scalar n A B
    (by rw [hAd]; exact isUnit_one) (by rw [hBd]; exact isUnit_one) h
  let i : Bits (n+1) := fun _ => false
  have ha := criticalPosDef_entry_pos hA i
  have hb := criticalPosDef_entry_pos hB i
  have hai := criticalHermitian_entry_real hA.isHermitian i
  have hbi := criticalHermitian_entry_real hB.isHermitian i
  have he := congrFun (congrFun hc i) i
  change A i i = c * B i i at he
  have hcr : 0 < c.re := by
    rw [he,Complex.mul_re,hbi,mul_zero,sub_zero] at ha
    exact pos_of_mul_pos_left ha hb.le
  have hci : c.im = 0 := by
    rw [he,Complex.mul_im,hbi,mul_zero,zero_add] at hai
    exact (mul_eq_zero.mp hai).resolve_right (ne_of_gt hb)
  have hp : c^(Fintype.card (Bits (n+1))) = 1 := by
    rw [hc,Matrix.det_smul,hBd,mul_one] at hAd
    exact hAd
  have hr : (c.re : ℂ) = c := Complex.ext rfl (by simpa using hci.symm)
  rw [← hr,← Complex.ofReal_pow,← Complex.ofReal_one] at hp
  have hr₁ : c.re = 1 := (pow_eq_one_iff_of_nonneg hcr.le Fintype.card_ne_zero).mp
    (Complex.ofReal_injective hp)
  rw [hc,← hr,hr₁,Complex.ofReal_one,one_smul]

end CornerActualScan
end IsingInAField
