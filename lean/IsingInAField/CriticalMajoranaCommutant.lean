import IsingInAField.CriticalMajoranaTrace

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private noncomputable abbrev criticalComplexX {L : ℕ} (j : Fin L) :
    Matrix (Bits L) (Bits L) ℂ := (criticalXSite j).map Complex.ofRealHom

private theorem criticalComplexX_sq {L : ℕ} (j : Fin L) :
    criticalComplexX j * criticalComplexX j = 1 := by
  have hX : criticalPauliX * criticalPauliX = 1 := by
    ext a b
    cases a <;> cases b <;>
      simp [criticalPauliX,Matrix.mul_apply,Fintype.sum_bool,Matrix.one_apply]
  have h : criticalXSite j * criticalXSite j = 1 := by
    rw [criticalXSite,cornerBitTensor_mul,← cornerBitTensor_one L]
    apply congrArg cornerBitTensor
    funext i
    split_ifs <;> simp [hX]
  change Complex.ofRealHom.mapMatrix (criticalXSite j) *
    Complex.ofRealHom.mapMatrix (criticalXSite j) = 1
  rw [← map_mul,h,map_one]

private theorem criticalComplexX_update {L : ℕ} (s : Bits L) (j : Fin L) :
    criticalComplexX j s (Function.update s j (!s j)) = 1 := by
  simp only [criticalComplexX,Matrix.map_apply,criticalXSite,cornerBitTensor,Matrix.of_apply,map_prod]
  apply Finset.prod_eq_one
  intro i _
  by_cases h : i = j
  · subst i
    cases hb : s j <;> simp [criticalPauliX,hb]
  · simp [h,Function.update_of_ne,Matrix.one_apply]

private theorem criticalMajorana_commutes_all_X (n : ℕ)
    (Q : Matrix (Bits (n+1)) (Bits (n+1)) ℂ)
    (hQ : ∀ p, Commute Q (criticalMajorana p)) (j : Fin (n+1)) :
    Commute Q (criticalComplexX j) := by
  have h (i : ℕ) (hi : i < n+1) : Commute Q (criticalComplexX (⟨i,hi⟩ : Fin (n+1))) := by
    induction i with
    | zero =>
      change Commute Q ((criticalXSite (0 : Fin (n+1))).map Complex.ofRealHom)
      rw [← criticalMajorana_eq_XZero]
      exact hQ _
    | succ i ih =>
      let a : Fin (n+1) := ⟨i, by omega⟩
      let b : Fin (n+1) := ⟨i+1,hi⟩
      have hA : Commute Q (criticalComplexX a) := ih a.isLt
      have hP := ((hQ (a,true)).mul_right (hQ (b,false))).smul_right (-Complex.I)
      rw [criticalMajorana_eq_XX_interior a b rfl] at hP
      change Commute Q (criticalComplexX a * criticalComplexX b) at hP
      have hAll := hA.mul_right hP
      rw [← Matrix.mul_assoc,criticalComplexX_sq,one_mul] at hAll
      exact hAll
  exact h j.val j.isLt

private theorem criticalMajorana_commutes_diagonal {L : ℕ}
    (Q : Matrix (Bits L) (Bits L) ℂ) (hQ : ∀ p, Commute Q (criticalMajorana p)) :
    Q = diagonal (fun a => Q a a) := by
  ext a b
  by_cases h : a = b
  · subst b
    simp
  · obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := not_forall.mp (fun eq => h (funext eq))
    have hZ := ((hQ (j,false)).mul_right (hQ (j,true))).smul_right (-Complex.I)
    rw [criticalMajorana_eq_ZSite] at hZ
    have hD : (criticalZSite j).map Complex.ofRealHom = diagonal (fun s : Bits L =>
        (chainSpin (s j) : ℂ)) := by
      ext s t
      by_cases hst : s = t <;> simp [criticalZSite,Matrix.diagonal_apply,hst]
    change Q * _ = _ * Q at hZ
    rw [hD] at hZ
    have he := congrFun (congrFun hZ a) b
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at he
    have hDiff : (chainSpin (b j) : ℂ) - (chainSpin (a j) : ℂ) ≠ 0 := by
      cases ha : a j <;> cases hb : b j <;> norm_num [chainSpin,ha,hb] at hj ⊢
    have hZero : Q a b * ((chainSpin (b j) : ℂ) - (chainSpin (a j) : ℂ)) = 0 := by
      linear_combination he
    rw [Matrix.diagonal_apply,if_neg h]
    exact (mul_eq_zero.mp hZero).resolve_right hDiff

private theorem criticalMajorana_commutes_update {L : ℕ}
    (Q : Matrix (Bits L) (Bits L) ℂ) (hD : Q = diagonal (fun a => Q a a))
    (j : Fin L) (hX : Commute Q (criticalComplexX j)) (s : Bits L) (b : Bool) :
    Q s s = Q (Function.update s j b) (Function.update s j b) := by
  by_cases h : b = s j
  · subst b
    simp
  · have hb : b = !s j := by cases hs : s j <;> cases b <;> simp [hs] at h ⊢
    subst b
    have hx := hX.eq
    nth_rw 1 [hD] at hx
    -- Replace the second copy of Q by the same diagonal without rewriting its entries.
    have hx' : diagonal (fun a => Q a a) * criticalComplexX j =
        criticalComplexX j * diagonal (fun a => Q a a) := hx.trans
      (congrArg (criticalComplexX j * ·) hD)
    have he := congrFun (congrFun hx' s) (Function.update s j (!s j))
    simpa only [Matrix.diagonal_mul,Matrix.mul_diagonal,criticalComplexX_update,mul_one,one_mul] using he

/-- A matrix commuting with every Jordan–Wigner generator is scalar.
Local Z forces a diagonal, and local X connects all spin configurations. -/
theorem criticalMajorana_commutant_scalar (n : ℕ)
    (Q : Matrix (Bits (n+1)) (Bits (n+1)) ℂ)
    (hQ : ∀ p, Commute Q (criticalMajorana p)) : ∃ c : ℂ, Q = c • 1 := by
  let z : Bits (n+1) := fun _ => false
  refine ⟨Q z z,?_⟩
  have hD := criticalMajorana_commutes_diagonal Q hQ
  have hconst (a b : Bits (n+1)) : Q a a = Q b b := by
    let v (t : Finset (Fin (n+1))) (i : Fin (n+1)) := if i ∈ t then b i else a i
    have hstep (t : Finset (Fin (n+1))) : Q a a = Q (v t) (v t) := by
      induction t using Finset.induction_on with
      | empty => simp [v]
      | insert j t hj ih =>
        have hupdate : v (insert j t) = Function.update (v t) j (b j) := by
          funext i
          by_cases h : i = j
          · subst i
            simp [v]
          · simp [v,h,Function.update_of_ne]
        rw [hupdate,← criticalMajorana_commutes_update Q hD j
          (criticalMajorana_commutes_all_X n Q hQ j)]
        exact ih
    simpa [v] using hstep Finset.univ
  ext a b
  have hh := congrFun (congrFun hD a) b
  rw [hh]
  by_cases h : a = b
  · subst b
    simpa [Matrix.one_apply,smul_eq_mul] using hconst a z
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]

end CornerActualScan
end IsingInAField
