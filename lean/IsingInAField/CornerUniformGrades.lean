import IsingInAField.CornerClosedLeadingCoefficient
import Mathlib.Algebra.Polynomial.Div

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Replace every site activity by the single polynomial variable X. -/
noncomputable def cornerUniformActivityHom (N : ℕ) : MvPolynomial (V N) K →+* Polynomial K :=
  eval₂Hom Polynomial.C (fun _ => Polynomial.X)

/-- An activity monomial of multivariate total degree d becomes X^d. -/
theorem cornerUniformActivityHom_monomial (d : V N →₀ ℕ) (c : K) :
    cornerUniformActivityHom N (monomial d c) =
      Polynomial.monomial (∑ v : V N, d v) c := by
  classical
  rw [cornerUniformActivityHom,eval₂Hom_monomial,Finsupp.prod,Finset.prod_pow_eq_pow_sum,
    Polynomial.C_mul_X_pow_eq_monomial]
  rw [show (∑ v ∈ d.support, d v) = (∑ v : V N, d v) from
    Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)]

private theorem coeff_uniform_sum (p : MvPolynomial (V N) K) (k : ℕ) :
    (cornerUniformActivityHom N p).coeff k =
      ∑ d ∈ p.support, if k = ∑ v : V N, d v then coeff d p else 0 := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum,Polynomial.finset_sum_coeff,cornerUniformActivityHom_monomial,Polynomial.coeff_monomial,eq_comm]

/-- The actual one-variable matrix A_N with fixed plus exterior on the
two outer sides and tensor factors W on the two open sides. -/
noncomputable def cornerUniformGradedMatrix (N : ℕ) (q r : K) :
    Matrix (Bits (N+1)) (Bits (N+1)) (Polynomial K) :=
  (gradedCornerMatrix (Nat.succ_pos N) q r (cornerPlusExteriorSite q)
    (fun _ _ => cornerSpinBond q)).map (cornerUniformActivityHom (N+1))

private theorem exterior_uniform (A : Matrix (Bits N) (Bits N) (MvPolynomial (V N) K))
    (S T : ScanFamily N n) :
    cornerExteriorMatrix (n := n) (A.map (cornerUniformActivityHom N)) S T =
      cornerUniformActivityHom N (cornerExteriorMatrix (n := n) A S T) := by
  change ((A.submatrix S.embedding T.embedding).map (cornerUniformActivityHom N)).det = _
  exact ((cornerUniformActivityHom N).map_det _).symm

private theorem coeff_gradedCornerMatrix_below (hN : 0 < N)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K)
    (q r : K) (S T : ScanFamily N n) (d : V N →₀ ℕ)
    (hd : (∑ v : V N, d v) < cornerFiniteMinimumWeight (Fintype.card n) N) :
    coeff d (cornerExteriorMatrix (n := n) (gradedCornerMatrix hN q r site edge) S T) = 0 := by
  classical
  have hbase (S T : ScanFamily N n) :
      coeff d (cornerExteriorMatrix (n := n) (cornerMatrix hN site edge) S T) = 0 := by
    apply Classical.byContradiction
    intro hn
    exact (not_le_of_lt hd) (cornerMatrix_minor_activity_bound hN S.embedding T.embedding site edge d hn).1
  have hmap (B : Matrix (Bits N) (Bits N) K) (F G : ScanFamily N n) :
      cornerExteriorMatrix (n := n) (B.map (C : K →+* MvPolynomial (V N) K)) F G =
        C (cornerExteriorMatrix (n := n) B F G) := by
    change ((B.submatrix F.embedding G.embedding).map C).det = _
    exact ((C : K →+* MvPolynomial (V N) K).map_det _).symm
  have hC (p : MvPolynomial (V N) K) (c : K) :
      coeff d (p * C c) = coeff d p * c := by rw [mul_comm p,coeff_C_mul,mul_comm c]
  unfold gradedCornerMatrix
  rw [cornerExteriorMatrix_mul,cornerExteriorMatrix_mul,Matrix.mul_apply,coeff_sum]
  simp_rw [Matrix.mul_apply, hmap, Finset.sum_mul,coeff_sum,hC,coeff_C_mul,hbase,mul_zero,zero_mul,
    Finset.sum_const_zero]

open Classical in
/-- The physical uniform corner exterior coefficient vanishes below the
minimum, and at the minimum it is the paper's product over the family. -/
theorem coeff_cornerUniformGradedMatrix_le_minimum (q r : K) (hq : q ≠ 0)
    (hr : r^2 = 1-q^2) (S T : ScanFamily (N+1) n) (k : ℕ)
    (hk : k ≤ cornerFiniteMinimumWeight (Fintype.card n) (N+1)) :
    (cornerExteriorMatrix (n := n) (cornerUniformGradedMatrix N q r) S T).coeff k =
      if k = cornerFiniteMinimumWeight (Fintype.card n) (N+1) ∧ S = T ∧
        IsMinimumCornerFamily (N+1) (cornerFamilyOfBits S.embedding)
      then ∏ s : n, cornerLeadingWeight q (S.embedding s) else 0 := by
  classical
  let E := cornerFiniteMinimumWeight (Fintype.card n) (N+1)
  let site := (cornerPlusExteriorSite q : V (N+1) → Bool → K)
  let edge : V (N+1) → V (N+1) → Bool → Bool → K := fun _ _ => cornerSpinBond q
  let G := gradedCornerMatrix (Nat.succ_pos N) q r site edge
  let p := cornerExteriorMatrix (n := n) G S T
  change (cornerExteriorMatrix (n := n) (G.map (cornerUniformActivityHom (N+1))) S T).coeff k = _
  rw [exterior_uniform,coeff_uniform_sum]
  change (∑ d ∈ p.support, if k = ∑ v : V (N+1), d v then coeff d p else 0) = _
  rcases lt_or_eq_of_le hk with hlt | he
  · rw [if_neg (fun h => hlt.ne h.1)]
    apply Finset.sum_eq_zero
    intro d _
    split_ifs with hd
    · exact coeff_gradedCornerMatrix_below _ _ _ q r S T d (hd ▸ hlt)
    · rfl
  · subst k
    have hvanish (d : V (N+1) →₀ ℕ) (hd : E = ∑ v : V (N+1), d v) (hn : coeff d p ≠ 0) :
        S = T ∧ IsMinimumCornerFamily (N+1) (cornerFamilyOfBits S.embedding) ∧
          d = cornerFamilyExponent S := by
      have hcoeff := coeff_gradedCornerMatrix_minimum (Nat.succ_pos N) q r site edge S T d hd.symm
      change coeff d p = _ at hcoeff
      have hST : S = T := by
        apply Classical.byContradiction
        intro hh
        exact hn (hcoeff.trans (if_neg hh))
      subst T
      rw [if_pos rfl] at hcoeff
      have hc : coeff d (cornerExteriorMatrix (n := n)
          (cornerMatrix (Nat.succ_pos N) site edge) S S) ≠ 0 := by
        intro hz
        exact hn (by rw [hcoeff,hz,mul_zero])
      exact ⟨rfl,(cornerExteriorMatrix_leading_diagonal _ _ _ S S d hd.symm hc).2,
        eq_cornerFamilyExponent_of_minimum_coeff _ _ _ S S d hd.symm hc⟩
    by_cases hST : S = T ∧ IsMinimumCornerFamily (N+1) (cornerFamilyOfBits S.embedding)
    · rw [if_pos ⟨rfl,hST⟩]
      obtain ⟨rfl,hS⟩ := hST
      have hdeg : (∑ v : V (N+1), cornerFamilyExponent S v) = E := by
        rw [sum_cornerFamilyExponent,hS.2]
        simp [E,cornerFamilyOfBits]
      have hexact : coeff (cornerFamilyExponent S) p =
          ∏ s : n, cornerLeadingWeight q (S.embedding s) :=
        coeff_gradedCornerMatrix_plusExterior_minimum q r hq hr S hS
      rw [Finset.sum_eq_single (cornerFamilyExponent S)]
      · rw [if_pos hdeg.symm,hexact]
      · intro d _ hd
        split_ifs with he
        · apply Classical.byContradiction
          intro hn
          exact hd (hvanish d he hn).2.2
        · rfl
      · intro hmem
        rw [if_pos hdeg.symm]
        exact not_mem_support_iff.mp hmem
    · rw [if_neg fun h => hST h.2]
      apply Finset.sum_eq_zero
      intro d _
      split_ifs with he
      · apply Classical.byContradiction
        intro hn
        exact hST ⟨(hvanish d he hn).1,(hvanish d he hn).2.1⟩
      · rfl

open Classical in
/-- The entrywise remainder in the paper's exterior-grade formula is
divisible by the next power of the uniform activity variable. -/
theorem cornerUniformGradedMatrix_exterior_grade (q r : K) (hq : q ≠ 0)
    (hr : r^2 = 1-q^2) (S T : ScanFamily (N+1) n) :
    let E := cornerFiniteMinimumWeight (Fintype.card n) (N+1)
    Polynomial.X^(E+1) ∣
      cornerExteriorMatrix (n := n) (cornerUniformGradedMatrix N q r) S T -
        Polynomial.monomial E (if S = T ∧ IsMinimumCornerFamily (N+1)
          (cornerFamilyOfBits S.embedding) then ∏ s : n, cornerLeadingWeight q (S.embedding s) else 0) := by
  classical
  dsimp only
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub,Polynomial.coeff_monomial,
    coeff_cornerUniformGradedMatrix_le_minimum q r hq hr S T k (by omega)]
  by_cases h : k = cornerFiniteMinimumWeight (Fintype.card n) (N+1)
  · simp [h]
  · simp [h,Ne.symm h]

end CornerActualScan
end IsingInAField
