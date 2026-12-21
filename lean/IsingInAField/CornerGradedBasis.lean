import IsingInAField.CornerBasisMatrix
import IsingInAField.CornerScanLeadingDiagonal

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]

/-- The physical corner matrix conjugated by the tensor basis factor. -/
noncomputable def gradedCornerMatrix (hN : 0 < N) (q r : K)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K) :
    Matrix (Bits N) (Bits N) (MvPolynomial (V N) K) :=
  let W := cornerBasisMatrix N q r
  W.map C * cornerMatrix hN site edge * Wᵀ.map C

private theorem exterior_map_C (A : Matrix (Bits N) (Bits N) K) (F G : ScanFamily N n) :
    cornerExteriorMatrix (n := n) (A.map (C : K →+* MvPolynomial (V N) K)) F G =
      C (cornerExteriorMatrix (n := n) A F G) := by
  change ((A.submatrix F.embedding G.embedding).map C).det = _
  exact ((C : K →+* MvPolynomial (V N) K).map_det _).symm

private theorem exterior_transpose (A : Matrix (Bits N) (Bits N) K) (F G : ScanFamily N n) :
    cornerExteriorMatrix (n := n) Aᵀ F G = cornerExteriorMatrix (n := n) A G F := by
  change ((A.submatrix G.embedding F.embedding)ᵀ).det = _
  exact Matrix.det_transpose _

/-- At the physical minimum degree, the basis change multiplies each
surviving exterior coefficient by the square of its principal entry. -/
theorem coeff_gradedCornerMatrix_minimum (hN : 0 < N) (q r : K)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K)
    (S T : ScanFamily N n) (d : V N →₀ ℕ)
    (hd : (∑ v : V N, d v) = cornerFiniteMinimumWeight (Fintype.card n) N) :
    coeff d (cornerExteriorMatrix (n := n) (gradedCornerMatrix hN q r site edge) S T) =
      if S = T then
        (∏ i : n, r^(cornerCutBitSet (S.embedding i)).card)^2 *
          coeff d (cornerExteriorMatrix (n := n) (cornerMatrix hN site edge) S S)
      else 0 := by
  classical
  let W := cornerBasisMatrix N q r
  let A := cornerMatrix hN site edge
  let w (F G : ScanFamily N n) := cornerExteriorMatrix (n := n) W F G
  let c (F G : ScanFamily N n) := coeff d (cornerExteriorMatrix (n := n) A F G)
  have hsum :
      coeff d (cornerExteriorMatrix (n := n) (gradedCornerMatrix hN q r site edge) S T) =
        ∑ G : ScanFamily N n, ∑ F : ScanFamily N n, w S F * c F G * w T G := by
    unfold gradedCornerMatrix
    rw [cornerExteriorMatrix_mul, cornerExteriorMatrix_mul, Matrix.mul_apply, coeff_sum]
    have coeff_mul_C (p : MvPolynomial (V N) K) (a : K) :
        coeff d (p * C a) = coeff d p * a := by
      rw [mul_comm p, coeff_C_mul, mul_comm a]
    simp_rw [Matrix.mul_apply, exterior_map_C, exterior_transpose, Finset.sum_mul,
      coeff_sum, coeff_mul_C, coeff_C_mul]
    rfl
  rw [hsum]
  have hzero (F G : ScanFamily N n) (h : c F G ≠ 0) :
      F = G ∧ IsMinimumCornerFamily N (cornerFamilyOfBits F.embedding) :=
    cornerExteriorMatrix_leading_diagonal hN site edge F G d hd h
  have hvanish (F G : ScanFamily N n) (h : ¬ (S = F ∧ T = G)) :
      w S F * c F G * w T G = 0 := by
    by_cases hc : c F G = 0
    · simp [hc]
    · obtain ⟨rfl,hG⟩ := hzero F G hc
      by_cases hS : S = F
      · have hT : T ≠ F := fun ht => h ⟨hS,ht⟩
        have hw : w T F = 0 :=
          cornerExteriorMatrix_basis_eq_zero_off_downwardClosed q r T F hG.downwardClosed hT
        rw [hw,mul_zero]
      · have hw : w S F = 0 :=
          cornerExteriorMatrix_basis_eq_zero_off_downwardClosed q r S F hG.downwardClosed hS
        rw [hw,zero_mul,zero_mul]
  rw [Finset.sum_eq_single T]
  · rw [Finset.sum_eq_single S]
    · by_cases hST : S = T
      · subst T
        simp [w,c,A,W,cornerExteriorMatrix_basis_diagonal, pow_two]
        ring
      · have hc : c S T = 0 := Classical.byContradiction fun h => hST (hzero S T h).1
        simp [hST,hc]
    · intro F _ hFS
      exact hvanish F T (fun h => hFS h.1.symm)
    · simp
  · intro G _ hGT
    exact Finset.sum_eq_zero (fun F _ => hvanish F G (fun h => hGT h.2.symm))
  · simp

end CornerActualScan
end IsingInAField
