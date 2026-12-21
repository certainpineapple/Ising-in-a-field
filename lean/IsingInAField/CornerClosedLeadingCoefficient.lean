import IsingInAField.CornerLayerWeightClosed
import IsingInAField.CornerGradedBasis

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The manuscript's c(I) = α^e(I) Y^(-2b(I)), for Y=q² and
α=q²(1-q²). The exponent convention is zero-based in the bit strings. -/
def cornerLeadingWeight (q : K) (s : Bits (N+1)) : K :=
  (q^2 * (1-q^2))^(oddSubsetWeight (cornerCutBitSet s)) *
    ((q^2)⁻¹)^(2*cornerAdjacentIndexWeight s)

private theorem card_cornerCutBitSet_eq_sum (s : Bits (N+1)) :
    (cornerCutBitSet s).card = ∑ i : Fin (N+1), bitOccupation (s i) := by
  rw [cornerCutBitSet,Finset.card_map,Finset.card_eq_sum_ones,Finset.sum_filter]
  rfl

private theorem cornerBasis_mul_updateWeights (q r : K) (hr : r^2 = 1-q^2)
    (s : Bits (N+1)) :
    (r^(cornerCutBitSet s).card * r^(cornerCutBitSet s).card) *
      (∏ i : Fin (N+1), if s i then (1-q^2)^(cornerLayerWidth i.val-1) else 1) =
      (1-q^2)^(oddSubsetWeight (cornerCutBitSet s)) := by
  let d (i : Fin (N+1)) := (cornerLayerWidth i.val-1)*bitOccupation (s i)
  have hpart (i : Fin (N+1)) :
      (if s i then (1-q^2)^(cornerLayerWidth i.val-1) else 1) = (1-q^2)^d i := by
    cases h : s i <;> simp [d,h,bitOccupation]
  have hE : (cornerCutBitSet s).card + (∑ i : Fin (N+1), d i) =
      oddSubsetWeight (cornerCutBitSet s) := by
    rw [card_cornerCutBitSet_eq_sum,← Finset.sum_add_distrib,oddSubsetWeight_cornerCutBitSet]
    apply Finset.sum_congr rfl
    intro i _
    rw [cornerCutBitExponent_apply]
    cases h : s i <;> simp [h,d,bitOccupation,cornerLayerWidth,Nat.add_comm]
  simp_rw [hpart, Finset.prod_pow_eq_pow_sum]
  rw [← mul_pow,← pow_two,hr,← pow_add,hE]

/-- The exact coefficient of the physical corner exterior matrix after
the basis change, at the layer exponent of a minimizing family. -/
theorem coeff_gradedCornerMatrix_plusExterior_minimum (q r : K) (hq : q ≠ 0)
    (hr : r^2 = 1-q^2) (S : ScanFamily (N+1) n)
    (hS : IsMinimumCornerFamily (N+1) (cornerFamilyOfBits S.embedding)) :
    coeff (cornerFamilyExponent S) (cornerExteriorMatrix (n := n)
      (gradedCornerMatrix (Nat.succ_pos N) q r (cornerPlusExteriorSite q)
        (fun _ _ => cornerSpinBond q)) S S) =
      ∏ s : n, cornerLeadingWeight q (S.embedding s) := by
  classical
  have hdeg : (∑ v : V (N+1), cornerFamilyExponent S v) =
      cornerFiniteMinimumWeight (Fintype.card n) (N+1) := by
    rw [sum_cornerFamilyExponent,hS.2]
    simp [cornerFamilyOfBits]
  rw [coeff_gradedCornerMatrix_minimum _ _ _ _ _ S S _ hdeg, if_pos rfl,
    coeff_cornerMatrix_minimum_spinBond _ _ q hq S hS]
  simp_rw [cornerLayerSpinWeight_closed q hq]
  rw [pow_two,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  let a := (S.embedding s)
  let w := r^(cornerCutBitSet a).card
  let d := ∏ i : Fin (N+1), if a i then (1-q^2)^(cornerLayerWidth i.val-1) else 1
  let e := oddSubsetWeight (cornerCutBitSet a)
  let b := cornerAdjacentIndexWeight a
  change (w*w)*(q^(2*e)*(q^2)⁻¹^(2*b)*d) = cornerLeadingWeight q a
  calc
    _ = q^(2*e)*(w*w*d)*(q^2)⁻¹^(2*b) := by ring
    _ = _ := by
      rw [cornerBasis_mul_updateWeights q r hr a,pow_mul,cornerLeadingWeight,mul_pow]

end CornerActualScan
end IsingInAField
