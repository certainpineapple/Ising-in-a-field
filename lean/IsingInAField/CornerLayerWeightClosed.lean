import IsingInAField.CornerLayerBondCounts

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {K : Type*} [Field K]

/-- The interaction statistic b(I), with an occupied pair between
zero-based layers i and i+1 contributing i+1. -/
def cornerAdjacentIndexWeight (s : Bits (N+1)) : ℕ :=
  ∑ i : Fin N, if s i.castSucc && s i.succ then i.val+1 else 0

private theorem sum_layerEndpointExponent (s : Bits (N+1)) :
    2*(N+1) * bitOccupation (s (Fin.last N)) +
        (∑ i : Fin N, 2*(i.val+1) * (bitOccupation (s i.castSucc) + bitOccupation (s i.succ))) =
      2 * oddSubsetWeight (cornerCutBitSet s) := by
  let a (i : Fin (N+1)) := 2*(i.val+1) * bitOccupation (s i)
  let b (i : Fin (N+1)) := 2*i.val * bitOccupation (s i)
  have h1 : a (Fin.last N) + (∑ i : Fin N, a i.castSucc) = ∑ i : Fin (N+1), a i := by
    rw [Fin.sum_univ_castSucc,add_comm]
  have h2 : (∑ i : Fin N, b i.succ) = ∑ i : Fin (N+1), b i := by
    rw [Fin.sum_univ_succ]
    simp [b]
  have h3 : (∑ i : Fin (N+1), (a i + b i)) = 2 * oddSubsetWeight (cornerCutBitSet s) := by
    rw [oddSubsetWeight_cornerCutBitSet,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [a,b,cornerCutBitExponent_apply,bitOccupation]
    ring
  have hh (i : Fin N) : 2*(i.val+1) *
      (bitOccupation (s i.castSucc) + bitOccupation (s i.succ)) = a i.castSucc + b i.succ := by
    simp [Nat.mul_add,a,b]
  simp_rw [hh]
  rw [Finset.sum_add_distrib]
  change a (Fin.last N) + _ = _
  rw [← add_assoc,h1,h2,← Finset.sum_add_distrib,h3]

/-- Evaluation of the actual inter-layer and exterior bond factors in the
paper's two statistics e(I) and b(I). -/
theorem cornerLayerSpinWeight_closed (q : K) (hq : q ≠ 0) (s : Bits (N+1)) :
    cornerLayerSpinWeight (cornerPlusExteriorSite q) q s =
      q^(2*oddSubsetWeight (cornerCutBitSet s)) *
        ((q^2)⁻¹)^(2*cornerAdjacentIndexWeight s) := by
  rw [cornerLayerSpinWeight_plusExterior]
  let u := (q^2)⁻¹
  have hlast : (cornerSpinBond q (s (Fin.last N)) false)^(2*(N+1)) =
      q^(2*(N+1) * bitOccupation (s (Fin.last N))) := by
    cases hs : s (Fin.last N) <;> simp [hs,cornerSpinBond,bitOccupation]
  have hlocal (i : Fin N) :
      (cornerSpinBond q (s i.castSucc) (s i.succ))^(2*(i.val+1)) =
        q^(2*(i.val+1)*(bitOccupation (s i.castSucc) + bitOccupation (s i.succ))) *
          u^(2*(if s i.castSucc && s i.succ then i.val+1 else 0)) := by
    rw [cornerSpinBond_endpoint_split q hq, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      ← pow_add, ← Nat.add_mul, Nat.mul_comm _ (2*(i.val+1))]
    by_cases hs : (s i.castSucc && s i.succ) = true <;> simp [hs,u,bitOccupation]
  simp_rw [hlast,hlocal,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Finset.mul_sum]
  rw [← mul_assoc,← pow_add,sum_layerEndpointExponent]
  rfl

end CornerActualScan
end IsingInAField
