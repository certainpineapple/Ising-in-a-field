import IsingInAField.CornerActualScan
import IsingInAField.CornerCauchyBinet

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {K : Type*} [CommRing K]

/-- The exponent contribution of one Boolean incoming bit. -/
def bitOccupation (b : Bool) : ℕ := if b then 1 else 0

private theorem rename_det_C {n W : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n K) :
    (D.map (C : K →+* MvPolynomial W K)).det = C D.det :=
  ((C : K →+* MvPolynomial W K).map_det D).symm

/-- A determinant whose individual columns carry monomial factors has
the sum of those factors' exponents, with the scalar determinant as
coefficient. -/
theorem det_column_monomials {n W : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n K) (e : n → W →₀ ℕ) :
    (Matrix.of fun i j => C (D i j) * monomial (e j) 1).det =
      monomial (∑ j, e j) D.det := by
  calc
    _ = (∏ j, monomial (e j) 1) * (D.map (C : K →+* MvPolynomial W K)).det := by
      simpa [mul_comm] using
        (Matrix.det_mul_row (fun j => (monomial (e j) (1 : K))) (D.map (C : K →+* MvPolynomial W K)))
    _ = _ := by rw [rename_det_C, ← monomial_sum_one, mul_comm, C_mul_monomial, mul_one]

/-- At a concrete scan move the new vertex is the sole activity variable
appearing in a step entry. The remaining factors are its scalar site
weight and the charged physical edge weights. -/
theorem physicalScanStep_eq_scalar_mul_monomial {a c : ℕ → ℕ}
    (h : CornerFiniteMove N a c) (site : V N → Bool → K)
    (edge : V N → V N → Bool → Bool → K) :
    ∃ (i : Fin N) (hc : IsCornerCut c) (D : Matrix (Bits N) (Bits N) K),
      c i.val = a i.val + 1 ∧ (∀ j < N, j ≠ i.val → c j = a j) ∧
      (∀ x y j, a j.val = c j.val → x j ≠ y j → D x y = 0) ∧
      ∀ x y, physicalScanStep a c site edge x y =
        C (D x y) * monomial (Finsupp.single (finiteCornerCutPoint hc i)
          (bitOccupation (y i))) 1 := by
  classical
  obtain ⟨i,hc,hi,hrest,hnew,hvis⟩ := h.visited_insert
  let v := finiteCornerCutPoint hc i
  let D : Matrix (Bits N) (Bits N) K := Matrix.of fun x y =>
    if ∀ j : Fin N, a j.val = c j.val → x j = y j then
      site v (y i) * ∏ e ∈ SDiff.sdiff (finiteCornerVisitedEdges N c) (finiteCornerVisitedEdges N a),
        edge e.1 e.2 (stepSpin a x y e.1) (stepSpin a x y e.2)
    else 0
  refine ⟨i,hc,D,hi,hrest,?_,?_⟩
  · intro x y j he hn
    simp [D, show ¬∀ j : Fin N, a j.val = c j.val → x j = y j from fun hxy => hn (hxy j he)]
  · intro x y
    have hsingle : SDiff.sdiff (finiteCornerVisited N c) (finiteCornerVisited N a) = {v} := by
      rw [hvis]
      ext w
      by_cases he : w = v <;> simp [he,hnew,v]
    by_cases hxy : ∀ j : Fin N, a j.val = c j.val → x j = y j
    · simp only [physicalScanStep, Matrix.of_apply, if_pos hxy, hsingle, Finset.prod_singleton]
      have hspin : stepSpin a x y v = y i := by
        unfold stepSpin
        rw [if_neg hnew]
        change y ⟨cornerGridLayer (finiteCornerVal v), _⟩ = y i
        apply congrArg y
        apply Fin.ext
        exact (cornerLayerVertex_coordinates i.val (c i.val) (hc.1 i.val)).1
      change (CornerSeparated.siteActivity v (site v (stepSpin a x y v)) (stepSpin a x y v) *
        ∏ e ∈ SDiff.sdiff (finiteCornerVisitedEdges N c) (finiteCornerVisitedEdges N a),
          C (edge e.1 e.2 (stepSpin a x y e.1) (stepSpin a x y e.2))) = _
      rw [hspin]
      simp only [D, Matrix.of_apply, if_pos hxy, CornerSeparated.siteActivity, bitOccupation, map_mul,
        map_prod]
      rw [show (X v : MvPolynomial (V N) K)^(if y i then 1 else 0) =
            monomial (Finsupp.single v (if y i then 1 else 0)) 1 by
          cases hb : y i <;> simp [hb, X]]
      ac_rfl
    · simp [physicalScanStep, D, hxy]

end CornerActualScan
end IsingInAField
