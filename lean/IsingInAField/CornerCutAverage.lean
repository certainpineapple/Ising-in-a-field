import IsingInAField.CornerCutGlobalGrid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace IsingInAField

def cornerCutLayerCost (N : ℕ) (m : ℕ → ℕ → ℕ) (a : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, cornerLayerWidth i * m i (a i)

def cornerLayerTotal (N : ℕ) (m : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, ∑ b ∈ Finset.range (cornerLayerWidth i), m i b

/-- Exact finite averaging of the weighted cut cost. -/
theorem cornerGlobalCut_sum_cost {N : ℕ} (hN : 0 < N) (m : ℕ → ℕ → ℕ) :
    (∑ j ∈ Finset.range (cornerGlobalGridSize N), cornerCutLayerCost N m (cornerGlobalCut N j)) =
      cornerGlobalGridSize N * cornerLayerTotal N m := by
  unfold cornerCutLayerCost cornerLayerTotal
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi'
  have hi := Finset.mem_range.mp hi'
  let a := fun j => cornerGlobalCut N j i
  have hmap : (↑(Finset.range (cornerGlobalGridSize N)) : Set ℕ).MapsTo a
      ↑(Finset.range (cornerLayerWidth i)) := fun j hj =>
    Finset.mem_range.mpr ((cornerGlobalCut_isCornerCut hN (Finset.mem_range.mp hj)).1 i)
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hbf : ∀ j ∈ (Finset.range (cornerGlobalGridSize N)).filter (fun j => a j = b),
      cornerLayerWidth i * m i (cornerGlobalCut N j i) = cornerLayerWidth i * m i b := by
    intro j hj
    rw [show cornerGlobalCut N j i = b from (Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hbf, Finset.sum_const, Nat.nsmul_eq_mul,
    show ((Finset.range (cornerGlobalGridSize N)).filter (fun j => a j = b)).card =
      cornerGlobalGridSize N / cornerLayerWidth i from cornerGlobalCut_fiber hi (Finset.mem_range.mp hb),
    ← Nat.mul_assoc]
  congr 1
  have hd : cornerLayerWidth i ∣ cornerGlobalGridSize N := by
    unfold cornerGlobalGridSize
    exact dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem cornerCutGridSize hi')
  exact Nat.div_mul_cancel hd

/-- A uniform family of admissible cuts turns a lower bound for individual
cuts into a lower bound for the total multiplicity. -/
theorem le_cornerLayerTotal_of_forall_cut_cost {N E : ℕ} (hN : 0 < N)
    (m : ℕ → ℕ → ℕ) (hE : ∀ a, IsCornerCut a → E ≤ cornerCutLayerCost N m a) :
    E ≤ cornerLayerTotal N m := by
  apply Nat.le_of_mul_le_mul_left _ (cornerGlobalGridSize_pos N)
  calc
    cornerGlobalGridSize N * E = ∑ _ ∈ Finset.range (cornerGlobalGridSize N), E := by simp
    _ ≤ ∑ j ∈ Finset.range (cornerGlobalGridSize N), cornerCutLayerCost N m (cornerGlobalCut N j) :=
      Finset.sum_le_sum fun j hj =>
        hE _ (cornerGlobalCut_isCornerCut hN (Finset.mem_range.mp hj))
    _ = _ := cornerGlobalCut_sum_cost hN m

/-- Equality forces every globally sampled cut to attain the bound. -/
theorem cornerGlobalCut_cost_eq_of_total_eq {N E : ℕ} (hN : 0 < N) (m : ℕ → ℕ → ℕ)
    (hE : ∀ a, IsCornerCut a → E ≤ cornerCutLayerCost N m a)
    (ht : cornerLayerTotal N m = E) {j : ℕ} (hj : j < cornerGlobalGridSize N) :
    cornerCutLayerCost N m (cornerGlobalCut N j) = E := by
  have hj' := hE _ (cornerGlobalCut_isCornerCut hN hj)
  by_contra hne
  have hlt : E < cornerCutLayerCost N m (cornerGlobalCut N j) := by omega
  have hsum : (∑ _ ∈ Finset.range (cornerGlobalGridSize N), E) <
      ∑ u ∈ Finset.range (cornerGlobalGridSize N), cornerCutLayerCost N m (cornerGlobalCut N u) :=
    Finset.sum_lt_sum (fun u hu => hE _ (cornerGlobalCut_isCornerCut hN (Finset.mem_range.mp hu)))
      ⟨j,Finset.mem_range.mpr hj,hlt⟩
  rw [cornerGlobalCut_sum_cost hN, ht, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_range] at hsum
  exact (lt_irrefl _ hsum)

end IsingInAField
