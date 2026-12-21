import IsingInAField.CriticalEndpointWeights
import IsingInAField.CriticalSingularRowCut

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- The two end strips of a row interval contain at most 2q rows. -/
theorem criticalEndpointRows_card (m q : ℕ) :
    (Finset.univ.filter (fun i : Fin m => criticalIntervalEndpoint i < q)).card ≤ 2*q := by
  let A := Finset.univ.filter (fun i : Fin m => i.val < q)
  let B := Finset.univ.filter (fun i : Fin m => i.rev.val < q)
  have hA : A.card ≤ q := by
    rw [← Finset.card_range q]
    exact Finset.card_le_card_of_injOn Fin.val
      (by intro i hi; simpa [A] using hi) Fin.val_injective.injOn
  have hB : B.card ≤ q := by
    rw [← Finset.card_range q]
    apply Finset.card_le_card_of_injOn (fun i : Fin m => i.rev.val)
    · intro i hi
      simpa [B] using hi
    · exact (Fin.val_injective.comp Fin.revPerm.injective).injOn
  have hAB : Finset.univ.filter (fun i : Fin m => criticalIntervalEndpoint i < q) = A∪B := by
    ext i
    simp [A,B,criticalIntervalEndpoint,min_lt_iff]
  rw [hAB]
  have h := (Finset.card_union_le A B).trans (Nat.add_le_add hA hB)
  omega

/-- A remainder with high inverse-power decay from the two
interfaces of a rectangular prefix block has a dimension-independent
singular-value count at the corresponding power threshold. -/
theorem criticalPrefix_inverse_power_count {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (p : ℕ)
    (hA : ∀ i j, |A i j| ≤
      C*(1/((i.rev.val : ℝ)+j.val+1)^(p+2) + 1/((i.val : ℝ)+j.rev.val+1)^(p+2)))
    {q : ℕ} (hq : 0 < q) :
    (criticalSingularHigh A ((2*C/(q : ℝ)^p)*(2*(Real.pi^2/6)))).card ≤ 2*q := by
  classical
  let D := 2*C/(q : ℝ)^p
  let M := 2*(Real.pi^2/6)
  let E := Finset.univ.filter (fun i : Fin m => criticalIntervalEndpoint i < q)
  let w (i : Fin m) := criticalIntervalEndpointWeight i
  let u (j : Fin n) := criticalIntervalEndpointWeight j
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hD : 0 ≤ D := by unfold D; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  refine (criticalSingularHigh_row_cut A E w u (C := D) (mul_nonneg hD hM) ?_ ?_).trans
    (criticalEndpointRows_card m q)
  · intro i hi j
    have hqI : (q : ℝ) ≤ criticalIntervalEndpoint i := by
      exact_mod_cast (show q ≤ criticalIntervalEndpoint i by simpa [E] using hi)
    let x : ℝ := (criticalIntervalEndpoint i : ℝ)+1
    let y : ℝ := (criticalIntervalEndpoint j : ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have hy : 0 < y := by unfold y; positivity
    have hi₀ : (criticalIntervalEndpoint i : ℝ) ≤ i.val := by
      exact_mod_cast (min_le_left i.val i.rev.val)
    have hi₁ : (criticalIntervalEndpoint i : ℝ) ≤ i.rev.val := by
      exact_mod_cast (min_le_right i.val i.rev.val)
    have hj₀ : (criticalIntervalEndpoint j : ℝ) ≤ j.val := by
      exact_mod_cast (min_le_left j.val j.rev.val)
    have hj₁ : (criticalIntervalEndpoint j : ℝ) ≤ j.rev.val := by
      exact_mod_cast (min_le_right j.val j.rev.val)
    have hiR : (0 : ℝ) ≤ i.val := by positivity
    have hjR : (0 : ℝ) ≤ j.val := by positivity
    have hiR' : (0 : ℝ) ≤ i.rev.val := by positivity
    have hjR' : (0 : ℝ) ≤ j.rev.val := by positivity
    have h₀ := critical_inverse_power_factor hx hy hqR
      (show x ≤ (i.rev.val : ℝ)+j.val+1 by unfold x; linarith)
      (show y ≤ (i.rev.val : ℝ)+j.val+1 by unfold y; linarith)
      (show (q : ℝ) ≤ (i.rev.val : ℝ)+j.val+1 by linarith) p
    have h₁ := critical_inverse_power_factor hx hy hqR
      (show x ≤ (i.val : ℝ)+j.rev.val+1 by unfold x; linarith)
      (show y ≤ (i.val : ℝ)+j.rev.val+1 by unfold y; linarith)
      (show (q : ℝ) ≤ (i.val : ℝ)+j.rev.val+1 by linarith) p
    calc
      _ ≤ _ := hA i j
      _ ≤ C*((1/(q : ℝ)^p)*(1/x)*(1/y)+(1/(q : ℝ)^p)*(1/x)*(1/y)) :=
        mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) hC
      _ = _ := by
        change _ = |D*(1/x)*(1/y)|
        rw [abs_of_nonneg (by positivity)]
        unfold D
        ring
  · have hw : (∑ i, if i ∈ E then 0 else (w i)^2) ≤ M := by
      apply le_trans _ (criticalIntervalEndpointWeight_square_sum m)
      apply Finset.sum_le_sum
      intro i _
      split <;> simp [w, sq_nonneg]
    have hu : (∑ j, (u j)^2) ≤ M := criticalIntervalEndpointWeight_square_sum n
    rw [mul_pow]
    have h := mul_le_mul hw hu (Finset.sum_nonneg (fun j _ => sq_nonneg (u j))) hM
    rw [pow_two M, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg D)

end CornerActualScan
end IsingInAField
