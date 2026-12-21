import IsingInAField.CriticalPrefixHilbertSplit
import IsingInAField.CriticalHilbertRankOneBound


namespace IsingInAField
namespace CornerActualScan

/-- Zero-based distance to either endpoint of an indexed interval. -/
def criticalIntervalEndpoint {n : ℕ} (i : Fin n) : ℕ := min i.val i.rev.val

noncomputable def criticalIntervalEndpointWeight {n : ℕ} (i : Fin n) : ℝ :=
  1/((criticalIntervalEndpoint i : ℝ)+1)

theorem criticalIntervalEndpointWeight_square_sum (n : ℕ) :
    (∑ i : Fin n, (criticalIntervalEndpointWeight i)^2) ≤ 2*(Real.pi^2/6) := by
  have hentry (i : Fin n) :
      (criticalIntervalEndpointWeight i)^2 ≤
        (1/((i.val : ℝ)+1))^2 + (1/((i.rev.val : ℝ)+1))^2 := by
    by_cases hi : i.val ≤ i.rev.val
    · simp only [criticalIntervalEndpointWeight,criticalIntervalEndpoint,min_eq_left hi]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · simp only [criticalIntervalEndpointWeight,criticalIntervalEndpoint,min_eq_right (le_of_not_ge hi)]
      exact le_add_of_nonneg_left (sq_nonneg _)
  calc
    _ ≤ ∑ i : Fin n, ((1/((i.val : ℝ)+1))^2 + (1/((i.rev.val : ℝ)+1))^2) :=
      Finset.sum_le_sum (fun i _ => hentry i)
    _ = 2*(∑ i : Fin n, (1/((i.val : ℝ)+1))^2) := by
      rw [Finset.sum_add_distrib]
      rw [show (∑ i : Fin n, (1/((i.rev.val : ℝ)+1))^2) =
        (∑ i : Fin n, (1/((i.val : ℝ)+1))^2) by
          exact Equiv.sum_comp (Fin.revPerm : Fin n ≃ Fin n) (fun i => (1/((i.val : ℝ)+1))^2)]
      ring
    _ ≤ _ := by
      have h := criticalHilbertCell_rankOne_weight_sq n
      linarith

/-- Split a large inverse power into two summable endpoint factors
and a remaining power of the distance cutoff. -/
theorem critical_inverse_power_factor {d x y q : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hq : 0 < q) (hxd : x ≤ d) (hyd : y ≤ d) (hqd : q ≤ d) (p : ℕ) :
    1/d^(p+2) ≤ (1/q^p)*(1/x)*(1/y) := by
  have hd := hq.trans_le hqd
  have hp := pow_le_pow_left₀ hq.le hqd p
  have hxy : x*y ≤ d*d := mul_le_mul hxd hyd hy.le hd.le
  have hbig : q^p*x*y ≤ d^(p+2) := by
    rw [pow_add,show d^2=d*d from pow_two d,mul_assoc]
    exact mul_le_mul hp hxy (mul_nonneg hx.le hy.le) (by positivity)
  calc
    _ ≤ 1/(q^p*x*y) := one_div_le_one_div_of_le (by positivity) hbig
    _ = _ := by simp [div_eq_mul_inv,_root_.mul_inv_rev]; ring

end CornerActualScan
end IsingInAField
