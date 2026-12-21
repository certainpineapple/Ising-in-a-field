import IsingInAField.CriticalHilbertApproximation

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalHilbertWeight (j : ℕ) : ℝ := (Real.sqrt ((j : ℝ)+1))⁻¹

theorem criticalHilbertWeight_pos (j : ℕ) : 0 < criticalHilbertWeight j := by
  unfold criticalHilbertWeight
  positivity

private theorem critical_sqrt_prefix_step (j : ℕ) :
    criticalHilbertWeight j ≤ 2*(Real.sqrt ((j : ℝ)+1)-Real.sqrt j) := by
  let a := Real.sqrt ((j : ℝ)+1)
  let b := Real.sqrt (j : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a^2 = (j : ℝ)+1 := Real.sq_sqrt (by positivity)
  have h₂ : b^2 = (j : ℝ) := Real.sq_sqrt (by positivity)
  change a⁻¹ ≤ 2*(a-b)
  rw [inv_eq_one_div,div_le_iff₀ ha]
  nlinarith [sq_nonneg (a-b)]

private theorem critical_sqrt_tail_step (j : ℕ) (hj : 0 < j) :
    (1/((j : ℝ)+1))*criticalHilbertWeight j ≤
      2*((Real.sqrt (j : ℝ))⁻¹-(Real.sqrt ((j : ℝ)+1))⁻¹) := by
  let a := Real.sqrt ((j : ℝ)+1)
  let b := Real.sqrt (j : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; exact Real.sqrt_pos.2 (by exact_mod_cast hj)
  have h₁ : a^2 = (j : ℝ)+1 := Real.sq_sqrt (by positivity)
  have h₂ : b^2 = (j : ℝ) := Real.sq_sqrt (by positivity)
  have hab : b ≤ a := Real.sqrt_le_sqrt (by norm_num)
  have he : (a-b)*(a+b) = 1 := by nlinarith
  have hpos : 0 ≤ (a-b)*(2*a^2 - b*(a+b)) := by
    apply mul_nonneg (sub_nonneg.mpr hab)
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) ha.le, mul_nonneg (sub_nonneg.mpr hab) hb.le]
  change 1/((j : ℝ)+1)*a⁻¹ ≤ 2*(b⁻¹-a⁻¹)
  rw [← h₁]
  have hgoal : b ≤ 2*(a-b)*a^2 := by nlinarith [congrArg (b*·) he,hpos]
  calc
    _ = 1/(a^2*a) := by rw [inv_eq_one_div,one_div_mul_one_div]
    _ ≤ (2*(a-b))/(b*a) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hh := mul_le_mul_of_nonneg_right hgoal ha.le
      nlinarith only [hh]
    _ = _ := by field_simp [ha.ne',hb.ne'] <;> ring

private theorem critical_sqrt_prefix_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, criticalHilbertWeight j) ≤ 2*Real.sqrt (n : ℝ) := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, 2*(Real.sqrt ((j : ℝ)+1)-Real.sqrt j) :=
      Finset.sum_le_sum (fun j _ => critical_sqrt_prefix_step j)
    _ = _ := by
      rw [← Finset.mul_sum]
      simp_rw [← Nat.cast_succ]
      rw [Finset.sum_range_sub (fun k : ℕ => Real.sqrt (k : ℝ))]
      simp

private theorem critical_sqrt_tail_sum (t d : ℕ) (ht : 0 < t) :
    (∑ j ∈ Finset.range d, 1/(((t+j : ℕ) : ℝ)+1)*criticalHilbertWeight (t+j)) ≤ 2/(Real.sqrt (t : ℝ)) := by
  calc
    _ ≤ ∑ j ∈ Finset.range d, 2*((Real.sqrt ((t+j : ℕ) : ℝ))⁻¹ -
        (Real.sqrt (((t+j : ℕ) : ℝ)+1))⁻¹) :=
      Finset.sum_le_sum (fun j _ => critical_sqrt_tail_step (t+j) (by omega))
    _ = 2*((Real.sqrt (t : ℝ))⁻¹ - (Real.sqrt ((t+d : ℕ) : ℝ))⁻¹) := by
      rw [← Finset.mul_sum]
      have hstep (j : ℕ) : ((t+j : ℕ) : ℝ)+1 = ((t+(j+1) : ℕ) : ℝ) := by push_cast; ring
      simp_rw [hstep]
      rw [Finset.sum_range_sub' (fun j : ℕ => (Real.sqrt ((t+j : ℕ) : ℝ))⁻¹),Nat.add_zero]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)

/-- Uniform Schur row estimate for the finite normalized Hilbert kernel,
with the inverse square-root test vector. -/
theorem criticalHilbertCorner_weighted_row {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, criticalHilbertCorner n i j * criticalHilbertWeight j.val) ≤
      (4/Real.pi)*criticalHilbertWeight i.val := by
  let t := i.val+1
  let d := n-t
  have ht : 0 < t := by unfold t; omega
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hs : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 ht'
  have hpart : t+d = n := Nat.add_sub_of_le (by unfold t; omega)
  have hcast : (t : ℝ) = (i.val : ℝ)+1 := by simp [t]
  have hterm (j : ℕ) :
      1/(Real.pi*((i.val : ℝ)+j+1))*criticalHilbertWeight j =
        (1/Real.pi)*(1/((i.val : ℝ)+j+1)*criticalHilbertWeight j) := by
    rw [div_mul_eq_div_div]
    simp only [div_eq_mul_inv]
    ring
  simp only [criticalHilbertCorner,Matrix.of_apply,hterm,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    1/((i.val : ℝ)+j+1)*criticalHilbertWeight j)]
  let f (j : ℕ) := 1/((i.val : ℝ)+j+1)*criticalHilbertWeight j
  have hsplit : (∑ j ∈ Finset.range n, f j) =
      (∑ j ∈ Finset.range t, f j) + ∑ j ∈ Finset.range d, f (t+j) := by
    rw [← hpart,Finset.sum_range_add]
  change (1/Real.pi)*(∑ j ∈ Finset.range n, f j) ≤ _
  rw [hsplit]
  have hpre : (∑ j ∈ Finset.range t, 1/((i.val : ℝ)+j+1)*criticalHilbertWeight j) ≤
      (1/(t : ℝ))*(2*Real.sqrt (t : ℝ)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range t, (1/(t : ℝ))*criticalHilbertWeight j := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (criticalHilbertWeight_pos j).le
        apply one_div_le_one_div_of_le ht'
        rw [hcast]
        linarith [show (0 : ℝ) ≤ j by positivity]
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (critical_sqrt_prefix_sum t) (by positivity)
  have htail : (∑ j ∈ Finset.range d, 1/((i.val : ℝ)+(t+j : ℕ)+1)*criticalHilbertWeight (t+j)) ≤
      2/Real.sqrt (t : ℝ) := by
    have h := critical_sqrt_tail_sum t d ht
    refine (Finset.sum_le_sum (fun j _ => ?_)).trans h
    apply mul_le_mul_of_nonneg_right _ (criticalHilbertWeight_pos _).le
    apply one_div_le_one_div_of_le (by positivity)
    linarith [show (0 : ℝ) ≤ i.val by positivity]
  have hnorm : (1/(t : ℝ))*(2*Real.sqrt (t : ℝ)) = 2/Real.sqrt (t : ℝ) := by
    conv_lhs => rw [← Real.sq_sqrt ht'.le]
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt ht'.le]
  calc
    _ ≤ (1/Real.pi) * ((1/(t : ℝ))*(2*Real.sqrt (t : ℝ)) + 2/Real.sqrt (t : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hpre htail) (by positivity)
    _ = _ := by
      rw [hnorm]
      simp only [criticalHilbertWeight,← hcast,div_eq_mul_inv]
      ring

end CornerActualScan
end IsingInAField
