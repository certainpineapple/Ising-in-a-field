import IsingInAField.CriticalHilbertApproximation

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Finite geometric approximation to an interface rectangle, using
one common row center. -/
noncomputable def criticalInterfaceRectangleApproximation {ι κ : Type*}
    (x : ι → ℝ) (y : κ → ℝ) (c : ℝ) (d : ℕ) : Matrix ι κ ℝ :=
  (Matrix.of fun i (k : Fin d) => (c-x i)^k.val) *
    (Matrix.of fun (k : Fin d) j => (1/Real.pi)*(c+y j)⁻¹^(k.val+1))

theorem criticalInterfaceRectangleApproximation_rank {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) (c : ℝ) (d : ℕ) :
    (criticalInterfaceRectangleApproximation x y c d).rank ≤ d := by
  unfold criticalInterfaceRectangleApproximation
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa using (Matrix.of (fun i (k : Fin d) => (c-x i)^k.val)).rank_le_card_width

private theorem criticalInterface_geom (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (d : ℕ) :
    1/a - (∑ k : Fin d, (b-a)^k.val*(b⁻¹)^(k.val+1)) = 1/a*((b-a)/b)^d := by
  let z := (b-a)/b
  have hz : z ≠ 1 := by
    intro h
    apply ha
    dsimp [z] at h
    field_simp at h
    linarith
  have hterm (k : Fin d) : (b-a)^k.val*(b⁻¹)^(k.val+1) = b⁻¹*z^k.val := by
    dsimp [z]
    rw [div_eq_mul_inv,mul_pow,pow_succ]
    ring
  simp_rw [hterm,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => z^k),geom_sum_eq hz]
  have h : z-1 = -a/b := by dsimp [z]; field_simp
  rw [h]
  change 1/a - b⁻¹*((z^d-1)/(-a/b)) = 1/a*z^d
  field_simp [ha,hb]
  ring

theorem criticalInterfaceRectangleApproximation_entry {ι κ : Type*}
    (x : ι → ℝ) (y : κ → ℝ) (c : ℝ) (d : ℕ) (i : ι) (j : κ)
    {q : ℝ} (ha : 0 < x i+y j) (hb : 0 < c+y j) (hq : |c-x i| ≤ q*(c+y j)) :
    |1/(Real.pi*(x i+y j))-criticalInterfaceRectangleApproximation x y c d i j| ≤
      q^d*(1/(Real.pi*(x i+y j))) := by
  have hM : criticalInterfaceRectangleApproximation x y c d i j =
      (1/Real.pi)*(∑ k : Fin d, ((c+y j)-(x i+y j))^k.val * ((c+y j)⁻¹)^(k.val+1)) := by
    rw [criticalInterfaceRectangleApproximation,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.of_apply]
    rw [show c+y j-(x i+y j)=c-x i by ring]
    ring
  have hC : 1/(Real.pi*(x i+y j)) = (1/Real.pi)*(1/(x i+y j)) :=
    (one_div_mul_one_div _ _).symm
  rw [hM,hC,← mul_sub,criticalInterface_geom _ _ ha.ne' hb.ne',abs_mul,abs_mul,abs_pow]
  have hratio : |(c+y j-(x i+y j))/(c+y j)| ≤ q := by
    rw [show c+y j-(x i+y j)=c-x i by ring,abs_div,abs_of_pos hb]
    exact (div_le_iff₀ hb).mpr hq
  rw [abs_of_nonneg (by positivity : 0 ≤ 1/Real.pi),abs_of_pos (one_div_pos.mpr ha),← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hratio _) (by positivity)).trans_eq
    (mul_comm _ _)

/-- For the outer row rectangle, the ratio is at most one third after
centering at three quarters of the short side. -/
theorem criticalInterface_outer_row_ratio {n x y : ℝ} (hn : 0 < n)
    (hx₁ : n/2 ≤ x) (hx₂ : x ≤ n) (hy : 0 ≤ y) :
    |3*n/4-x| ≤ (1/3)*(3*n/4+y) := by
  rw [abs_le]
  constructor <;> linarith

/-- For the outer column rectangle the row center is one quarter of
the short side and the distant columns keep the same ratio bound. -/
theorem criticalInterface_outer_col_ratio {n x y : ℝ}
    (hx₁ : 0 ≤ x) (hx₂ : x ≤ n/2) (hy : n/2 ≤ y) :
    |n/4-x| ≤ (1/3)*(n/4+y) := by
  rw [abs_le]
  constructor <;> linarith

end CornerActualScan
end IsingInAField
