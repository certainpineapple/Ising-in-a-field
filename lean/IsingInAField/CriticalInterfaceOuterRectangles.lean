import IsingInAField.CriticalInterfaceFrobenius
import IsingInAField.CriticalSingularRankApproximation
import IsingInAField.CriticalPrefixHilbertSplit

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Lower rows of the interface rectangle after retaining its square
core of side floor(m/2), with m the shorter side. -/
noncomputable def criticalInterfaceOuterRows (m n : ℕ) :
    Matrix (Fin (m-m/2)) (Fin n) ℝ :=
  Matrix.of fun i j => 1/(Real.pi*((m/2 : ℕ)+(i.val : ℝ)+1+j.val))

/-- The remaining right columns of the first floor(m/2) rows. -/
noncomputable def criticalInterfaceOuterCols (m n : ℕ) :
    Matrix (Fin (m/2)) (Fin (n-m/2)) ℝ :=
  Matrix.of fun i j => 1/(Real.pi*((i.val : ℝ)+1+((m/2 : ℕ)+(j.val : ℝ))))

theorem criticalInterfaceOuterRows_count {m : ℕ} (hm : 2 ≤ m) (n d : ℕ) :
    (criticalSingularHigh (criticalInterfaceOuterRows m n)
      (2/Real.pi*(1/3 : ℝ)^d)).card ≤ d := by
  let k := m/2
  let a : ℝ := k+1
  let c : ℝ := 3*(m : ℝ)/4
  let x (i : Fin (m-m/2)) : ℝ := k+(i.val : ℝ)+1
  let y (j : Fin n) : ℝ := j.val
  let B := criticalInterfaceRectangleApproximation x y c d
  have hk : 0 < k := by unfold k; omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : 1 < a := by unfold a; linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hc (j : Fin n) : 0 < c+y j := by unfold c y; positivity
  have hL (i : Fin (m-m/2)) (j : Fin n) : a+j.val ≤ x i+y j := by
    unfold a x y
    linarith [show (0 : ℝ) ≤ i.val by positivity]
  have hR (i : Fin (m-m/2)) (j : Fin n) :
      |c-x i| ≤ (1/3)*(c+y j) := by
    apply criticalInterface_outer_row_ratio hmR
    · have hh : m ≤ 2*k+1 := by unfold k; omega
      have hh' : (m : ℝ) ≤ 2*(k : ℝ)+1 := by exact_mod_cast hh
      unfold x
      linarith [show (0 : ℝ) ≤ i.val by positivity]
    · have hh : k+i.val+1 ≤ m := by have := i.isLt; unfold k at *; omega
      unfold x
      exact_mod_cast hh
    · unfold y
      positivity
  have hE := criticalInterfaceRectangle_frobenius x y c d ha (by norm_num) hL hc hR
  have hm' : (m-m/2 : ℕ) ≤ 2*k := by unfold k at *; omega
  have hM : ((m-m/2 : ℕ) : ℝ) ≤ 2*(a-1) := by unfold a; push_cast; linarith [show ((m-m/2 : ℕ) : ℝ) ≤ 2*(k : ℝ) by exact_mod_cast hm']
  refine (criticalSingularHigh_card_le_rank_of_frobenius
    (criticalInterfaceOuterRows m n) B (by positivity) ?_).trans
      (criticalInterfaceRectangleApproximation_rank x y c d)
  apply hE.trans
  rw [div_le_iff₀ (by linarith : 0 < a-1)]
  calc
    _ ≤ (((1/3 : ℝ)^d)/Real.pi)^2*(2*(a-1)) :=
      mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ ≤ _ := by
      have hh : 2 ≤ (4 : ℝ) := by norm_num
      have hs := mul_le_mul_of_nonneg_left hh
        (mul_nonneg (sq_nonneg (((1/3 : ℝ)^d)/Real.pi)) (sub_nonneg.mpr ha.le))
      convert hs using 1 <;> ring

theorem criticalInterfaceOuterCols_count {m n : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    (criticalSingularHigh (criticalInterfaceOuterCols m n)
      (2/Real.pi*(1/3 : ℝ)^d)).card ≤ d := by
  let k := m/2
  let a : ℝ := k+1
  let c : ℝ := (k : ℝ)/2
  let x (i : Fin (m/2)) : ℝ := (i.val : ℝ)+1
  let y (j : Fin (n-m/2)) : ℝ := k+(j.val : ℝ)
  let B := criticalInterfaceRectangleApproximation x y c d
  have hk : 0 < k := by unfold k; omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : 1 < a := by unfold a; linarith
  have hc (j : Fin (n-m/2)) : 0 < c+y j := by unfold c y; positivity
  have hL (i : Fin (m/2)) (j : Fin (n-m/2)) : a+j.val ≤ x i+y j := by
    unfold a x y
    linarith [show (0 : ℝ) ≤ i.val by positivity]
  have hR (i : Fin (m/2)) (j : Fin (n-m/2)) :
      |c-x i| ≤ (1/3)*(c+y j) := by
    have hx : x i ≤ k := by unfold x k; exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    have hy : (k : ℝ) ≤ y j := by unfold y; linarith [show (0 : ℝ) ≤ j.val by positivity]
    have hh := criticalInterface_outer_col_ratio (n := 2*(k : ℝ)) (show 0 ≤ x i by unfold x; positivity)
      (show x i ≤ 2*(k : ℝ)/2 by convert hx using 1 <;> ring) (show 2*(k : ℝ)/2 ≤ y j by convert hy using 1 <;> ring)
    convert hh using 2 <;> unfold c <;> ring
  have hE := criticalInterfaceRectangle_frobenius x y c d ha (by norm_num) hL hc hR
  refine (criticalSingularHigh_card_le_rank_of_frobenius
    (criticalInterfaceOuterCols m n) B (by positivity) ?_).trans
      (criticalInterfaceRectangleApproximation_rank x y c d)
  apply hE.trans
  rw [div_le_iff₀ (by linarith : 0 < a-1)]
  have hh : (1 : ℝ) ≤ 4 := by norm_num
  have hs := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (((1/3 : ℝ)^d)/Real.pi)^2*(k : ℝ) by positivity)
  unfold a
  convert hs using 1 <;> simp [k] <;> ring

end CornerActualScan
end IsingInAField
