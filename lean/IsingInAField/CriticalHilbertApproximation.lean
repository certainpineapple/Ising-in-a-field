import IsingInAField.CriticalHilbertCorner
import Mathlib.Data.Matrix.Rank
import Mathlib.Data.Nat.Log

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private noncomputable def criticalHilbertCenter (b : ℕ) : ℝ := (3/2)*(2 : ℝ)^b

private def criticalHilbertBlock {n : ℕ} (i : Fin n) : Fin (Nat.log 2 n + 1) :=
  ⟨Nat.log 2 (i.val+1),Nat.lt_succ_of_le (Nat.log_mono_right (by omega))⟩

private noncomputable def criticalHilbertLeft (n d : ℕ) :
    Matrix (Fin n) (Fin (Nat.log 2 n+1) × Fin d) ℝ :=
  Matrix.of fun i p => if criticalHilbertBlock i = p.1 then
    (criticalHilbertCenter p.1.val - ((i.val : ℝ)+1))^p.2.val else 0

private noncomputable def criticalHilbertRight (n d : ℕ) :
    Matrix (Fin (Nat.log 2 n+1) × Fin d) (Fin n) ℝ :=
  Matrix.of fun p j => (1/Real.pi) * ((criticalHilbertCenter p.1.val + j.val)⁻¹)^(p.2.val+1)

/-- Dyadic geometric approximation to the actual finite Hilbert corner. -/
noncomputable def criticalHilbertApproximation (n d : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  criticalHilbertLeft n d * criticalHilbertRight n d

theorem criticalHilbertApproximation_rank (n d : ℕ) :
    (criticalHilbertApproximation n d).rank ≤ (Nat.log 2 n+1)*d := by
  exact (Matrix.rank_mul_le_left (criticalHilbertLeft n d) (criticalHilbertRight n d)).trans
    (by simpa [Fintype.card_prod] using (criticalHilbertLeft n d).rank_le_card_width)

private theorem critical_geom_fraction (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (d : ℕ) :
    1/x - (∑ k : Fin d, (y-x)^k.val * (y⁻¹)^(k.val+1)) =
      1/x * ((y-x)/y)^d := by
  let z := (y-x)/y
  have hz : z ≠ 1 := by
    intro h
    exact hx (by dsimp [z] at h; field_simp at h; linarith)
  have hterm (i : Fin d) : (y-x)^i.val * (y⁻¹)^(i.val+1) = y⁻¹*z^i.val := by
    rw [pow_succ,show z = (y-x)*y⁻¹ by exact div_eq_mul_inv _ _,mul_pow]
    ring
  simp_rw [hterm,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => z^k),geom_sum_eq hz]
  have h : z-1 = -x/y := by dsimp [z]; field_simp
  rw [h]
  change 1/x - y⁻¹*((z^d-1)/(-x/y)) = 1/x*z^d
  field_simp [hx,hy]
  ring

/-- The approximation error on every entry is at most 2⁻ᵈ times the
positive Hilbert kernel, uniformly in the cut size. -/
theorem criticalHilbertApproximation_entry_bound (n d : ℕ) (i j : Fin n) :
    |criticalHilbertCorner n i j - criticalHilbertApproximation n d i j| ≤
      (1/2 : ℝ)^d * criticalHilbertCorner n i j := by
  let b := criticalHilbertBlock i
  let a : ℝ := (2 : ℝ)^b.val
  let c := criticalHilbertCenter b.val
  let x : ℝ := ((i.val : ℝ)+1)+j.val
  let y : ℝ := c+j.val
  have ha : 0 < a := by unfold a; positivity
  have hc : c = 3/2*a := rfl
  have hi₁ : a ≤ (i.val : ℝ)+1 := by
    change (2 : ℝ)^Nat.log 2 (i.val+1) ≤ _
    exact_mod_cast Nat.pow_log_le_self 2 (show i.val+1 ≠ 0 by omega)
  have hi₂ : (i.val : ℝ)+1 ≤ 2*a := by
    have hi := Nat.lt_pow_succ_log_self (b := 2) (by decide) (i.val+1)
    rw [pow_succ'] at hi
    change (i.val : ℝ)+1 ≤ 2*(2 : ℝ)^Nat.log 2 (i.val+1)
    exact_mod_cast hi.le
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by dsimp [y]; rw [hc]; positivity
  have hp : 0 < Real.pi := Real.pi_pos
  have hratio : |(y-x)/y| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hy]
    apply (div_le_iff₀ hy).2
    rw [abs_le]
    dsimp [x,y]
    rw [hc]
    have hj : (0 : ℝ) ≤ j.val := by positivity
    constructor <;> linarith
  have hM :
      criticalHilbertApproximation n d i j =
        (1/Real.pi)*(∑ k : Fin d, (y-x)^k.val * (y⁻¹)^(k.val+1)) := by
    unfold criticalHilbertApproximation
    rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [criticalHilbertLeft,criticalHilbertRight,Matrix.of_apply,
        if_pos (show criticalHilbertBlock i = b from rfl)]
      have he : y-x = c-((i.val : ℝ)+1) := by dsimp [y,x]; ring
      rw [he]
      dsimp only [c,y]
      ring
    · intro k _ hk
      simp [criticalHilbertLeft,criticalHilbertRight,b,Ne.symm hk]
    · simp
  have hH : criticalHilbertCorner n i j = (1/Real.pi)*(1/x) := by
    simp only [criticalHilbertCorner,Matrix.of_apply]
    have he : (i.val : ℝ)+j.val+1 = x := by dsimp [x]; ring
    rw [he,one_div_mul_one_div]
  rw [hM,hH,← mul_sub,critical_geom_fraction x y hx.ne' hy.ne',← mul_assoc,abs_mul,
    abs_of_pos (by positivity),abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hratio _) (by positivity)

end CornerActualScan
end IsingInAField
