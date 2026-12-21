import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Finite positive spectral moments, with squared overlap weights. -/
noncomputable def criticalSpectralMoment {B : Type*} [Fintype B]
    (mus w : B → ℝ) (j : ℕ) : ℝ := ∑ i, w i * (mus i)^j

/-- Discrete log-convexity, including the first triple j=0,1,2. -/
theorem criticalSpectralMoment_logConvex {B : Type*} [Fintype B]
    (mus w : B → ℝ) (hmu : ∀ i, 0 ≤ mus i) (hw : ∀ i, 0 ≤ w i) (j : ℕ) :
    (criticalSpectralMoment mus w (j+1))^2 ≤
      criticalSpectralMoment mus w j * criticalSpectralMoment mus w (j+2) := by
  unfold criticalSpectralMoment
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (fun i _ => mul_nonneg (hw i) (pow_nonneg (hmu i) _))
    (fun i _ => mul_nonneg (hw i) (pow_nonneg (hmu i) _))
    (fun i _ => by simp only [pow_succ]; ring)

/-- Leading-weight plus decaying remainder bound, on a spectrum already
divided by its positive top eigenvalue. -/
theorem criticalSpectralMoment_top_tail {B : Type*} [Fintype B] [DecidableEq B]
    (mus w : B → ℝ) (top : B) (hmu : ∀ i, 0 ≤ mus i) (hw : ∀ i, 0 ≤ w i)
    (htop : mus top=1) {ρ b : ℝ} (hρ : 0 ≤ ρ)
    (hrest : ∀ i ≠ top, mus i≤ρ) (hb : (∑ i, w i) ≤ b) (j : ℕ) :
    criticalSpectralMoment mus w j ≤ w top+b*ρ^j := by
  unfold criticalSpectralMoment
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ top),htop,one_pow,mul_one]
  have htail :
      (∑ i ∈ Finset.univ.erase top, w i * mus i^j) ≤ b*ρ^j := by
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase top, w i * ρ^j :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hmu i) (hrest i (Finset.ne_of_mem_erase hi)) _) (hw i)
      _ = (∑ i ∈ Finset.univ.erase top, w i)*ρ^j := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i _ _ => hw i)).trans hb)
        (pow_nonneg hρ _)
  linarith

/-- Finite spectral inference used in E23 L238, given the normalized
moment lower bound and the finite spectral gap. -/
theorem criticalSpectralMoment_overlap_exp {B : Type*} [Fintype B] [DecidableEq B]
    (mus w : B → ℝ) (top : B) (hmu : ∀ i, 0 ≤ mus i) (hw : ∀ i, 0 ≤ w i)
    (htop : mus top=1) (Δ δ f : ℝ) (L j : ℕ) (b : ℝ)
    (hrest : ∀ i ≠ top, mus i ≤ Real.exp (-Δ))
    (hb : (∑ i, w i) ≤ b)
    (hm : Real.exp (-(j : ℝ)*((L : ℝ)*δ+f)) ≤ criticalSpectralMoment mus w j) :
    Real.exp (-(j : ℝ)*((L : ℝ)*δ+f))-b*Real.exp (-(j : ℝ)*Δ) ≤ w top := by
  have h := criticalSpectralMoment_top_tail mus w top hmu hw htop
    (Real.exp_pos _).le hrest hb j
  rw [← Real.exp_nat_mul] at h
  have he : (j : ℝ)*(-Δ) = -(j : ℝ)*Δ := by ring
  rw [he] at h
  linarith

/-- Discrete log-convex sequences with x₀=1 dominate the powers of x₁. -/
theorem criticalLogConvex_geometric_lower (x : ℕ → ℝ)
    (h₀ : x 0=1) (hpos : ∀ j, 0 < x j)
    (hc : ∀ j, (x (j+1))^2≤x j*x (j+2)) :
    ∀ j, (x 1)^j≤x j := by
  have hstep (j : ℕ) : x 1*x j≤x (j+1) := by
    induction j with
    | zero => simp [h₀]
    | succ j ih =>
      apply le_of_mul_le_mul_of_pos_left _ (hpos j)
      calc
        _ = (x 1*x j)*x (j+1) := by ring
        _ ≤ x (j+1)*x (j+1) := mul_le_mul_of_nonneg_right ih (hpos _).le
        _ ≤ x j*x (j+1+1) := by simpa [pow_two] using hc j
  intro j
  induction j with
  | zero => simp [h₀]
  | succ j ih =>
    exact (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih (hpos _).le :
      (x 1)^(j+1) ≤ x 1*x j).trans (hstep j)

end CornerActualScan
end IsingInAField
