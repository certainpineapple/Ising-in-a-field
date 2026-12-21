import IsingInAField.CriticalModeMomentDifference
import IsingInAField.CriticalModeFractionalMoment
import Mathlib.Topology.ContinuousMap.Weierstrass

open Set Filter
open scoped Topology Polynomial

namespace IsingInAField
namespace CornerActualScan

private theorem critical_weighted_polynomial_error (b δ : ℝ) (f : ℝ → ℝ) (P : ℝ[X])
    (hDiff : ∀ t ∈ Icc (0 : ℝ) 1, |f t-P.eval t| ≤ δ)
    (J : Type*) [Fintype J] (u : J → ℝ) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) :
    |∑ i, (u i)^b*(f (u i)-P.eval (u i))| ≤ δ*∑ i, (u i)^b := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (hu i).1 _),mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hDiff _ (hu i)) (Real.rpow_nonneg (hu i).1 _)

set_option maxHeartbeats 800000 in
/-- Agreement of normalized fractional moments gives agreement tested
against continuous functions multiplied by a fixed positive power. -/
theorem critical_mode_weighted_test_difference
    {ι κ : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)]
    (s : ∀ n, ι n → ℝ) (v : ∀ n, κ n → ℝ)
    (hs : ∀ n i, s n i ∈ Icc (0 : ℝ) 1) (hv : ∀ n i, v n i ∈ Icc (0 : ℝ) 1)
    (g : ℕ → ℝ) (hg : ∀ᶠ n in atTop, 0 < g n) {b M : ℝ} (hb : 0 < b) (hM : 0 < M)
    (hm : ∀ᶠ n in atTop, ((∑ i, (s n i)^b)+(∑ i, (v n i)^b))/g n ≤ M)
    (hlim : ∀ k : ℕ, Tendsto
      (fun n => ((∑ i, (s n i)^(b+(k : ℝ))) - ∑ i, (v n i)^(b+(k : ℝ)))/g n)
        atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun n => ((∑ i, (s n i)^b*f (s n i)) - ∑ i, (v n i)^b*f (v n i))/g n)
      atTop (𝓝 0) := by
  let F (f : ℝ → ℝ) (n : ℕ) := ((∑ i, (s n i)^b*f (s n i)) - ∑ i, (v n i)^b*f (v n i))/g n
  have hAdd (f₁ f₂ : ℝ → ℝ) (n : ℕ) : F (fun t => f₁ t+f₂ t) n = F f₁ n+F f₂ n := by
    simp only [F,mul_add,Finset.sum_add_distrib]
    ring
  have hPol (P : ℝ[X]) : Tendsto (F P.eval) atTop (𝓝 0) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [← hAdd,Polynomial.eval_add,add_zero] using hp.add hq
    | monomial k c =>
      have he (n : ℕ) : F (Polynomial.monomial k c).eval n =
          c*(((∑ i, (s n i)^(b+(k : ℝ))) - ∑ i, (v n i)^(b+(k : ℝ)))/g n) := by
        have hw (t : ℝ) (ht : 0 ≤ t) : t^b*(Polynomial.monomial k c).eval t =
            c*t^(b+(k : ℝ)) := by
          rw [Polynomial.eval_monomial,Real.rpow_add_of_nonneg ht hb.le (Nat.cast_nonneg _),Real.rpow_natCast]
          ring
        simp only [F,hw _ (hs n _).1,hw _ (hv n _).1,← Finset.mul_sum]
        ring
      convert ((hlim k).const_mul c).congr' (Filter.Eventually.of_forall (fun n => (he n).symm)) using 1 <;> simp

  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(3*M)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf δ hδ
  have hDiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |f t-P.eval t| ≤ δ :=
    (abs_sub_comm _ _).trans_le (hP t ht).le
  filter_upwards [hg,hm,Metric.tendsto_nhds.mp (hPol P) (ε/3) (by positivity)] with n hgn hmn hn
  change dist (F P.eval n) 0 < ε/3 at hn
  change dist (F f n) 0 < ε
  have hnear : dist (F f n) (F P.eval n) ≤ δ*M := by
    rw [Real.dist_eq]
    unfold F
    rw [← sub_div,abs_div,abs_of_pos hgn]
    have he :
        ((∑ i, (s n i)^b*f (s n i)) - ∑ i, (v n i)^b*f (v n i)) -
        ((∑ i, (s n i)^b*P.eval (s n i)) - ∑ i, (v n i)^b*P.eval (v n i)) =
        (∑ i, (s n i)^b*(f (s n i)-P.eval (s n i))) -
        ∑ i, (v n i)^b*(f (v n i)-P.eval (v n i)) := by
      simp only [mul_sub,Finset.sum_sub_distrib]
      ring
    rw [he]
    calc
      _ ≤ (δ*(∑ i, (s n i)^b) + δ*(∑ i, (v n i)^b))/g n :=
        div_le_div_of_nonneg_right ((abs_sub _ _).trans
          (add_le_add (critical_weighted_polynomial_error b δ f P hDiff _ (s n) (hs n))
            (critical_weighted_polynomial_error b δ f P hDiff _ (v n) (hv n)))) hgn.le
      _ = δ*(((∑ i, (s n i)^b)+(∑ i, (v n i)^b))/g n) := by ring
      _ ≤ δ*M := mul_le_mul_of_nonneg_left hmn hδ.le
  have hδM : δ*M = ε/3 := by unfold δ; field_simp; ring
  exact (dist_triangle _ _ _).trans_lt (by rw [hδM] at hnear; linarith)

end CornerActualScan
end IsingInAField
