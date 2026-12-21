import IsingInAField.CriticalSingularGeometricCount
import IsingInAField.CriticalSingularPowerCount

open Matrix

namespace IsingInAField
namespace CornerActualScan

variable {ν : Type*} {ι κ : ν → Type*}
  [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- Uniform control of the singular count at a fixed positive power,
over all geometries indexed by ν. -/
def CriticalSingularHasPowerBound (η : ℝ) (A : ∀ n, Matrix (ι n) (κ n) ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, 0 < t → t ≤ 1 →
    ((criticalSingularHigh (A n) t).card : ℝ) ≤ C*t^(-η)

theorem CriticalSingularHasPowerBound.add {η : ℝ}
    {A B : ∀ n, Matrix (ι n) (κ n) ℝ}
    (hA : CriticalSingularHasPowerBound η A) (hB : CriticalSingularHasPowerBound η B) :
    CriticalSingularHasPowerBound η (fun n => A n+B n) := by
  obtain ⟨C,hC,hA⟩ := hA
  obtain ⟨D,hD,hB⟩ := hB
  refine ⟨(C+D)*(2 : ℝ)^η, by positivity,?_⟩
  intro n t ht ht₁
  have hh := criticalSingular_sum_count (A n) (B n)
    (show 0 ≤ t/2 by positivity) (show 0 ≤ t/2 by positivity)
  rw [show t/2+t/2=t by ring] at hh
  have hA' := hA n (t/2) (by positivity) (by linarith)
  have hB' := hB n (t/2) (by positivity) (by linarith)
  have hscale : (t/2)^(-η) = (2 : ℝ)^η*t^(-η) := by
    rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    simp [div_eq_mul_inv,mul_comm]
  rw [hscale] at hA' hB'
  have hh' : ((criticalSingularHigh (A n+B n) t).card : ℝ) ≤
      ((criticalSingularHigh (A n) (t/2)).card : ℝ)+
      ((criticalSingularHigh (B n) (t/2)).card : ℝ) := by exact_mod_cast hh
  nlinarith only [hh',hA',hB']

theorem CriticalSingularHasPowerBound.of_geometric {η C q : ℝ}
    (hη : 0 < η) (hC : 1 ≤ C) (hq : 0 < q) (hq₁ : q < 1)
    {D P : ℕ} {A : ∀ n, Matrix (ι n) (κ n) ℝ}
    (hA : ∀ n d, (criticalSingularHigh (A n) (C*q^d)).card ≤ D*(d+1)^P) :
    CriticalSingularHasPowerBound η A := by
  let M := Real.log C/(-Real.log q)+2+1/((η/(P+1))*(-Real.log q))
  have hM : 0 ≤ M := by
    unfold M
    have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq₁)
    exact add_nonneg (add_nonneg (div_nonneg (Real.log_nonneg hC) hlog.le) (by norm_num)) (by positivity)
  exact ⟨D*M^P, by positivity,fun n t ht ht₁ =>
    criticalSingularHigh_geometric_rank_to_power (A n) hC hq hq₁ D P (hA n) hη ht ht₁⟩

theorem CriticalSingularHasPowerBound.of_power {η C : ℝ}
    (hC : 0 ≤ C) {D p : ℕ} (hp : 0 < p) (hη : 1/(p : ℝ) ≤ η)
    {A : ∀ n, Matrix (ι n) (κ n) ℝ}
    (hA : ∀ n (q : ℕ), 0 < q → (criticalSingularHigh (A n) (C/(q : ℝ)^p)).card ≤ D*q) :
    CriticalSingularHasPowerBound η A := by
  let M := (D : ℝ)*((max 1 C)^(1/(p : ℝ))+2)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M,hM,fun n t ht ht₁ => ?_⟩
  apply (criticalSingularHigh_power_rank_to_power (A n) hC hp (hA n) ht ht₁).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)) hM

end CornerActualScan
end IsingInAField
