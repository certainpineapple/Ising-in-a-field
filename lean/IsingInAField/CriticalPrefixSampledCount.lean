import IsingInAField.CriticalPrefixAliasNear
import IsingInAField.CriticalInterfacePowerCount
import IsingInAField.CriticalSingularUniformOperations
import IsingInAField.CriticalSingularScale

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- The actual real sampled regular symbol in the physical prefix
cross block. -/
noncomputable def criticalPrefixSampledMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (criticalPhaseSampledRemainder (m+n) (-criticalPrefixDirectedDistance i j)).re

noncomputable def criticalPrefixSampledPower (m n j : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  let a := criticalPhaseInversePowerCoeff j
  (a.re*Real.pi^(j+1)) • criticalPrefixAliasNearLeft m n (j+1) +
    (-a.re*(-Real.pi)^(j+1)) • criticalPrefixAliasNearRight m n (j+1) +
      criticalPrefixFarAlias m n (j+1) a

theorem criticalPrefixSampledPower_entry {m n : ℕ} (j : ℕ) (i : Fin m) (l : Fin n) :
    criticalPrefixSampledPower m n j i l =
      ((criticalPhaseInversePowerCoeff j)*criticalPhaseAliasProfile (m+n : ℕ)
        ((m+n : ℕ)-criticalPrefixDirectedDistance i l) (j+1)).re := by
  rw [criticalPrefixAliasProfile_entry]
  unfold criticalPrefixSampledPower
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg]

theorem criticalPrefixSampledMatrix_eq (m n P : ℕ) :
    criticalPrefixSampledMatrix m n =
      criticalPrefixSampledResidual m n P + ∑ j ∈ Finset.range P, (-1 : ℝ) • criticalPrefixSampledPower m n j := by
  ext i j
  simp only [criticalPrefixSampledMatrix,criticalPrefixSampledResidual,Matrix.of_apply,
    Matrix.add_apply,Complex.add_re,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    neg_mul,one_mul,criticalPrefixSampledPower_entry,Finset.sum_neg_distrib]
  have h : (∑ x ∈ Finset.range P, criticalPhaseInversePowerCoeff x *
      criticalPhaseAliasProfile (m+n : ℕ) ((m+n : ℕ)-criticalPrefixDirectedDistance i j) (x+1)).re =
      ∑ x ∈ Finset.range P, (criticalPhaseInversePowerCoeff x *
      criticalPhaseAliasProfile (m+n : ℕ) ((m+n : ℕ)-criticalPrefixDirectedDistance i j) (x+1)).re :=
    map_sum Complex.reCLM _ _
  rw [h, add_neg_cancel_right]

/-- The entire sampled regular symbol has dimension-independent
singular counts of arbitrarily small power for every prefix. -/
theorem criticalPrefixSampledMatrix_power_bound {η : ℝ} (hη : 0 < η) :
    CriticalSingularHasPowerBound η (fun v : ℕ × ℕ => criticalPrefixSampledMatrix v.1 v.2) := by
  let p := ⌈1/η⌉₊+1
  have hp : 0 < p := by unfold p; omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hηp : 1/(p : ℝ) ≤ η := by
    apply (div_le_iff₀ hpR).mpr
    have h := (Nat.le_ceil (1/η)).trans
      (show ((⌈1/η⌉₊ : ℕ) : ℝ) ≤ p by unfold p; push_cast; linarith)
    have hh := (div_le_iff₀ hη).mp h
    linarith
  have hR : CriticalSingularHasPowerBound η
      (fun v : ℕ × ℕ => criticalPrefixSampledResidual v.1 v.2 (p+1)) := by
    obtain ⟨C,hC,h⟩ := criticalPrefixSampledResidual_count p
    exact CriticalSingularHasPowerBound.of_power hC hp hηp (D := 2) (fun v q hq => h v.1 v.2 q hq)
  have hP (j : ℕ) : CriticalSingularHasPowerBound η
      (fun v : ℕ × ℕ => criticalPrefixSampledPower v.1 v.2 j) := by
    by_cases hzero : j=0
    · subst j
      have hz (v : ℕ × ℕ) : criticalPrefixSampledPower v.1 v.2 0 = 0 := by
        unfold criticalPrefixSampledPower criticalPrefixFarAlias
        simp only [criticalPhaseInversePowerCoeff_zero,Complex.zero_re,zero_mul,neg_zero,
          zero_smul,add_zero,zero_add]
        ext i l
        simp
      simp_rw [hz]
      exact CriticalSingularHasPowerBound.zero η
    have hj : 2 ≤ j+1 := by omega
    let a := criticalPhaseInversePowerCoeff j
    have hN : CriticalSingularHasPowerBound η
        (fun v : ℕ × ℕ => Matrix.of fun i : Fin v.1 => fun l : Fin v.2 => (criticalInterfaceHilbert v.1 v.2 i l)^(j+1)) := by
      obtain ⟨C,hC,h⟩ := criticalInterfacePower_count (j+1) hj
      apply CriticalSingularHasPowerBound.of_geometric (q := (3/4 : ℝ)) hη hC (by norm_num) (by norm_num)
        (D := 1) (P := 2*(j+1))
      intro v d
      simpa using h v.1 v.2 d
    have hL := hN.reindex (fun v => Equiv.refl (Fin v.1)) (fun v => Fin.revPerm)
    have hR := hN.reindex (fun v => Fin.revPerm) (fun v => Equiv.refl (Fin v.2))
    have hF : CriticalSingularHasPowerBound η
        (fun v : ℕ × ℕ => criticalPrefixFarAlias v.1 v.2 (j+1) a) := by
      obtain ⟨C,hC,h⟩ := criticalPrefixFarAlias_count (j+1) hj a
      apply CriticalSingularHasPowerBound.of_geometric_positive (q := (3/4 : ℝ)) hη hC (by norm_num) (by norm_num)
        (D := 1) (P := 1)
      intro v d
      simpa using h v.1 v.2 d
    exact ((hL.smul hη.le (a.re*Real.pi^(j+1))).add
      (hR.smul hη.le (-a.re*(-Real.pi)^(j+1)))).add hF
  simp_rw [fun v : ℕ × ℕ => criticalPrefixSampledMatrix_eq v.1 v.2 (p+1)]
  exact hR.add (CriticalSingularHasPowerBound.sum _ (fun j _ => (hP j).smul hη.le (-1)))

end CornerActualScan
end IsingInAField
