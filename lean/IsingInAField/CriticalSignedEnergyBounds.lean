import IsingInAField.CriticalPhysicalSignedSpectrum
import IsingInAField.CriticalDispersionMultiset

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The two top sector log energies before the common physical scalar. -/
noncomputable def criticalGridTopEnergy (L : ℕ) (anti : Bool) : ℝ :=
  (1/2) * ∑ j : Fin L, criticalModeDispersion (criticalMomentumAngle anti j)

private theorem criticalSignedModeWeights_sum (L : ℕ) (hL : 0 < L) (anti : Bool) :
    (∑ j : Fin L, criticalSignedModeWeights L anti j) =
      ∑ j : Fin L, criticalModeDispersion (criticalMomentumAngle anti j) :=
  congrArg Multiset.sum (criticalSignedModeWeights_multiset L hL anti)

private theorem criticalSignedModeWeights_mem_grid {L : ℕ} (hL : 0 < L)
    (anti : Bool) (j : Fin L) :
    ∃ k : Fin L, criticalModeDispersion (criticalMomentumAngle anti k) =
      criticalSignedModeWeights L anti j := by
  classical
  have h : criticalSignedModeWeights L anti j ∈
      (Finset.univ.val : Multiset (Fin L)).map (criticalSignedModeWeights L anti) :=
    Multiset.mem_map.mpr ⟨j,by simp,rfl⟩
  rw [criticalSignedModeWeights_multiset L hL anti] at h
  obtain ⟨k,_,hk⟩ := Multiset.mem_map.mp h
  exact ⟨k,hk⟩

theorem criticalSignedModeWeights_nonneg {L : ℕ} (hL : 0 < L)
    (anti : Bool) (j : Fin L) : 0 ≤ criticalSignedModeWeights L anti j := by
  obtain ⟨k,hk⟩ := criticalSignedModeWeights_mem_grid hL anti j
  rw [← hk]
  exact criticalGridDispersion_nonneg anti k

theorem criticalSignedEnergy_allPlus (L : ℕ) (hL : 0 < L) (anti : Bool) :
    criticalSignedEnergy L anti (fun _ => false) = criticalGridTopEnergy L anti := by
  unfold criticalSignedEnergy criticalGridTopEnergy
  simp [chainSpin,criticalSignedModeWeights_sum L hL anti]

private theorem criticalSignAssignmentParity_count {L : ℕ} (s : Bits L) :
    criticalSignAssignmentParity s = (-1 : ℝ)^(Finset.univ.filter (fun j => s j)).card := by
  classical
  unfold criticalSignAssignmentParity
  simp only [chainSpin,Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const]

theorem criticalSignedEnergy_loss (L : ℕ) (hL : 0 < L) (anti : Bool) (s : Bits L) :
    criticalGridTopEnergy L anti - criticalSignedEnergy L anti s =
      ∑ j ∈ Finset.univ.filter (fun j => s j), criticalSignedModeWeights L anti j := by
  classical
  rw [← criticalSignedEnergy_allPlus L hL anti]
  unfold criticalSignedEnergy
  simp only [chainSpin,Bool.false_eq_true,if_false,mul_one]
  rw [← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases hj : s j
  · simp [hj]
  · simp [hj]; ring

theorem criticalSignedEnergy_le_gridTop (L : ℕ) (hL : 0 < L) (anti : Bool) (s : Bits L) :
    criticalSignedEnergy L anti s ≤ criticalGridTopEnergy L anti := by
  apply sub_nonneg.mp
  rw [criticalSignedEnergy_loss L hL anti]
  exact Finset.sum_nonneg fun j _ => criticalSignedModeWeights_nonneg hL anti j

private theorem criticalAntiperiodic_angle_bounds {L : ℕ} (j : Fin L) :
    Real.pi / (L : ℝ) ≤ criticalMomentumAngle true j ∧
      criticalMomentumAngle true j ≤ 2*Real.pi - Real.pi / (L : ℝ) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : (j.val : ℝ)+1 ≤ (L : ℝ) := by exact_mod_cast j.isLt
  simp only [criticalMomentumAngle,if_true]
  constructor
  · apply div_le_div_of_nonneg_right _ hL.le
    nlinarith [Real.pi_pos,show (0 : ℝ) ≤ j.val by positivity]
  · apply (div_le_iff₀ hL).2
    rw [sub_mul,div_mul_cancel₀ _ hL.ne']
    nlinarith [Real.pi_pos]

/-- The smallest nonzero critical antiperiodic dispersion is bounded
below by the dispersion at the endpoint of its shifted grid. -/
theorem criticalAntiperiodicDispersion_lower {L : ℕ} (j : Fin L) :
    criticalModeDispersion (Real.pi / (L : ℝ)) ≤
      criticalModeDispersion (criticalMomentumAngle true j) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  let θ := criticalMomentumAngle true j
  let α := Real.pi / (L : ℝ)
  have hh := criticalAntiperiodic_angle_bounds j
  have hα : 0 ≤ α := by positivity
  have aux (x : ℝ) (hx₁ : α ≤ x) (hx₂ : x ≤ Real.pi) :
      criticalModeDispersion α ≤ criticalModeDispersion x := by
    unfold criticalModeDispersion
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.arsinh_le_arsinh.2
    apply Real.strictMonoOn_sin.monotoneOn
    · exact ⟨by linarith [Real.pi_pos],by linarith⟩
    · exact ⟨by linarith [Real.pi_pos],by linarith⟩
    · linarith
  by_cases hθ : θ ≤ Real.pi
  · exact aux θ hh.1 hθ
  · rw [← criticalModeDispersion_reflect θ]
    exact aux _ (by linarith [hh.2]) (by linarith)

theorem criticalAntiperiodicEnergy_strict {L : ℕ} (hL : 0 < L) (s : Bits L)
    (hs : s ≠ (fun _ => false)) (hp : criticalSignAssignmentParity s = 1) :
    criticalSignedEnergy L true s ≤
      criticalGridTopEnergy L true - 2*criticalModeDispersion (Real.pi/(L : ℝ)) := by
  classical
  let J := Finset.univ.filter (fun j : Fin L => s j)
  let γ := criticalModeDispersion (Real.pi/(L : ℝ))
  have hJ : J.Nonempty := by
    by_contra! h
    apply hs
    funext j
    cases hj : s j
    · rfl
    · exact False.elim (h ⟨j,by simp [J,hj]⟩)
  have he : Even J.card := by
    rw [criticalSignAssignmentParity_count] at hp
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hp
  have h₂ : 2 ≤ J.card := by
    have := Finset.card_pos.mpr hJ
    obtain ⟨k,hk⟩ := he
    omega
  have hγ : 0 ≤ γ := by
    unfold γ criticalModeDispersion
    apply mul_nonneg (by norm_num)
    rw [Real.arsinh_nonneg_iff]
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
      exact (div_le_self (by positivity) (by norm_num)).trans (div_le_self Real.pi_pos.le hL'))
  have hw (j : Fin L) : γ ≤ criticalSignedModeWeights L true j := by
    obtain ⟨k,hk⟩ := criticalSignedModeWeights_mem_grid hL true j
    exact hk ▸ criticalAntiperiodicDispersion_lower k
  have hsum : (2 : ℝ)*γ ≤ ∑ j ∈ J, criticalSignedModeWeights L true j := by
    calc
      _ ≤ (J.card : ℝ) * γ := mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) hγ
      _ = ∑ _j ∈ J, γ := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hw j
  have hLoss := criticalSignedEnergy_loss L hL true s
  change criticalGridTopEnergy L true-criticalSignedEnergy L true s = ∑ j ∈ J, _ at hLoss
  linarith

theorem criticalPeriodicEnergy_odd_top (L : ℕ) (hL : 0 < L) :
    ∃ s : Bits L, criticalSignAssignmentParity s = -1 ∧
      criticalSignedEnergy L false s = criticalGridTopEnergy L false := by
  classical
  let z : Fin L := ⟨0,hL⟩
  have hz : criticalModeDispersion (criticalMomentumAngle false z) = 0 := by
    simp [criticalMomentumAngle,criticalModeDispersion,z,Real.arsinh_zero]
  have hm : (0 : ℝ) ∈ (Finset.univ.val : Multiset (Fin L)).map
      (fun j => criticalModeDispersion (criticalMomentumAngle false j)) :=
    Multiset.mem_map.mpr ⟨z,by simp,hz⟩
  rw [← criticalSignedModeWeights_multiset L hL false] at hm
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp hm
  let s : Bits L := fun k => decide (k = j)
  have he : Finset.univ.filter (fun k => s k) = {j} := by ext; simp [s]
  refine ⟨s,?_,?_⟩
  · rw [criticalSignAssignmentParity_count,he,Finset.card_singleton,pow_one]
  · have h := criticalSignedEnergy_loss L hL false s
    rw [he,Finset.sum_singleton,hj,sub_eq_zero] at h
    exact h.symm

end CornerActualScan
end IsingInAField
