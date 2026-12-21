import IsingInAField.CriticalPhysicalEigenbasis
import IsingInAField.CriticalGaussianTopProjector
import IsingInAField.CriticalGridOrdering

open Matrix Filter
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalPhysicalGridValue (L : ℕ) (anti : Bool) : ℝ :=
  (Real.exp (-criticalSquareCoupling) / Real.cosh criticalSquareCoupling)^L *
    Real.exp (criticalGridTopEnergy L anti)

private def criticalPhysicalPlusSign (n : ℕ) : CriticalPhysicalSign (n+2) :=
  ⟨(true,fun _ => false),by simp [criticalMomentumParity,criticalSignAssignmentParity,chainSpin]⟩

private theorem criticalPhysicalPlusSign_value (n : ℕ) :
    criticalPhysicalSignedValue (n+2) true (fun _ => false) = criticalPhysicalGridValue (n+2) true := by
  unfold criticalPhysicalSignedValue criticalPhysicalGridValue
  rw [criticalSignedEnergy_allPlus _ (by omega)]

private theorem criticalPhysicalOdd_top (n : ℕ) :
    ∃ p : CriticalPhysicalSign (n+2), p.val.1 = false ∧
      criticalPhysicalSignedValue (n+2) p.val.1 p.val.2 = criticalPhysicalGridValue (n+2) false := by
  obtain ⟨s,hs,he⟩ := criticalPeriodicEnergy_odd_top (n+2) (by omega)
  have hS : (criticalSignAssignmentParity s : ℂ) = criticalMomentumParity false := by
    simp [criticalMomentumParity,hs]
  exact ⟨⟨(false,s),hS⟩,rfl,by simp [criticalPhysicalSignedValue,criticalPhysicalGridValue,he]⟩

private theorem criticalPhysical_value_le_odd_of_ne_plus (n : ℕ)
    (h : criticalGridTopEnergy (n+2) true -
        2*criticalModeDispersion (Real.pi/((n+2 : ℕ) : ℝ)) < criticalGridTopEnergy (n+2) false)
    (p : CriticalPhysicalSign (n+2)) (hp : p ≠ criticalPhysicalPlusSign n) :
    criticalPhysicalSignedValue (n+2) p.val.1 p.val.2 ≤ criticalPhysicalGridValue (n+2) false := by
  unfold criticalPhysicalSignedValue criticalPhysicalGridValue
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rcases p with ⟨⟨b,s⟩,hs⟩
  cases b
  · exact criticalSignedEnergy_le_gridTop (n+2) (by omega) false s
  · have hS : s ≠ (fun _ => false) := by
      intro h'
      subst s
      exact hp rfl
    have hη : criticalSignAssignmentParity s = 1 := by
      exact_mod_cast (show (criticalSignAssignmentParity s : ℂ) = 1
        from hs.trans (by simp [criticalMomentumParity]))
    exact (criticalAntiperiodicEnergy_strict (by omega) s hS hη).trans h.le

theorem criticalPhysicalGridValue_pos (L : ℕ) (anti : Bool) :
    0 < criticalPhysicalGridValue L anti := by
  unfold criticalPhysicalGridValue
  positivity

set_option maxHeartbeats 500000 in
/-- The true top two physical eigenvalues and the unique Majorana
projector of the larger one, for all sufficiently large widths. -/
theorem criticalPeriodic_top_two_and_projector :
    ∀ᶠ n : ℕ in atTop,
      let L := n+2
      let largest := criticalPhysicalGridValue L true
      let second := criticalPhysicalGridValue L false
      second < largest ∧ criticalPeriodicHasEigenvalue L largest ∧ criticalPeriodicHasEigenvalue L second ∧
      (∀ z : ℂ, criticalPeriodicHasEigenvalue L z → z = largest ∨ z.re ≤ second) ∧
      ∀ v : Bits L → ℂ,
        (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer L)).mulVec v =
          (largest : ℂ) • v ↔
          (criticalJointProjector 1 (criticalPhaseMatrix L true) (by simp)
            (Matrix.mul_eq_one_comm.mp (criticalPhaseMatrix_orthogonal L (by omega) true))
            (fun _ => false)).mulVec v = v := by
  have he := (tendsto_add_atTop_iff_nat 2).2
    (show Tendsto (fun n : ℕ => n) atTop atTop from tendsto_id)
  have H := he.eventually criticalGridTopEnergy_eventually_order
  filter_upwards [H] with n hn
  dsimp only at hn ⊢
  have hlt : criticalPhysicalGridValue (n+2) false < criticalPhysicalGridValue (n+2) true := by
    unfold criticalPhysicalGridValue
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hn.1) (by positivity)
  have hp := criticalPhysicalPlusSign_value n
  obtain ⟨p,_,hQ⟩ := criticalPhysicalOdd_top n
  refine ⟨hlt,(criticalPeriodicHasEigenvalue_iff n _).mpr ⟨criticalPhysicalPlusSign n, by exact_mod_cast hp⟩,
    (criticalPeriodicHasEigenvalue_iff n _).mpr ⟨p,by exact_mod_cast hQ⟩,?_,?_⟩
  · intro z hz
    obtain ⟨p,rfl⟩ := (criticalPeriodicHasEigenvalue_iff n z).mp hz
    by_cases hP : p = criticalPhysicalPlusSign n
    · subst p
      left
      exact_mod_cast hp
    · right
      simpa only [Complex.ofReal_re] using criticalPhysical_value_le_odd_of_ne_plus n hn.2 p hP
  · intro v
    have hu (q : CriticalPhysicalSign (n+2))
        (hq : (criticalPhysicalSignedValue (n+2) q.val.1 q.val.2 : ℂ) =
          criticalPhysicalSignedValue (n+2) (criticalPhysicalPlusSign n).val.1
            (criticalPhysicalPlusSign n).val.2) : q = criticalPhysicalPlusSign n := by
      by_contra hn'
      have hle := criticalPhysical_value_le_odd_of_ne_plus n hn.2 q hn'
      have heq := Complex.ofReal_injective hq
      change _ = criticalPhysicalSignedValue (n+2) true (fun _ => false) at heq
      rw [hp] at heq
      rw [heq] at hle
      exact (not_le_of_gt hlt) hle
    have h := criticalPhysical_eigenprojector_unique n (criticalPhysicalPlusSign n) hu v
    dsimp only [criticalPhysicalPlusSign] at h
    rw [hp,criticalGaussian_allPlus_eq_phaseProjector] at h
    exact h

end CornerActualScan
end IsingInAField
