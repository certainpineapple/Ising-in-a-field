import IsingInAField.CriticalHilbertUnitCell
import IsingInAField.CriticalHilbertMixedTrace
import IsingInAField.CriticalHilbertProductError

open Matrix MeasureTheory Set
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_coneNext_castSucc {m : ℕ} (i : Fin m) :
    coneNext i.castSucc = i.succ := by
  apply Fin.ext
  change (i.val+1)%(m+1)=i.val+1
  exact Nat.mod_eq_of_lt (by omega)

private theorem critical_coneNext_last (m : ℕ) :
    coneNext (Fin.last m) = 0 := Fin.ext (Nat.mod_self _)

private theorem criticalHilbertCarlemanCycle_eq_prod {m : ℕ} (x : Fin (m+1) → ℝ) :
    criticalHilbertCarlemanCycle x =
      ∏ i : Fin (m+1), criticalHilbertCarlemanKernel (x i) (x (coneNext i)) := by
  rw [Fin.prod_univ_castSucc]
  simp only [criticalHilbertCarlemanCycle,critical_coneNext_castSucc,critical_coneNext_last]

private theorem criticalHilbertCarlemanCycle_integrableBox (m n : ℕ) :
    IntegrableOn (@criticalHilbertCarlemanCycle m)
      (Set.univ.pi fun _ => Icc (1/2 : ℝ) (n+1/2)) := by
  let V := Set.univ.pi (fun _ : Fin (m+1) => Icc (1/2 : ℝ) (n+1/2))
  have hc : IsCompact V := isCompact_univ_pi fun _ => isCompact_Icc
  apply ContinuousOn.integrableOn_compact hc
  rw [show (@criticalHilbertCarlemanCycle m) = (fun x => ∏ i,
    criticalHilbertCarlemanKernel (x i) (x (coneNext i))) from funext criticalHilbertCarlemanCycle_eq_prod]
  apply continuousOn_finset_prod
  intro i _
  unfold criticalHilbertCarlemanKernel
  have hd : ContinuousOn (fun a : Fin (m+1) → ℝ => Real.pi*(a i+a (coneNext i))) V :=
    (continuous_const.mul ((continuous_apply i).add (continuous_apply (coneNext i)))).continuousOn
  apply ContinuousOn.div (f := fun _ => (1 : ℝ)) continuousOn_const hd
  intro z hz
  have ha := (hz i (Set.mem_univ i)).1
  have hb := (hz (coneNext i) (Set.mem_univ _)).1
  exact mul_ne_zero Real.pi_ne_zero (by linarith)

noncomputable def criticalHilbertCellWeight (i : ℕ) : ℝ :=
  Real.sqrt (2/Real.pi) * (1/((i : ℝ)+1))

private theorem criticalHilbertCell_bound {m n : ℕ} (p : Fin (m+1) → Fin n)
    (x : Fin (m+1) → ℝ) (hx : x ∈ criticalHilbertUnitCell p) :
    let A (i : Fin (m+1)) := criticalHilbertCorner n (p i) (p (coneNext i))
    let w (i : Fin n) := criticalHilbertCellWeight i.val
    0 ≤ (∏ i, A i) - criticalHilbertCarlemanCycle x ∧
      (∏ i, A i) - criticalHilbertCarlemanCycle x ≤
      ∑ r, ∏ i, if i = r then w (p i)*w (p (coneNext i)) else A i := by
  dsimp only
  let A (i : Fin (m+1)) := criticalHilbertCorner n (p i) (p (coneNext i))
  let B (i : Fin (m+1)) := criticalHilbertCarlemanKernel (x i) (x (coneNext i))
  let e (i : Fin (m+1)) := criticalHilbertCellWeight (p i).val*
    criticalHilbertCellWeight (p (coneNext i)).val
  have hl (i : Fin (m+1)) := (hx i (Set.mem_univ _)).1
  have hu (i : Fin (m+1)) := (hx i (Set.mem_univ _)).2.le
  have hden (i : Fin (m+1)) : (p i).val+(p (coneNext i)).val+1 ≤ x i+x (coneNext i) := by
    linarith [hl i,hl (coneNext i)]
  have hb (i : Fin (m+1)) : 0 ≤ B i := by
    apply div_nonneg zero_le_one
    apply mul_nonneg Real.pi_pos.le
    linarith [hl i,hl (coneNext i),show 0 ≤ ((p i).val : ℝ) by positivity,
      show 0 ≤ ((p (coneNext i)).val : ℝ) by positivity]
  have hba (i : Fin (m+1)) : B i ≤ A i := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (hden i) Real.pi_pos.le
  have he (i : Fin (m+1)) : A i-B i ≤ e i := by
    change A i - 1/(Real.pi*(x i+x (coneNext i))) ≤ _
    have h := criticalHilbertCorner_cell_rankOne_error (p i) (p (coneNext i))
      (x i) (x (coneNext i)) (hl i) (hu i) (hl _) (hu _)
    refine h.trans_eq ?_
    unfold e criticalHilbertCellWeight
    rw [show (Real.sqrt (2/Real.pi)*(1/((p i).val+1))) *
        (Real.sqrt (2/Real.pi)*(1/((p (coneNext i)).val+1))) =
        (Real.sqrt (2/Real.pi))^2*(1/((p i).val+1))*(1/((p (coneNext i)).val+1)) by ring,
      Real.sq_sqrt (by positivity)]
  rw [criticalHilbertCarlemanCycle_eq_prod]
  exact ⟨sub_nonneg.mpr (Finset.prod_le_prod (fun i _ => hb i) (fun i _ => hba i)),
    critical_product_diff_le A B e hb hba he Finset.univ⟩

/-- Uniform error between the discrete trace and the actual continuum
cycle on its unit-cell box, using one rank-one factor for each edge. -/
theorem criticalHilbertCorner_trace_carleman_bound (m n : ℕ) :
    let I := ∫ x : Fin (m+1) → ℝ in Set.univ.pi (fun _ => Icc (1/2 : ℝ) (n+1/2)),
      criticalHilbertCarlemanCycle x
    0 ≤ Matrix.trace ((criticalHilbertCorner n)^(m+1))-I ∧
    Matrix.trace ((criticalHilbertCorner n)^(m+1))-I ≤
      (m+1 : ℝ)*(4/Real.pi)^m*((2/Real.pi)*(Real.pi^2/6)) := by
  classical
  dsimp only
  let w (i : Fin n) := criticalHilbertCellWeight i.val
  let V := Set.univ.pi (fun _ : Fin (m+1) => Icc (1/2 : ℝ) (n+1/2))
  have hV : MeasurableSet V := (isCompact_univ_pi fun _ => isCompact_Icc).isClosed.measurableSet
  have hVi : IntegrableOn (@criticalHilbertCarlemanCycle m) V :=
    criticalHilbertCarlemanCycle_integrableBox m n
  have hsub (p : Fin (m+1) → Fin n) : criticalHilbertUnitCell p ⊆ V := by
    intro x hx i hi
    have h := hx i hi
    have h₁ : 0 ≤ ((p i).val : ℝ) := by positivity
    have h₂ : ((p i).val : ℝ)+1 ≤ n := by exact_mod_cast (p i).isLt
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hI :
      (∫ x in V, @criticalHilbertCarlemanCycle m x) =
        ∑ p : Fin (m+1) → Fin n, ∫ x in criticalHilbertUnitCell p, criticalHilbertCarlemanCycle x := by
    have hE : (Set.univ.pi fun _ : Fin (m+1) => Ico (1/2 : ℝ) (n+1/2)) =ᵐ[volume] V := by
      rw [volume_pi]
      exact Measure.ae_eq_set_pi fun _ _ => Ico_ae_eq_Icc
    rw [← setIntegral_congr_set hE]
    apply criticalHilbertUnitCell_integral_sum
    exact hVi.mono_set fun x hx i hi => ⟨(hx i hi).1,(hx i hi).2.le⟩
  have hlocal (p : Fin (m+1) → Fin n) :
      let A (i : Fin (m+1)) := criticalHilbertCorner n (p i) (p (coneNext i))
      let B := ∫ x in criticalHilbertUnitCell p, criticalHilbertCarlemanCycle x
      0 ≤ (∏ i, A i)-B ∧
      (∏ i, A i)-B ≤ ∑ r, ∏ i, if i = r then w (p i)*w (p (coneNext i)) else A i := by
    let A (i : Fin (m+1)) := criticalHilbertCorner n (p i) (p (coneNext i))
    let b₀ := ∏ i, A i
    let b₁ := ∑ r, ∏ i, if i = r then w (p i)*w (p (coneNext i)) else A i
    let S := criticalHilbertUnitCell p
    have hS : MeasurableSet S := criticalHilbertUnitCell_measurable p
    have hCi : IntegrableOn (@criticalHilbertCarlemanCycle m) S := hVi.mono_set (hsub p)
    have hconst (c : ℝ) : IntegrableOn (fun _ : Fin (m+1) → ℝ => c) S :=
      integrableOn_const.2 (Or.inr (by rw [criticalHilbertUnitCell_volume]; exact ENNReal.one_lt_top))
    have heq (c : ℝ) : (∫ _ in S, c) = c := by
      rw [setIntegral_const,measureReal_def,criticalHilbertUnitCell_volume,ENNReal.toReal_one,one_smul]
    have hneg : (∫ x in S, criticalHilbertCarlemanCycle x) ≤ ∫ _ in S, b₀ :=
      setIntegral_mono_on hCi (hconst _) hS fun x hx => by
        have h := (criticalHilbertCell_bound p x hx).1
        exact sub_nonneg.mp h
    have hpos : (∫ _ in S, b₀-b₁) ≤ ∫ x in S, criticalHilbertCarlemanCycle x :=
      setIntegral_mono_on (hconst _) hCi hS fun x hx => by
        have h := (criticalHilbertCell_bound p x hx).2
        linarith
    rw [heq] at hneg hpos
    exact ⟨sub_nonneg.mpr hneg,by linarith⟩
  have hw : (∑ i : Fin n, (w i)^2) ≤ (2/Real.pi)*(Real.pi^2/6) := by
    have he (i : Fin n) : (w i)^2 = (2/Real.pi)*(1/((i.val : ℝ)+1))^2 := by
      unfold w criticalHilbertCellWeight
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    simp_rw [he,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (criticalHilbertCell_rankOne_weight_sq n) (by positivity)
  change 0 ≤ Matrix.trace _ - (∫ x in V, criticalHilbertCarlemanCycle x) ∧ _
  rw [hI,coneCycle_trace_eq_cyclic_rows,← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun p _ => (hlocal p).1
  · calc
      _ ≤ ∑ p : Fin (m+1) → Fin n, ∑ r : Fin (m+1), ∏ i : Fin (m+1),
          if i=r then w (p i)*w (p (coneNext i))
          else criticalHilbertCorner n (p i) (p (coneNext i)) :=
        Finset.sum_le_sum fun p _ => (hlocal p).2
      _ = (m+1 : ℝ) * dotProduct w (((criticalHilbertCorner n)^m).mulVec w) := by
        rw [Finset.sum_comm]
        simp_rw [critical_mixed_cycle_rankOne]
        simp
      _ ≤ _ := by
        rw [mul_assoc (↑m+1 : ℝ) ((4/Real.pi)^m)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (criticalHilbertCorner_power_quadratic_le n m w).trans
          (mul_le_mul_of_nonneg_left hw (by positivity))

end CornerActualScan
end IsingInAField
