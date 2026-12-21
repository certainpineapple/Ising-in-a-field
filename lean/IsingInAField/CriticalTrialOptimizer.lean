import IsingInAField.CriticalTrialPairContinuity
import Mathlib.Topology.Order.Compact

open Matrix
open scoped Matrix.L2OpNorm

namespace IsingInAField
namespace CornerActualScan

/-- Manuscript objective: ratio of Euclidean operator norms; the
zero pair may be included with value zero without changing the maximum. -/
noncomputable def criticalTrialObjective {D : ℕ} (q : ℝ)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  ‖criticalTrialB q A‖ / ‖criticalTrialE A‖

noncomputable def criticalTrialFD (D : ℕ) (q : ℝ) : ℝ :=
  sSup (Set.range (criticalTrialObjective (D:=D) q))

private theorem criticalTrialObjective_nonneg {D : ℕ} (q : ℝ)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) : 0 ≤ criticalTrialObjective q A :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem criticalTrialPair_coords_smul {D : ℕ} (r : ℂ) (x : CriticalTrialCoords D) :
    criticalTrialPairFromCoords (r • x) = r • criticalTrialPairFromCoords x := by
  funext b
  ext i j
  rfl

private theorem criticalTrialObjective_smul {D : ℕ} (q : ℝ) (A : Bool → Matrix (Fin D) (Fin D) ℂ)
    (r : ℝ) (hr : r≠0) : criticalTrialObjective q ((r : ℂ) • A) = criticalTrialObjective q A := by
  unfold criticalTrialObjective
  rw [criticalTrialE_smul_real,criticalTrialB_smul_real,norm_smul,norm_smul,
    Complex.norm_of_nonneg (sq_nonneg r),mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

private theorem criticalTrialE_coords_nonzero {D : ℕ} (x : CriticalTrialCoords D) (hx : x≠0) :
    criticalTrialE (criticalTrialPairFromCoords x)≠0 := by
  intro h
  apply hx
  ext i
  rcases i with ⟨a,i,j⟩
  exact congrFun (congrFun (congrFun ((criticalTrialE_eq_zero_iff _).mp h) a) i) j

private theorem criticalTrialObjective_coords_continuousOn {D : ℕ} (q : ℝ) :
    ContinuousOn (fun x : CriticalTrialCoords D => criticalTrialObjective q (criticalTrialPairFromCoords x))
      (Metric.sphere 0 1) := by
  unfold criticalTrialObjective
  refine (criticalTrialB_coords_continuous D q).norm.continuousOn.div
    (criticalTrialE_coords_continuous D).norm.continuousOn ?_
  intro x hx
  apply norm_ne_zero_iff.mpr
  apply criticalTrialE_coords_nonzero
  intro he
  rw [mem_sphere_zero_iff_norm,he,norm_zero] at hx
  exact zero_ne_one hx

/-- Compactness on the Frobenius unit sphere realizes the supremum on
the original ratio domain, then rescales to norm E_A = 1 without
changing that value. -/
theorem criticalTrialFD_attained {D : ℕ} [NeZero D] (q : ℝ) :
    ∃ A : Bool → Matrix (Fin D) (Fin D) ℂ,
      criticalTrialE_singularNorm A=1 ∧
      criticalLargestSingular (criticalTrialB q A)=criticalTrialFD D q ∧
      ∀ B : Bool → Matrix (Fin D) (Fin D) ℂ, criticalTrialObjective q B≤criticalTrialFD D q := by
  let S := Metric.sphere (0 : CriticalTrialCoords D) 1
  let funO : CriticalTrialCoords D → ℝ := fun x => criticalTrialObjective q (criticalTrialPairFromCoords x)
  have hS : S.Nonempty := by
    refine ⟨EuclideanSpace.single (false,0,0) 1,?_⟩
    change _ ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm,EuclideanSpace.norm_single,norm_one]
  obtain ⟨x,hx,hmax⟩ := (isCompact_sphere (0 : CriticalTrialCoords D) 1).exists_isMaxOn
    hS (criticalTrialObjective_coords_continuousOn q)
  let A := criticalTrialPairFromCoords x
  have hupper (B : Bool → Matrix (Fin D) (Fin D) ℂ) : criticalTrialObjective q B≤funO x := by
    let y := criticalTrialCoordsFromPair B
    by_cases hy : y=0
    · have hb : B=0 := by
        rw [← criticalTrialPairFromCoords_roundTrip B, show criticalTrialCoordsFromPair B=0 from hy]
        rfl
      rw [hb]
      have he : criticalTrialE (0 : Bool → Matrix (Fin D) (Fin D) ℂ)=0 :=
        (criticalTrialE_eq_zero_iff _).mpr rfl
      unfold criticalTrialObjective
      rw [he,norm_zero,div_zero]
      exact criticalTrialObjective_nonneg q A
    · have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let r := ‖y‖⁻¹
      have hr : 0<r := inv_pos.mpr hnorm
      have hnormed : (r : ℂ) • y ∈ S := by
        change (r : ℂ) • y ∈ Metric.sphere 0 1
        rw [mem_sphere_zero_iff_norm,norm_smul,Complex.norm_of_nonneg hr.le]
        exact inv_mul_cancel₀ hnorm.ne'
      have hh := hmax hnormed
      change funO ((r : ℂ) • y) ≤ funO x at hh
      change criticalTrialObjective q (criticalTrialPairFromCoords ((r : ℂ) • y)) ≤ funO x at hh
      rwa [criticalTrialPair_coords_smul,criticalTrialObjective_smul _ _ _ hr.ne',
        criticalTrialPairFromCoords_roundTrip B] at hh
  have hF : criticalTrialFD D q=funO x :=
    (show IsGreatest (Set.range (criticalTrialObjective (D:=D) q)) (funO x) from
      ⟨⟨A,rfl⟩,by rintro _ ⟨B,rfl⟩; exact hupper B⟩).csSup_eq
  have hE : 0 < ‖criticalTrialE A‖ := by
    apply norm_pos_iff.mpr
    apply criticalTrialE_coords_nonzero
    intro he
    rw [mem_sphere_zero_iff_norm,he,norm_zero] at hx
    exact zero_ne_one hx
  let r := (Real.sqrt ‖criticalTrialE A‖)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hE)
  let A' := (r : ℂ) • A
  have hE' : ‖criticalTrialE A'‖=1 := by
    unfold A'
    rw [criticalTrialE_smul_real,norm_smul,Complex.norm_of_nonneg (sq_nonneg r)]
    unfold r
    rw [inv_pow,Real.sq_sqrt hE.le,inv_mul_cancel₀ hE.ne']
  have hnorm : criticalTrialE_singularNorm A'=1 := by
    change criticalLargestSingular (criticalTrialE A')=1
    rwa [criticalLargestSingular_eq_l2Norm]
  have hB : criticalLargestSingular (criticalTrialB q A')=criticalTrialFD D q := by
    rw [criticalLargestSingular_eq_l2Norm,hF]
    have hh := criticalTrialObjective_smul q A r hr.ne'
    change ‖criticalTrialB q A'‖ / ‖criticalTrialE A'‖ = funO x at hh
    rwa [hE',div_one] at hh
  exact ⟨A',hnorm,hB,fun B => hF.symm ▸ hupper B⟩

/-- A one-component test pair has a strictly positive objective,
so the positive logarithm in the pressure normalization is defined. -/
theorem criticalTrialFD_pos {D : ℕ} [NeZero D] (q : ℝ) : 0 < criticalTrialFD D q := by
  let A : Bool → Matrix (Fin D) (Fin D) ℂ := fun a => if a then 0 else 1
  let t : Bool × (Fin D × Fin D) := (false,0,0)
  have hA : A≠0 := by
    intro he
    have hx := congrFun (congrFun (congrFun he false) 0) 0
    simp [A] at hx
  have hB : criticalTrialB q A≠0 := by
    intro he
    have ht := congrFun (congrFun he t) t
    have hentry : criticalTrialB q A t t = ((1+q^4 : ℝ) : ℂ) := by
      simp [criticalTrialB,criticalTrialPencil,criticalLocalColumn,A,t,Fintype.sum_bool,
        Complex.star_def,Complex.conj_ofReal]
      push_cast
      ring
    rw [hentry] at ht
    have hz : (1+q^4 : ℝ)=0 := Complex.ofReal_injective (by simpa using ht)
    nlinarith [sq_nonneg (q^2)]
  have hE : criticalTrialE A≠0 := fun he => hA ((criticalTrialE_eq_zero_iff _).mp he)
  obtain ⟨B,_,_,hmax⟩ := criticalTrialFD_attained (D:=D) q
  exact (div_pos (norm_pos_iff.mpr hB) (norm_pos_iff.mpr hE)).trans_le (hmax A)

end CornerActualScan
end IsingInAField
