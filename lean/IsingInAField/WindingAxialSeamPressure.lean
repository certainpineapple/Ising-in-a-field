import IsingInAField.WindingAxialSeamGeometry
import IsingInAField.WindingDisagreementGKS
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace IsingInAField

/-- Per-site pressure of the indexed-bond torus partition. -/
noncomputable def windingTorusPressure (w l shift : ℕ) (K h : ℝ) : ℝ :=
  Real.log (windingTorusPartition w l shift K h) / (w * l : ℕ)

/-- The rectangular (R_j) of the winding forms. -/
noncomputable def windingFormR (m j : ℕ) (K h : ℝ) : ℝ :=
  windingTorusPressure m (j * m) 0 K h

/-- The diagonal (D_j) of the winding forms. An east wrap shifts the
representative vertical coordinate by (-m) modulo (jm). -/
noncomputable def windingFormD (m j : ℕ) (K h : ℝ) : ℝ :=
  windingTorusPressure m (j * m) ((j - 1) * m) K h

/-- The three-cover winding form on the actual rectangular and diagonal
pressures. -/
noncomputable def windingFormC (m : ℕ) (K h : ℝ) : ℝ :=
  (2 * windingFormR m 2 K h + windingFormD m 2 K h - windingFormR m 1 K h) / 2

private theorem windingTorusPartition_pos (w l shift : ℕ) (K h : ℝ) :
    0 < windingTorusPartition w l shift K h :=
  windingBasePartition_pos _ _ _ _

private theorem winding_ratio_exp_pressure_difference (m : ℕ) (hm : 0 < m)
    (z z₀ : ℝ) (hz : 0 < z) (hz₀ : 0 < z₀) :
    z / z₀^2 =
      Real.exp (2 * (m : ℝ)^2 *
        (Real.log z / (2 * (m : ℝ)^2) - Real.log z₀ / (m : ℝ)^2)) := by
  have hpos : 0 < z / z₀^2 := div_pos hz (pow_pos hz₀ 2)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have heq : Real.log (z / z₀^2) =
      2 * (m : ℝ)^2 * (Real.log z / (2 * (m : ℝ)^2) - Real.log z₀ / (m : ℝ)^2) := by
    rw [Real.log_div hz.ne' (pow_pos hz₀ 2).ne', Real.log_pow]
    push_cast
    field_simp [hm']
    ring
  rw [← heq, Real.exp_log hpos]

theorem windingNorthSeamRatio_eq_exp (m : ℕ) (hm : 0 < m) (K h : ℝ) :
    windingCoverRatio (Prod.fst : WindingTorusEdge m m → WindingTorusSite m m)
      (windingTorusDestination 0) (fun _ => K) (fun _ => h) (windingTorusSeamTwist false true) =
      Real.exp (2 * (m : ℝ)^2 * (windingFormR m 2 K h - windingFormR m 1 K h)) := by
  unfold windingCoverRatio windingFormR windingTorusPressure
  rw [windingNorthSeamPartition_eq_rectangle_or_diagonal]
  simp only [Bool.false_eq_true, if_false, one_mul, two_mul, Nat.cast_mul, Nat.cast_add]
  change windingTorusPartition m (m + m) 0 K h / (windingTorusPartition m m 0 K h)^2 = _
  have h := winding_ratio_exp_pressure_difference m hm
    (windingTorusPartition m (m + m) 0 K h) (windingTorusPartition m m 0 K h)
    (windingTorusPartition_pos _ _ _ _ _) (windingTorusPartition_pos _ _ _ _ _)
  simpa only [pow_two, two_mul, mul_add] using h

theorem windingEastSeamRatio_eq_exp (m : ℕ) (hm : 0 < m) (K h : ℝ) :
    windingCoverRatio (Prod.fst : WindingTorusEdge m m → WindingTorusSite m m)
      (windingTorusDestination 0) (fun _ => K) (fun _ => h) (windingTorusSeamTwist true false) =
      Real.exp (2 * (m : ℝ)^2 * (windingFormR m 2 K h - windingFormR m 1 K h)) := by
  unfold windingCoverRatio
  rw [windingEastSeamPartition_eq_north]
  exact windingNorthSeamRatio_eq_exp m hm K h

theorem windingBothSeamsRatio_eq_exp (m : ℕ) (hm : 0 < m) (K h : ℝ) :
    windingCoverRatio (Prod.fst : WindingTorusEdge m m → WindingTorusSite m m)
      (windingTorusDestination 0) (fun _ => K) (fun _ => h) (windingTorusSeamTwist true true) =
      Real.exp (2 * (m : ℝ)^2 * (windingFormD m 2 K h - windingFormR m 1 K h)) := by
  unfold windingCoverRatio windingFormD windingFormR windingTorusPressure
  rw [windingNorthSeamPartition_eq_rectangle_or_diagonal]
  simp only [ite_true, one_mul, two_mul, Nat.cast_mul, Nat.cast_add, Nat.reduceSub]
  change windingTorusPartition m (m + m) m K h / (windingTorusPartition m m 0 K h)^2 = _
  have h := winding_ratio_exp_pressure_difference m hm
    (windingTorusPartition m (m + m) m K h) (windingTorusPartition m m 0 K h)
    (windingTorusPartition_pos _ _ _ _ _) (windingTorusPartition_pos _ _ _ _ _)
  simpa only [pow_two, two_mul, mul_add] using h

private theorem windingTorusSeamTwist_xor {m : ℕ} :
    (fun e : WindingTorusEdge m m =>
      windingTorusSeamTwist true false e ^^ windingTorusSeamTwist false true e) =
      windingTorusSeamTwist true true := by
  funext e
  rcases e with ⟨v, dir⟩
  cases dir <;> simp [windingTorusSeamTwist]

/-- The two axial covers and the diagonal double cover give the original
pressure chain (2R_2-t le C_m le D_2 le t). -/
theorem windingFormC_cover_bounds (m : ℕ) (hm : 0 < m) (K h : ℝ)
    (hK : 0 ≤ K) (hh : 0 ≤ h) :
    2 * windingFormR m 2 K h - windingFormR m 1 K h ≤ windingFormC m K h ∧
      windingFormC m K h ≤ windingFormD m 2 K h ∧
      windingFormD m 2 K h ≤ windingFormR m 1 K h := by
  have hP := windingCoverRatio_mul_le_xor (Prod.fst : WindingTorusEdge m m → WindingTorusSite m m)
    (windingTorusDestination 0) (fun _ => K) (fun _ => h) (fun _ => hK) (fun _ => hh)
    (windingTorusSeamTwist true false) (windingTorusSeamTwist false true)
  rw [windingTorusSeamTwist_xor, windingEastSeamRatio_eq_exp m hm,
    windingNorthSeamRatio_eq_exp m hm, windingBothSeamsRatio_eq_exp m hm, ← Real.exp_add,
    Real.exp_le_exp] at hP
  have hD := (windingCoverRatio_pos_le_one
    (Prod.fst : WindingTorusEdge m m → WindingTorusSite m m)
    (windingTorusDestination 0) (fun _ => K) (fun _ => hK) (fun _ => h)
    (windingTorusSeamTwist true true)).2
  rw [windingBothSeamsRatio_eq_exp m hm, ← Real.exp_zero, Real.exp_le_exp] at hD
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hfactor : 0 < 2 * (m : ℝ)^2 := mul_pos (by norm_num) (pow_pos hm' _)
  have h1 : 2 * windingFormR m 2 K h - windingFormR m 1 K h ≤ windingFormD m 2 K h := by
    apply (mul_le_mul_left hfactor).1
    linarith only [hP]
  have h2 : windingFormD m 2 K h ≤ windingFormR m 1 K h := by
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right hD hfactor
  unfold windingFormC
  exact ⟨by linarith only [h1], by linarith only [h1], h2⟩

theorem windingFormC_cover_gaps (m : ℕ) (K h : ℝ) :
    windingFormC m K h - (2 * windingFormR m 2 K h - windingFormR m 1 K h) =
      (windingFormD m 2 K h - 2 * windingFormR m 2 K h + windingFormR m 1 K h) / 2 ∧
    windingFormD m 2 K h - windingFormC m K h =
      (windingFormD m 2 K h - 2 * windingFormR m 2 K h + windingFormR m 1 K h) / 2 := by
  unfold windingFormC
  constructor <;> ring

end IsingInAField
