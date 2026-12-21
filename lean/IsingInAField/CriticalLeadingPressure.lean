import IsingInAField.CriticalPeriodicPressure
import IsingInAField.CornerLargestEigenvalue

open Matrix Filter
open scoped Topology BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalPeriodicTransfer_posDef_coupling (L : ℕ) (K : ℝ) (hK : 0 < K) :
    (criticalPeriodicTransfer L (Real.exp (-2*K))).PosDef :=
  criticalPeriodicTransfer_posDef L _ (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))

/-- The largest eigenvalue of the actual zero-field periodic transfer. -/
noncomputable def criticalPeriodicTopEigenvalue (L : ℕ) (K : ℝ) (hK : 0 < K) : ℝ :=
  finiteRealMaximum (criticalPeriodicTransfer_posDef_coupling L K hK).isHermitian.eigenvalues

private theorem periodic_trace_pow_eq_eigenSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (m : ℕ) :
    trace (A^(m+1)) = ∑ b, hA.eigenvalues b ^ (m+1) := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have hU : U.transpose * U = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : A = U * diagonal d * U.transpose := by
    simpa only [U,d,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id,Function.id_comp] using hA.spectral_theorem
  have hp (n : ℕ) : A^(n+1) = U * diagonal (fun b => d b ^ (n+1)) * U.transpose := by
    induction n with
    | zero => simpa using hdiag
    | succ n ih =>
      rw [pow_succ,ih]
      conv_lhs => rw [hdiag]
      simp only [mul_assoc, ← mul_assoc U.transpose U, hU, one_mul]
      rw [← mul_assoc (diagonal _) (diagonal d) U.transpose, diagonal_mul_diagonal]
      rfl
  rw [hp, trace_mul_cycle,hU,one_mul,trace_diagonal]

theorem criticalPeriodicTopEigenvalue_pos (L : ℕ) (K : ℝ) (hK : 0 < K) :
    0 < criticalPeriodicTopEigenvalue L K hK := by
  let h := criticalPeriodicTransfer_posDef_coupling L K hK
  exact (h.eigenvalues_pos (fun _ => false)).trans_le
    (le_finiteRealMaximum h.isHermitian.eigenvalues (fun _ => false))

/-- The exact trace sandwich with the actual top eigenvalue. -/
theorem criticalPeriodicTrace_sandwich (L m : ℕ) (K : ℝ) (hK : 0 < K) :
    let top := criticalPeriodicTopEigenvalue L K hK
    let Z := trace ((criticalPeriodicTransfer L (Real.exp (-2*K)))^(m+1))
    top^(m+1) ≤ Z ∧ Z ≤ (2 : ℝ)^L * top^(m+1) := by
  classical
  dsimp only
  let h := criticalPeriodicTransfer_posDef_coupling L K hK
  let d := h.isHermitian.eigenvalues
  change (finiteRealMaximum d)^(m+1) ≤ _ ∧ _ ≤ (2 : ℝ)^L * (finiteRealMaximum d)^(m+1)
  rw [periodic_trace_pow_eq_eigenSum _ h.isHermitian]
  change (finiteRealMaximum d)^(m+1) ≤ ∑ i, d i ^ (m+1) ∧
    (∑ i, d i ^ (m+1)) ≤ (2 : ℝ)^L * (finiteRealMaximum d)^(m+1)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hmax : finiteRealMaximum d = d j := hj
  constructor
  · rw [hmax]
    exact Finset.single_le_sum (f := fun i => d i ^ (m+1))
      (fun i _ => pow_nonneg (h.eigenvalues_pos i).le _) (Finset.mem_univ j)
  · calc
      _ ≤ ∑ _i : Bits L, (finiteRealMaximum d)^(m+1) :=
        Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (h.eigenvalues_pos i).le (le_finiteRealMaximum d i) _
      _ = _ := by simp [Fintype.card_fun,nsmul_eq_mul]

theorem criticalPeriodicTracePressure_between (L : ℕ) (hL : 0 < L) (K : ℝ) (hK : 0 < K) :
    let g := Real.log (criticalPeriodicTopEigenvalue L K hK) / (L : ℝ)
    g ≤ criticalPeriodicTracePressure L K ∧
      criticalPeriodicTracePressure L K ≤ g + Real.log 2 / (L : ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  let L := m+1
  let top := criticalPeriodicTopEigenvalue L K hK
  let Z := trace ((criticalPeriodicTransfer L (Real.exp (-2*K)))^L)
  have htop : 0 < top := criticalPeriodicTopEigenvalue_pos L K hK
  have hvol : 0 < (L : ℝ) := by exact_mod_cast hL
  have h := criticalPeriodicTrace_sandwich L m K hK
  change top^L ≤ Z ∧ Z ≤ (2 : ℝ)^L * top^L at h
  have hz : 0 < Z := (pow_pos htop L).trans_le h.1
  have hlo := Real.log_le_log (pow_pos htop L) h.1
  have hhi := Real.log_le_log hz h.2
  rw [Real.log_pow] at hlo
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hhi
  change Real.log top / (L : ℝ) ≤ Real.log Z / (L : ℝ)^2 ∧
    Real.log Z / (L : ℝ)^2 ≤ Real.log top / (L : ℝ) + Real.log 2 / (L : ℝ)
  constructor
  · calc
      _ = ((L : ℝ) * Real.log top) / (L : ℝ)^2 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right hlo (sq_nonneg _)
  · calc
      _ ≤ ((L : ℝ) * Real.log 2 + (L : ℝ) * Real.log top) / (L : ℝ)^2 :=
        div_le_div_of_nonneg_right hhi (sq_nonneg _)
      _ = _ := by field_simp; ring

/-- The extensive top-eigenvalue term is the physical zero-field reduced
pressure. This identifies g before any finite-size correction is used. -/
theorem exists_criticalPeriodicTopEigenvalue_pressure_limit (K : ℝ) (hK : 0 < K) :
    ∃ p : ℝ, Tendsto (fun L : ℕ => windingTorusPressure L L 0 K 0) atTop (𝓝 p) ∧
      Tendsto (fun L : ℕ => Real.log (criticalPeriodicTopEigenvalue L K hK) / (L : ℝ))
        atTop (𝓝 (p - 2*K)) := by
  obtain ⟨p,hp,htrace⟩ := exists_criticalPeriodicTracePressure_limit K hK.le
  have herr := tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
  have hlo := htrace.sub herr
  simp only [sub_zero] at hlo
  refine ⟨p,hp,tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo htrace ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    exact sub_le_iff_le_add.mpr (criticalPeriodicTracePressure_between L hL K hK).2
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    exact (criticalPeriodicTracePressure_between L hL K hK).1

end CornerActualScan
end IsingInAField
