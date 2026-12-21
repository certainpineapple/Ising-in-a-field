import IsingInAField.CriticalPeriodicTransfer
import IsingInAField.WindingSquarePressure
import IsingInAField.SquareFreePressureLimit

open Matrix Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- The log physical transfer trace divided by the square torus area. -/
noncomputable def criticalPeriodicTracePressure (L : ℕ) (K : ℝ) : ℝ :=
  Real.log (trace ((criticalPeriodicTransfer L (Real.exp (-2*K)))^L)) / (L : ℝ)^2

theorem criticalPeriodicTracePressure_eq_torus_sub (L : ℕ) (hL : 0 < L)
    (K : ℝ) (hK : 0 ≤ K) :
    criticalPeriodicTracePressure L K = windingTorusPressure L L 0 K 0 - 2*K := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have hN : ((n+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hz : 0 < windingTorusPartition (n+1) (n+1) 0 K 0 := by
    unfold windingTorusPartition
    apply windingBasePartition_pos
  rw [criticalPeriodicTracePressure,criticalPeriodicTransfer_trace_eq_torus (n+1) n K hK,
    Real.log_mul (Real.exp_pos _).ne' hz.ne',Real.log_exp,windingTorusPressure,Nat.cast_mul]
  field_simp
  ring

/-- The physical zero-field torus and the critical transfer have pressure
limits related by the normalization appearing in E23. -/
theorem exists_criticalPeriodicTracePressure_limit (K : ℝ) (hK : 0 ≤ K) :
    ∃ p : ℝ, Tendsto (fun L : ℕ => windingTorusPressure L L 0 K 0) atTop (𝓝 p) ∧
      Tendsto (fun L : ℕ => criticalPeriodicTracePressure L K) atTop (𝓝 (p - 2*K)) := by
  obtain ⟨p,hp⟩ := exists_tendsto_squareFreeRealPressure_zero K hK
  have hlim := (tendsto_squarePeriodicRealPressure_sub_free K 0 hK).add hp
  simp only [sub_add_cancel,zero_add] at hlim
  have ht : Tendsto (fun L : ℕ => windingTorusPressure L L 0 K 0) atTop (𝓝 p) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with L hL
    simp [windingTorusPressure,squarePeriodicRealPressure,windingTorusPartition_square_eq_periodic L hL,
      Nat.cast_mul,pow_two]
  refine ⟨p,ht,(ht.sub_const (2*K)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  exact (criticalPeriodicTracePressure_eq_torus_sub L (Nat.zero_lt_of_lt hL) K hK).symm

end CornerActualScan
end IsingInAField
