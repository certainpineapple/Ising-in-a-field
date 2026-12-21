import IsingInAField.WindingIntegerRows
import IsingInAField.WindingPeriodicNormalization

namespace IsingInAField

/-- The reduced periodic row matrix at q = 1/2 and X = 31/32. -/
noncomputable def windingReducedMatrix (w : ℕ) : Matrix (Fin (2^w)) (Fin (2^w)) ℝ :=
  Matrix.of fun x y => (1/2)^windingRowDist w x y *
    (1/2)^windingRowDist w y (windingRowRotate w y) * (31/32)^windingRowWeight w y

private theorem windingRowWeight_le (w y : ℕ) : windingRowWeight w y ≤ w := by
  unfold windingRowWeight
  simpa using (List.countP_le_length (p := y.testBit) (l := List.range w))

theorem windingReducedMatrix_scaled (w : ℕ) :
    (128 : ℝ)^w • windingReducedMatrix w =
      (Nat.castRingHom ℝ).mapMatrix (windingObstructionMatrix w) := by
  ext x y
  have hv := windingRowWeight_le w ((x : ℕ) ^^^ (y : ℕ))
  have hh := windingRowWeight_le w ((y : ℕ) ^^^ windingRowRotate w y)
  have hm := windingRowWeight_le w y
  have hc : windingRowDist w x y + windingRowDist w y (windingRowRotate w y) +
      5*windingRowWeight w y ≤ 7*w := by
    unfold windingRowDist
    omega
  simpa [windingReducedMatrix, windingObstructionMatrix, RingHom.mapMatrix,
    windingObstructionRow, mul_assoc] using
    winding_scaledWeight w (windingRowDist w x y) (windingRowDist w y (windingRowRotate w y))
      (windingRowWeight w y) hc

/-- Periodic pressure for the rows at the specified obstruction parameters. -/
noncomputable def windingObstructionPeriodicPressure (w l : ℕ) (reference : ℝ) : ℝ :=
  windingPeriodicPressure (windingReducedMatrix w) w l reference

theorem windingObstructionPeriodicPressure_eq_trace (w l : ℕ) (reference : ℝ) :
    windingObstructionPeriodicPressure w l reference =
      windingTracePressure w l (Matrix.trace ((windingObstructionMatrix w)^l)) reference := by
  apply windingPeriodicPressure_eq_tracePressure
  rw [windingReducedMatrix_scaled, ← map_pow]
  exact (AddMonoidHom.map_trace (Nat.castRingHom ℝ).toAddMonoidHom _).symm

theorem windingObstructionPeriodicPressure_eight (w : ℕ) (reference : ℝ) :
    windingObstructionPeriodicPressure w 8 reference =
      windingTracePressure w 8 (windingObstructionTraces w).1 reference := by
  rw [windingObstructionTraces_eq_trace, windingObstructionPeriodicPressure_eq_trace]

theorem windingObstructionPeriodicPressure_sixteen (w : ℕ) (reference : ℝ) :
    windingObstructionPeriodicPressure w 16 reference =
      windingTracePressure w 16 (windingObstructionTraces w).2 reference := by
  rw [windingObstructionTraces_eq_trace, windingObstructionPeriodicPressure_eq_trace]

end IsingInAField
