import IsingInAField.CriticalInterfaceOuterRectangles
import IsingInAField.CriticalSingularSubmatrix
import IsingInAField.CriticalSingularUniformOperations

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- A first-order pole with a nonconstant separation of at least one
arc length between the two endpoints. Distances start at zero. -/
noncomputable def criticalEqualArcShiftedPole (s n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1/(Real.pi*((s : ℝ)+i.val+j.val+1))

/-- The shifted block consists of the last n rows and first n columns
of a length-(s+n) interface. The row offset s lies beyond the retained
corner exactly as needed to restrict the existing outer-row estimate. -/
theorem criticalEqualArcShiftedPole_restrict {s n : ℕ} (hs : n ≤ s) :
    ∃ (f : Fin n ↪ Fin ((s+n)-(s+n)/2)) (g : Fin n ↪ Fin (s+n)),
      criticalEqualArcShiftedPole s n =
        (criticalInterfaceOuterRows (s+n) (s+n)).submatrix f g := by
  let M := s+n
  have hhalf : M/2 ≤ s := by dsimp [M]; omega
  let f : Fin n ↪ Fin (M-M/2) :=
    { toFun := fun i => ⟨s+i.val-M/2, by have := i.isLt; dsimp [M] at *; omega⟩
      inj' := by
        intro i j h
        apply Fin.ext
        have hv := congrArg Fin.val h
        change s+i.val-M/2 = s+j.val-M/2 at hv
        omega }
  let g := Fin.castLEEmb (show n ≤ M by dsimp [M]; omega)
  refine ⟨f,g,?_⟩
  ext i j
  change 1/(Real.pi*((s : ℝ)+i.val+j.val+1)) =
    1/(Real.pi*((M/2 : ℕ)+((s+i.val-M/2 : ℕ) : ℝ)+1+j.val))
  have hi : M/2 ≤ s+i.val := by omega
  push_cast [Nat.cast_sub hi]
  ring

/-- Uniform geometric approximation bound for the shifted pole,
independent of both the arc length n and the added shift s≥n. -/
theorem criticalEqualArcShiftedPole_geometric {s n : ℕ}
    (hn : 0 < n) (hs : n ≤ s) (k : ℕ) :
    (criticalSingularHigh (criticalEqualArcShiftedPole s n)
      (2/Real.pi*(1/3 : ℝ)^k)).card ≤ k := by
  obtain ⟨f,g,h⟩ := criticalEqualArcShiftedPole_restrict hs
  rw [h]
  exact (criticalSingularHigh_submatrix _ f g (by positivity)).trans
    (criticalInterfaceOuterRows_count (show 2 ≤ s+n by omega) (s+n) k)

/-- Arbitrarily small polynomial count exponent for every nonadjacent
shifted Hilbert pole. -/
theorem criticalEqualArcShiftedPole_power {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s n : ℕ}, 0 < n → n ≤ s → ∀ {t : ℝ},
      0 < t → t ≤ 1 →
      ((criticalSingularHigh (criticalEqualArcShiftedPole s n) t).card : ℝ) ≤ C*t^(-η) := by
  let V := {p : ℕ × ℕ // 0 < p.2 ∧ p.2 ≤ p.1}
  have h : CriticalSingularHasPowerBound η
      (fun v : V => criticalEqualArcShiftedPole v.val.1 v.val.2) := by
    apply CriticalSingularHasPowerBound.of_geometric_positive
      (C := 2/Real.pi) (q := 1/3) hη (by positivity) (by norm_num) (by norm_num)
      (D := 1) (P := 1)
    intro v k
    simpa using (criticalEqualArcShiftedPole_geometric v.property.1 v.property.2 k).trans
      (Nat.le_succ k)
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro s n hn hs t ht ht₁
  exact h ⟨(s,n),hn,hs⟩ t ht ht₁

end CornerActualScan
end IsingInAField
