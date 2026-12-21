import IsingInAField.CriticalEqualArcDirectedKernel
import IsingInAField.CriticalPhasePolynomialRemainder

open Matrix Complex

namespace IsingInAField
namespace CornerActualScan

/-- Endpoint coordinates of the two cosecant poles in the exact directed
equal-arc kernel. The extra separation is an integer multiple of the common
arc length and is nonnegative for either pole. -/
theorem criticalEqualArcPole_distances {m n : ℕ} (a b : Fin m) (i j : Fin n) :
    let e := criticalEqualArcOffset a b
    let L := m*n+m*n
    let d : ℤ := (e : ℤ)*n+j.val-i.val
    d = ((e : ℤ)-1)*n+i.rev.val+j.val+1 ∧
    (L : ℤ)-d = (2*(m : ℤ)-(e : ℤ)-1)*n+i.val+j.rev.val+1 := by
  have hi : ((i.rev.val : ℤ)+i.val+1) = n := by
    exact_mod_cast (show i.rev.val+i.val+1=n by rw [Fin.val_rev]; have := i.isLt; omega)
  have hj : ((j.rev.val : ℤ)+j.val+1) = n := by
    exact_mod_cast (show j.rev.val+j.val+1=n by rw [Fin.val_rev]; have := j.isLt; omega)
  dsimp only
  push_cast
  constructor <;> linarith

/-- The unshifted forward pole occurs exactly for the following arc;
the unshifted backward pole occurs at the preceding arc, including the seam.
The descriptions may both apply when there is only one pair of arcs. -/
theorem criticalEqualArcPole_zero_shifts {m : ℕ} (a b : Fin m) :
    (criticalEqualArcOffset a b = 1 ↔ a = b) ∧
    (criticalEqualArcOffset a b + 1 = 2*m ↔
      a.val = b.val+1 ∨ (a.val=0 ∧ b.val+1=m)) := by
  have ha := a.isLt
  have hb := b.isLt
  have hEq : a = b ↔ a.val = b.val :=
    ⟨fun h => congrArg Fin.val h, Fin.ext⟩
  rw [hEq]
  unfold criticalEqualArcOffset
  split <;> omega

/-- Exact signed two-pole expansion, with the actual Fourier remainder of
the antiperiodic phase matrix. The row and column reversals in the pole
denominators are respectively at the forward and backward interfaces. -/
theorem criticalEqualArcCross_pole_split {m n : ℕ} (a b : Fin m) (i j : Fin n) :
    let e := criticalEqualArcOffset a b
    let L := m*n+m*n
    let d : ℤ := (e : ℤ)*n+j.val-i.val
    let ε : ℝ := if a.val ≤ b.val then 1 else -1
    let δ₀ : ℝ := ((e : ℝ)-1)*n+i.rev.val+j.val+1
    let δ₁ : ℝ := (2*(m : ℝ)-(e : ℝ)-1)*n+i.val+j.rev.val+1
    (criticalEqualArcCross m n (a,i) (b,j) : ℂ) =
      (ε : ℂ) * (((1/(Real.pi*δ₀)+1/(Real.pi*δ₁)+
        (1/(L : ℝ))*criticalCosecantRegularPart ((d : ℝ)/(L : ℝ)) : ℝ) : ℂ) -
        criticalPhaseSampledRemainder L ((L : ℤ)-d)) := by
  let e := criticalEqualArcOffset a b
  let L := m*n+m*n
  let d : ℤ := (e : ℤ)*n+j.val-i.val
  let δ₀ : ℝ := ((e : ℝ)-1)*n+i.rev.val+j.val+1
  let δ₁ : ℝ := (2*(m : ℝ)-(e : ℝ)-1)*n+i.val+j.rev.val+1
  have he := criticalEqualArcPole_distances a b i j
  dsimp only at he
  have hd₀ : (d : ℝ) = δ₀ := by
    dsimp only [d, δ₀, e]
    exact_mod_cast he.1
  have hd₁ : (L : ℝ)-(d : ℝ) = δ₁ := by
    dsimp only [L, d, δ₁, e]
    exact_mod_cast he.2
  have hL : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (show 0 < L from
      Nat.add_pos_left (Nat.mul_pos (Nat.zero_lt_of_lt a.isLt) (Nat.zero_lt_of_lt i.isLt)) _)
  change (criticalEqualArcCross m n (a,i) (b,j) : ℂ) =
      ((if a.val ≤ b.val then 1 else -1 : ℝ) : ℂ) *
      (((1/(Real.pi*δ₀)+1/(Real.pi*δ₁)+
        (1/(L : ℝ))*criticalCosecantRegularPart ((d : ℝ)/(L : ℝ)) : ℝ) : ℂ) -
        criticalPhaseSampledRemainder L ((L : ℤ)-d))
  have h := criticalEqualArcCross_entry a b i j
  change (criticalEqualArcCross m n (a,i) (b,j) : ℂ) =
      ((if a.val ≤ b.val then 1 else -1 : ℝ) : ℂ) *
      (((1/((L : ℝ)*Real.sin (Real.pi*(d : ℝ)/(L : ℝ))) : ℝ) : ℂ) -
        criticalPhaseSampledRemainder L ((L : ℤ)-d)) at h
  rw [h]
  have hPole := criticalCosecant_distance_split (d := (d : ℝ)) hL
  rw [show 1/((L : ℝ)*Real.sin (Real.pi*(d : ℝ)/(L : ℝ))) =
    1/(Real.pi*δ₀)+1/(Real.pi*δ₁)+
      (1/(L : ℝ))*criticalCosecantRegularPart ((d : ℝ)/(L : ℝ)) by
    calc
      _ = 1/(Real.pi*(d : ℝ))+1/(Real.pi*((L : ℝ)-(d : ℝ)))+
          (1/(L : ℝ))*criticalCosecantRegularPart ((d : ℝ)/(L : ℝ)) := hPole
      _ = _ := by congr 1; rw [hd₁,hd₀]]

end CornerActualScan
end IsingInAField
