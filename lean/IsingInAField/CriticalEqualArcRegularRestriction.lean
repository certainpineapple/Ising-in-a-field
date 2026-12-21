import IsingInAField.CriticalEqualArcPoleSplit
import IsingInAField.CriticalPrefixCrossRemainder
import IsingInAField.CriticalSingularSubmatrix

open Matrix Complex

namespace IsingInAField
namespace CornerActualScan

/-- The signed regular part of one actual even-to-odd arc block, after
removing the two first-order poles. -/
noncomputable def criticalEqualArcRegularBlock {m : ℕ} (n : ℕ) (a b : Fin m) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  let e := criticalEqualArcOffset a b
  let L := m*n+m*n
  let d : ℤ := (e : ℤ)*n+j.val-i.val
  let ε : ℝ := if a.val ≤ b.val then 1 else -1
  ε * ((1/(L : ℝ))*criticalCosecantRegularPart ((d : ℝ)/(L : ℝ)) -
    (criticalPhaseSampledRemainder L ((L : ℤ)-d)).re)

/-- Each regular arc block comes from the same physical antiperiodic
period as a prefix, with independent injective row and column selections. -/
theorem criticalEqualArcRegularBlock_restrict {m : ℕ} (n : ℕ) (a b : Fin m) :
    ∃ (p q : ℕ) (f : Fin n ↪ Fin p) (g : Fin n ↪ Fin q),
      p+q=m*n+m*n ∧
      criticalEqualArcRegularBlock n a b =
        (if a.val ≤ b.val then (1 : ℝ) else -1) •
        (criticalPrefixCosecantRemainder p q + criticalPrefixSampledMatrix p q).submatrix f g := by
  let e := criticalEqualArcOffset a b
  let p := e*n
  let q := (2*m-e)*n
  have he := criticalEqualArcOffset_bounds a b
  change 1 ≤ e ∧ e < 2*m at he
  have hp : n ≤ p := by simpa [p] using Nat.mul_le_mul_right n he.1
  have hq : n ≤ q := by
    simpa [q] using Nat.mul_le_mul_right n (show 1 ≤ 2*m-e by omega)
  let f := Fin.castLEEmb hp
  let g := Fin.castLEEmb hq
  have hL : p+q=m*n+m*n := by
    dsimp only [p,q]
    rw [← Nat.add_mul, show e+(2*m-e)=2*m by omega, Nat.mul_assoc, two_mul]
  refine ⟨p,q,f,g,hL,?_⟩
  ext i j
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hm : 0 < m := Nat.zero_lt_of_lt a.isLt
  have hpos : 0 < m*n+m*n := Nat.add_pos_left (Nat.mul_pos hm hn) _
  let L := m*n+m*n
  let d : ℤ := (e : ℤ)*n+j.val-i.val
  have hperiod : criticalPhaseSampledRemainder L ((L : ℤ)-d) =
      -criticalPhaseSampledRemainder L (-d) := by
    rw [show (L : ℤ)-d = -d+L by ring]
    exact criticalPhaseSampledRemainder_add_period hpos (-d)
  simp only [criticalEqualArcRegularBlock, criticalPrefixCosecantRemainder,
    criticalPrefixSampledMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    Matrix.add_apply, smul_eq_mul]
  change _ = _ * ((1/((p : ℝ)+(q : ℝ))) *
    criticalCosecantRegularPart (((p : ℝ)+j.val-i.val)/((p : ℝ)+(q : ℝ))) +
    (criticalPhaseSampledRemainder (p+q) (-criticalPrefixDirectedDistance (f i) (g j))).re)
  have hd : criticalPrefixDirectedDistance (f i) (g j) = d := by
    change ((p : ℕ) : ℤ)+j.val-i.val = d
    simp only [p,d,Nat.cast_mul]
  have hdR : (p : ℝ)+j.val-i.val = (d : ℝ) := by
    dsimp only [d,p]
    push_cast
    rfl
  have hLR : (p : ℝ)+(q : ℝ) = (L : ℝ) := by exact_mod_cast hL
  rw [hLR,hdR,hL,hd]
  change _ * ((1/(L : ℝ))*criticalCosecantRegularPart ((d : ℝ)/(L : ℝ)) -
      (criticalPhaseSampledRemainder L ((L : ℤ)-d)).re) = _
  rw [hperiod,Complex.neg_re,sub_neg_eq_add]

/-- The regular part is uniformly small in singular counts, with
arbitrarily small power, even before fixing the number of arcs. -/
theorem criticalEqualArcRegularBlock_power {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} (n : ℕ) (a b : Fin m) {t : ℝ},
      0 < t → t ≤ 1 →
      ((criticalSingularHigh (criticalEqualArcRegularBlock n a b) t).card : ℝ) ≤ C*t^(-η) := by
  have hC : CriticalSingularHasPowerBound η
      (fun v : ℕ × ℕ => criticalPrefixCosecantRemainder v.1 v.2) := by
    obtain ⟨C,hC,h⟩ := criticalPrefixCosecantRemainder_count
    apply CriticalSingularHasPowerBound.of_geometric_positive
      (q := 3/4) hη hC (by norm_num) (by norm_num) (D := 1) (P := 1)
    intro v d
    simpa using h v.1 v.2 d
  obtain ⟨C,hC,h⟩ := hC.add (criticalPrefixSampledMatrix_power_bound hη)
  refine ⟨C,hC,?_⟩
  intro m n a b t ht ht₁
  obtain ⟨p,q,f,g,_,hrest⟩ := criticalEqualArcRegularBlock_restrict n a b
  let B := criticalPrefixCosecantRemainder p q + criticalPrefixSampledMatrix p q
  have hsub := criticalSingularHigh_submatrix B f g ht.le
  have hsign : (criticalSingularHigh (criticalEqualArcRegularBlock n a b) t).card =
      (criticalSingularHigh (B.submatrix f g) t).card := by
    rw [hrest]
    split_ifs
    · rw [one_smul]
    · rw [criticalSingularHigh_smul _ (show (-1:ℝ) ≠ 0 by norm_num) ht.le]
      simp [B]
  rw [hsign]
  exact (show ((criticalSingularHigh (B.submatrix f g) t).card : ℝ) ≤
    (criticalSingularHigh B t).card by exact_mod_cast hsub).trans (h (p,q) t ht ht₁)

end CornerActualScan
end IsingInAField
