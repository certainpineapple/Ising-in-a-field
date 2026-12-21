import IsingInAField.CriticalFermionicCutRank

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- If the signs are specified by the row and the column sector, each
column sector gives one diagonally rescaled rank-bounded piece. -/
theorem criticalRank_column_sector_multiplier {ι κ η : Type} [Fintype ι] [Fintype κ]
    [Fintype η] (A : Matrix ι κ ℂ) (c : κ → η) (z : ι → η → ℂ) :
    (Matrix.of (fun i j => z i (c j) * A i j)).rank ≤ Fintype.card η * A.rank := by
  classical
  let B (u : η) :=
    diagonal (fun i => z i u) * A * diagonal (fun j => if c j=u then (1 : ℂ) else 0)
  have hB (u : η) : (B u).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hs : Matrix.of (fun i j => z i (c j) * A i j) = ∑ u, B u := by
    ext i j
    rw [Matrix.sum_apply,Finset.sum_eq_single (c j)]
    · simp [B,Matrix.mul_diagonal,Matrix.diagonal_mul]
    · intro u _ hu
      simp [B,Matrix.mul_diagonal,hu.symm]
    · simp
  rw [hs]
  refine (criticalRank_sum_le Finset.univ B).trans ((Finset.sum_le_sum fun u _ => hB u).trans ?_)
  simp

/-- Row-sector counterpart of the previous bound. -/
theorem criticalRank_row_sector_multiplier {ι κ η : Type} [Fintype ι] [Fintype κ]
    [Fintype η] (A : Matrix ι κ ℂ) (r : ι → η) (z : κ → η → ℂ) :
    (Matrix.of (fun i j => z j (r i) * A i j)).rank ≤ Fintype.card η * A.rank := by
  have h := criticalRank_column_sector_multiplier A.transpose r z
  have he : Matrix.of (fun j i => z j (r i) * A.transpose j i) =
      (Matrix.of (fun i j => z j (r i) * A i j)).transpose := by
    ext i j
    rfl
  rwa [he,Matrix.rank_transpose,Matrix.rank_transpose] at h

end CornerActualScan
end IsingInAField
