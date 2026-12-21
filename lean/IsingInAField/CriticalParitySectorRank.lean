import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Data.Complex.Basic

open Matrix

namespace IsingInAField
namespace CornerActualScan

theorem criticalRank_sum_le {i j k : Type} [Fintype i] [Fintype j]
    (s : Finset k) (A : k → Matrix i j ℂ) :
    (∑ x ∈ s, A x).rank ≤ ∑ x ∈ s, (A x).rank := by
  classical
  have hadd (X Y : Matrix i j ℂ) : (X+Y).rank ≤ X.rank+Y.rank := by
    have h := LinearMap.rank_add_le X.mulVecLin Y.mulVecLin
    unfold Matrix.rank
    have hXY : (X+Y).mulVecLin = X.mulVecLin + Y.mulVecLin := by
      ext v b
      simp [Matrix.mulVecLin_apply,Matrix.add_mulVec]
    rw [hXY]
    rw [LinearMap.rank,LinearMap.rank,LinearMap.rank,← Module.finrank_eq_rank,
      ← Module.finrank_eq_rank,← Module.finrank_eq_rank,← Nat.cast_add] at h
    exact_mod_cast h
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hadd _ _).trans (Nat.add_le_add_left ih _)

/-- Multiplying coefficients by a scalar determined by row and column
sectors increases rank by at most the number of sector pairs. -/
theorem criticalRank_sector_multiplier {i j u v : Type} [Fintype i] [Fintype j]
    [Fintype u] [Fintype v] (A : Matrix i j ℂ)
    (r : i → u) (c : j → v) (z : u → v → ℂ) :
    (Matrix.of (fun a b => z (r a) (c b) * A a b)).rank ≤
      (Fintype.card u * Fintype.card v) * A.rank := by
  classical
  let B (p : u × v) :=
    diagonal (fun a => if r a=p.1 then z p.1 p.2 else 0) * A *
      diagonal (fun b => if c b=p.2 then (1 : ℂ) else 0)
  have hB (p : u × v) : (B p).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hsum : Matrix.of (fun a b => z (r a) (c b) * A a b) = ∑ p, B p := by
    ext a b
    rw [Matrix.sum_apply,Finset.sum_eq_single (r a,c b)]
    · simp [B,Matrix.mul_diagonal,Matrix.diagonal_mul]
    · intro p _ hp
      by_cases hr : r a=p.1
      · have hc : c b≠p.2 := fun he => hp (Prod.ext hr.symm he.symm)
        simp [B,Matrix.mul_diagonal,hc]
      · simp [B,Matrix.mul_diagonal,Matrix.diagonal_mul,hr]
    · simp
  rw [hsum]
  refine (criticalRank_sum_le Finset.univ B).trans ((Finset.sum_le_sum fun p _ => hB p).trans ?_)
  simp

end CornerActualScan
end IsingInAField
