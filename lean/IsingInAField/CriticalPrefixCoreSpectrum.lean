import IsingInAField.CriticalHilbertSingularCount
import IsingInAField.CriticalSingularRankApproximation

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- The endpoint coordinates precede the unchanged central interval. -/
def criticalEndpointOrder {n k : ℕ} (h : 2*k ≤ n) :
    ((Fin k ⊕ Fin k) ⊕ Fin (n-2*k)) ≃ Fin n where
  toFun
    | .inl (.inl i) => ⟨i.val,by have := i.isLt; omega⟩
    | .inl (.inr i) => ⟨n-(i.val+1),by have := i.isLt; omega⟩
    | .inr i => ⟨k+i.val,by have := i.isLt; omega⟩
  invFun i := if hi : i.val < k then .inl (.inl ⟨i.val,hi⟩)
    else if hj : n-(i.val+1) < k then .inl (.inr ⟨n-(i.val+1),hj⟩)
    else .inr ⟨i.val-k,by have := i.isLt; omega⟩
  left_inv i := by
    rcases i with (i|i)|i
    · simp only [dif_pos i.isLt]
    · have hi := i.isLt
      dsimp only
      rw [dif_neg (by omega),dif_pos (by omega)]
      congr 2
      apply Fin.ext
      show n-(n-(i.val+1)+1)=i.val
      omega
    · have hi := i.isLt
      dsimp only
      rw [dif_neg (by omega),dif_neg (by omega)]
      congr 1
      apply Fin.ext
      show k+i.val-k=i.val
      omega
  right_inv i := by
    have hi := i.isLt
    dsimp only
    by_cases hk : i.val < k
    · simp only [dif_pos hk]
    · by_cases hj : n-(i.val+1) < k
      · simp only [dif_neg hk,dif_pos hj]
        apply Fin.ext
        show n-(n-(i.val+1)+1)=i.val
        omega
      · simp only [dif_neg hk,dif_neg hj]
        apply Fin.ext
        show k+(i.val-k)=i.val
        omega

/-- The two disjoint Hilbert cores embedded in the actual prefix row
and column order. Each core reads coordinates inward from its own seam. -/
noncomputable def criticalPrefixHilbertCore {m n k : ℕ} (hm : 2*k ≤ m) (hn : 2*k ≤ n) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.reindex ((criticalEndpointOrder hm).trans Fin.revPerm) (criticalEndpointOrder hn)
    (Matrix.fromBlocks (Matrix.fromBlocks (criticalHilbertCorner k) 0 0 (criticalHilbertCorner k))
      0 0 (0 : Matrix (Fin (m-2*k)) (Fin (n-2*k)) ℝ))

theorem criticalPrefixHilbertCore_count {m n k : ℕ} (hm : 2*k ≤ m) (hn : 2*k ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (criticalPrefixHilbertCore hm hn) t).card =
      2*(Finset.univ.filter (fun i => t < criticalHilbertEigenvalue k i)).card := by
  have hz : (criticalSingularHigh (0 : Matrix (Fin (m-2*k)) (Fin (n-2*k)) ℝ) t).card = 0 := by
    have h := criticalSingularHigh_card_le_rank_of_frobenius
      (0 : Matrix (Fin (m-2*k)) (Fin (n-2*k)) ℝ) 0 ht (by simp; positivity)
    simpa using h
  rw [criticalPrefixHilbertCore,criticalSingularHigh_reindex _ _ _ ht,
    criticalSingularHigh_fromBlocks _ _ ht,criticalSingularHigh_fromBlocks _ _ ht,
    hz,criticalHilbertCorner_singular_count _ ht]
  omega

end CornerActualScan
end IsingInAField
