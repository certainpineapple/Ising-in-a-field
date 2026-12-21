import IsingInAField.CriticalFoldingCanonicalGauge
import IsingInAField.CriticalFoldingLocalBound
import IsingInAField.CriticalFoldingPadComposition
import IsingInAField.CriticalFoldingBoundaryRanks

open Matrix
open scoped Matrix.L2OpNorm ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- At each site, the original state supplies one tensor between the
positive supports of the adjacent cuts. Padding uses the same inclusion
at a bond from either neighboring site. This yields every bounded local
middle transfer without postulating a common gauge. -/
theorem criticalFolding_padded_adjacent_gauge {D m n : ℕ} [NeZero D]
    (φ : Bits ((m+1)+n)→ℂ)
    (hφ : ∑ a, Complex.normSq (φ a)=1)
    (hL : (criticalFoldingCutAt φ m (by omega)).rank ≤ D)
    (hR : (criticalFoldingCutAt φ (m+1) (by omega)).rank ≤ D) :
    let C := criticalFoldingCutData φ m (by omega)
    let C' := criticalFoldingCutData φ (m+1) (by omega)
    let e : Bits (n+1) ≃ Bits ((m+1+n)-m) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
    let e' : Bits n ≃ Bits ((m+1+n)-(m+1)) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
    let f := Fin.castLEEmb hL
    let f' := Fin.castLEEmb hR
    let U := criticalPadRect (Function.Embedding.refl (Bits m)) f C.left
    let U' := criticalPadRect (Function.Embedding.refl (Bits (m+1))) f' C'.left
    let V := criticalPadRect f (Function.Embedding.refl (Bits (n+1))) (C.right.submatrix id e)
    let V' := criticalPadRect f' (Function.Embedding.refl (Bits n)) (C'.right.submatrix id e')
    ∃ A : Bool → Matrix (Fin D) (Fin D) ℂ,
      (∀ a b j, (U*A b) a j = U' (Fin.snoc a b) j) ∧
      (∀ b i c, (A b*V') i c = V i (Fin.cons b c)) ∧
      ‖criticalFoldingB (Real.exp (-2*criticalSquareCoupling)) A‖ ≤
        criticalTrialFD D (Real.exp (-2*criticalSquareCoupling)) := by
  classical
  dsimp only
  let C := criticalFoldingCutData φ m (by omega)
  let C' := criticalFoldingCutData φ (m+1) (by omega)
  let e : Bits (n+1) ≃ Bits ((m+1+n)-m) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  let e' : Bits n ≃ Bits ((m+1+n)-(m+1)) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
  obtain ⟨A,h1,h2,h3,h4⟩ := criticalFolding_canonical_adjacent_gauge φ
  refine ⟨fun b => criticalPadRect (Fin.castLEEmb hL) (Fin.castLEEmb hR) (A b),?_,?_,?_⟩
  · intro a b j
    rw [criticalPadRect_mul]
    simp only [criticalPadRect_id_left, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun x => x * (criticalPadIsometry (Fin.castLEEmb hR))ᴴ k j) (h1 a b k)
  · intro b i c
    rw [criticalPadRect_mul]
    simp only [criticalPadRect_id_right, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun x => criticalPadIsometry (Fin.castLEEmb hL) i k * x) (h2 b k c)
  · let l := (criticalFoldingCutAt φ m (by omega)).rank
    let r := (criticalFoldingCutAt φ (m+1) (by omega)).rank
    haveI : NeZero l := ⟨(criticalFolding_rank_pos_at_cut φ hφ m (by omega)).ne'⟩
    haveI : NeZero r := ⟨(criticalFolding_rank_pos_at_cut φ hφ (m+1) (by omega)).ne'⟩
    rw [criticalFoldingB_padding, criticalPadRect_norm]
    exact criticalFolding_balanced_B_bound hL hR A C'.d C.d C'.pos h3 h4 _

end CornerActualScan
end IsingInAField
