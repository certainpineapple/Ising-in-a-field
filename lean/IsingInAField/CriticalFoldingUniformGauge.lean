import IsingInAField.CriticalFoldingAllLocalGauge
import IsingInAField.CriticalFoldingPaddedFamily

open Matrix
open scoped BigOperators Matrix.L2OpNorm
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_paddedRight_at {L D : ℕ} (φ : Bits L→ℂ)
    (hr : ∀ i (hi : i≤L), (criticalFoldingCutAt φ i hi).rank≤D)
    (i n : ℕ) (hi : i≤L) (hn : n≤L) (h : L-n=i) (he : n=L-i) :
    criticalFoldingPaddedRight φ hr n hn =
    criticalPadRect (Fin.castLEEmb (hr i hi)) (Function.Embedding.refl (Bits n))
      ((criticalFoldingCutData φ i hi).right.submatrix id
        (Equiv.arrowCongr (finCongr he) (Equiv.refl Bool) : Bits n ≃ Bits (L-i))) := by
  subst i
  rfl

set_option maxHeartbeats 800000 in
/-- Assemble one tensor at every actual physical site from the same
padded Schmidt frames on both sides of each bond. -/
theorem criticalFolding_uniform_gauge {L D : ℕ} [NeZero D]
    (φ : Bits L→ℂ) (hφ : ∑ a, Complex.normSq (φ a)=1)
    (hr : ∀ i (hi : i≤L), (criticalFoldingCutAt φ i hi).rank≤D) :
    let U := criticalFoldingPaddedLeft φ hr
    let V := criticalFoldingPaddedRight φ hr
    ∃ A : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ,
      (∀ i (hi : i+1≤L) a b z, (U i (by omega)*A ⟨i,by omega⟩ b) a z =
        U (i+1) hi (Fin.snoc a b) z) ∧
      (∀ n (hn : n+1≤L) b z a, (A ⟨L-(n+1),by omega⟩ b*V n (by omega)) z a =
        V (n+1) hn z (Fin.cons b a)) ∧
      ∀ i, ‖criticalFoldingB (Real.exp (-2*criticalSquareCoupling)) (A i)‖ ≤
        criticalTrialFD D (Real.exp (-2*criticalSquareCoupling)) := by
  classical
  dsimp only
  let U := criticalFoldingPaddedLeft φ hr
  let V := criticalFoldingPaddedRight φ hr
  have hl (i : ℕ) (hi : i+1≤L) :
      ∃ A : Bool → Matrix (Fin D) (Fin D) ℂ,
        (∀ a b z, (U i (by omega)*A b) a z = U (i+1) hi (Fin.snoc a b) z) ∧
        (∀ (n : ℕ) (hn : n+1≤L), L-(n+1)=i → ∀ b z a,
          (A b*V n (by omega)) z a = V (n+1) hn z (Fin.cons b a)) ∧
        ‖criticalFoldingB (Real.exp (-2*criticalSquareCoupling)) A‖ ≤
          criticalTrialFD D (Real.exp (-2*criticalSquareCoupling)) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨A,hL,hR,hB⟩ := criticalFolding_padded_adjacent_gauge φ hφ
      (hr i (by omega)) (hr (i+1) hi)
    refine ⟨A,hL,?_,hB⟩
    intro n' hn' hidx
    have he : n'=n := by omega
    subst n'
    intro b z a
    have h1 : i+1+n-n = i+1 := by omega
    have h2 : i+1+n-(n+1) = i := by omega
    -- Avoid dependent rewriting of the ambient physical length.
    change (A b*criticalFoldingPaddedRight φ hr n (by omega)) z a =
      criticalFoldingPaddedRight φ hr (n+1) hn' z (Fin.cons b a)
    rw [criticalFolding_paddedRight_at φ hr (i+1) n (by omega) (by omega) h1 (by omega),
      criticalFolding_paddedRight_at φ hr i (n+1) (by omega) hn' h2 (by omega)]
    exact hR b z a
  let A : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ :=
    fun i => Classical.choose (hl i.val i.isLt)
  refine ⟨A,?_,?_,?_⟩
  · intro i hi a b z
    exact (Classical.choose_spec (hl i hi)).1 a b z
  · intro n hn b z a
    exact (Classical.choose_spec (hl (L-(n+1)) (by omega))).2.1 n hn rfl b z a
  · intro i
    exact (Classical.choose_spec (hl i.val i.isLt)).2.2

end CornerActualScan
end IsingInAField
