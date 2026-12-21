import IsingInAField.CriticalFoldingCutFamily

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- Canonically chosen actual neighboring prefix cut data admit one
local rectangular tensor meeting both balanced Gram identities.
Both suffix casts preserve the original site order. -/
theorem criticalFolding_canonical_adjacent_gauge {m n : ℕ}
    (φ : Bits ((m+1)+n)→ℂ) :
    let h₀ : m≤m+1+n := by omega
    let h₁ : m+1≤m+1+n := by omega
    let C := criticalFoldingCutData φ m h₀
    let C' := criticalFoldingCutData φ (m+1) h₁
    let e : Bits (n+1) ≃ Bits ((m+1+n)-m) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
    let e' : Bits n ≃ Bits ((m+1+n)-(m+1)) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
    ∃ A : Bool → Matrix (Fin (criticalFoldingCutAt φ m h₀).rank)
        (Fin (criticalFoldingCutAt φ (m+1) h₁).rank) ℂ,
      (∀ a b j, (C.left*A b) a j = C'.left (Fin.snoc a b) j) ∧
      (∀ b i c, (A b*C'.right.submatrix id e') i c = C.right i (e (Fin.cons b c))) ∧
      criticalFoldingKraus A (diagonal fun j => (C'.d j : ℂ)) = diagonal (fun i => (C.d i : ℂ)) ∧
      criticalFoldingKraus (fun a => (A a)ᴴ) (diagonal fun i => (C.d i : ℂ)) =
        diagonal fun j => (C'.d j : ℂ) := by
  classical
  dsimp only
  let L := m+1+n
  let h₀ : m≤L := by dsimp [L]; omega
  let h₁ : m+1≤L := by dsimp [L]; omega
  let C := criticalFoldingCutData φ m h₀
  let C' := criticalFoldingCutData φ (m+1) h₁
  let e : Bits (n+1) ≃ Bits (L-m) :=
    Equiv.arrowCongr (finCongr (by dsimp [L]; omega)) (Equiv.refl Bool)
  let e' : Bits n ≃ Bits (L-(m+1)) :=
    Equiv.arrowCongr (finCongr (by dsimp [L]; omega)) (Equiv.refl Bool)
  let V := C.right.submatrix id e
  let V' := C'.right.submatrix id e'
  have he (b : Bits (n+1)) : e b = b ∘ Fin.cast (by dsimp [L]; omega) := rfl
  have he' (b : Bits n) : e' b = b ∘ Fin.cast (by dsimp [L]; omega) := rfl
  have hPrev : criticalFoldingPrevCut φ=C.left*V := by
    change _ = C.left.submatrix id id * C.right.submatrix id e
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,← C.factor]
    ext a b
    change φ (Fin.append a b ∘ Fin.cast (Nat.succ_add_eq_add_succ m n)) =
      φ (Fin.append a (e b) ∘ Fin.cast (Nat.add_sub_of_le h₀).symm)
    rw [he,Fin.append_cast_right]
    congr 1
  have hNext : criticalCutCoefficients (m+1) n φ=C'.left*V' := by
    change _ = C'.left.submatrix id id * C'.right.submatrix id e'
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,← C'.factor]
    ext a b
    change φ (Fin.append a b) =
      φ (Fin.append a (e' b) ∘ Fin.cast (Nat.add_sub_of_le h₁).symm)
    rw [he',Fin.append_cast_right]
    congr 1
  have hV : V*Vᴴ=diagonal (fun i => (C.d i : ℂ)) := by
    dsimp [V]
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,C.rightGram]
  have hV' : V'*V'ᴴ=diagonal (fun i => (C'.d i : ℂ)) := by
    dsimp [V']
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,C'.rightGram]
  exact criticalFolding_physical_adjacent_gauge φ C.left V C'.left V' C.d C'.d
    C.pos C'.pos hPrev hNext C.leftGram hV C'.leftGram hV'

end CornerActualScan
end IsingInAField
