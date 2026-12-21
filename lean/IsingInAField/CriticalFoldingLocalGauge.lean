import IsingInAField.CriticalFoldingEndBalance

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- Two neighboring Schmidt factorizations of a site slice are compatible.
The local tensor is reconstructed by the inverse on the left frame. The
right inverse makes the reconstructed tensor reproduce the next prefix frame
as well as the previous suffix frame. No choice of degenerate Schmidt basis
is required to agree between cuts. -/
theorem criticalFolding_neighboring_frames {P I J Q : Type*}
    [Fintype P] [Fintype I] [Fintype J] [Fintype Q] [DecidableEq I] [DecidableEq J]
    (U : Matrix P I ℂ) (V : Matrix J Q ℂ) (L : Matrix I P ℂ) (R : Matrix Q J ℂ)
    (X : Bool → Matrix P J ℂ) (Y : Bool → Matrix I Q ℂ)
    (hL : L*U=1) (hR : V*R=1) (hUV : ∀ a, U*Y a=X a*V) :
    ∃ A : Bool → Matrix I J ℂ, (∀ a, U*A a=X a) ∧ (∀ a, A a*V=Y a) := by
  let A (a : Bool) := L*X a
  have hR' (a) : A a*V=Y a := by
    dsimp only [A]
    rw [Matrix.mul_assoc,← hUV,← Matrix.mul_assoc,hL,Matrix.one_mul]
  refine ⟨A,?_,hR'⟩
  intro a
  calc
    U*A a = (U*A a)*(V*R) := by rw [hR,Matrix.mul_one]
    _ = (U*(A a*V))*R := by simp only [Matrix.mul_assoc]
    _ = (X a*V)*R := by rw [hR',hUV]
    _ = X a := by rw [Matrix.mul_assoc,hR,Matrix.mul_one]

/-- The local balanced identities follow from the four half-chain Gram
normalizations, provided the neighboring frame factorizations describe
the same original wavefunction on each physical-bit slice. -/
theorem criticalFolding_neighboring_frames_balanced {P I J Q : Type*}
    [Fintype P] [Fintype I] [Fintype J] [Fintype Q] [DecidableEq I] [DecidableEq J]
    (U : Matrix P I ℂ) (V : Matrix J Q ℂ) (L : Matrix I P ℂ) (R : Matrix Q J ℂ)
    (X : Bool → Matrix P J ℂ) (Y : Bool → Matrix I Q ℂ)
    (hL : L*U=1) (hR : V*R=1) (hUV : ∀ a, U*Y a=X a*V)
    (s : I→ℝ) (t : J→ℝ)
    (hU : Uᴴ*U=diagonal fun i => (s i : ℂ))
    (hV : V*Vᴴ=diagonal fun j => (t j : ℂ))
    (hX : let W : Matrix (P×Bool) J ℂ := Matrix.of fun p j => X p.2 p.1 j
      Wᴴ*W=diagonal fun j => (t j : ℂ))
    (hY : let W : Matrix I (Bool×Q) ℂ := Matrix.of fun i q => Y q.1 i q.2
      W*Wᴴ=diagonal fun i => (s i : ℂ)) :
    ∃ A : Bool → Matrix I J ℂ, (∀ a, U*A a=X a) ∧ (∀ a, A a*V=Y a) ∧
      criticalFoldingKraus A (diagonal fun j => (t j : ℂ)) = diagonal (fun i => (s i : ℂ)) ∧
      criticalFoldingKraus (fun a => (A a)ᴴ) (diagonal fun i => (s i : ℂ)) =
        diagonal fun j => (t j : ℂ) := by
  obtain ⟨A,hA,hB⟩ := criticalFolding_neighboring_frames U V L R X Y hL hR hUV
  refine ⟨A,hA,hB,?_⟩
  have h₁ := criticalFolding_right_gram_step V A
  have h₂ := criticalFolding_left_gram_step U A
  dsimp only at h₁ h₂ hX hY
  rw [hV] at h₁
  rw [hU] at h₂
  simp only [hB] at h₁
  simp only [hA] at h₂
  exact ⟨h₁.symm.trans hY,h₂.symm.trans hX⟩

end CornerActualScan
end IsingInAField
