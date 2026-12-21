import IsingInAField.CriticalFoldingLocalGauge
import IsingInAField.CriticalFoldingSchmidtSupportData
import IsingInAField.CriticalReducedDensity

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- The same physical word viewed at successive prefix cuts. Here the
state is indexed by the later cut, and the earlier cut uses the unique
length cast, not a site permutation. -/
noncomputable def criticalFoldingPrevCut {m n : ℕ} (φ : Bits ((m+1)+n)→ℂ) :
    Matrix (Bits m) (Bits (n+1)) ℂ :=
  Matrix.of fun a b => φ (Fin.append a b ∘ Fin.cast (Nat.succ_add_eq_add_succ m n))

theorem criticalFolding_cut_word_match {m n : ℕ} (φ : Bits ((m+1)+n)→ℂ)
    (a : Bits m) (b : Bits n) (s : Bool) :
    criticalFoldingPrevCut φ a (Fin.cons s b) =
      criticalCutCoefficients (m+1) n φ (Fin.snoc a s) b := by
  change φ (Fin.append a (Fin.cons s b) ∘ Fin.cast (Nat.succ_add_eq_add_succ m n)) =
    φ (Fin.append (Fin.snoc a s) b)
  rw [Fin.append_left_snoc]

/-- The two arbitrary balanced Schmidt decompositions of successive
physical prefix cuts can be glued on their true nonzero support.
In particular one does not need consistent choices in degenerate
Schmidt eigenspaces. -/
theorem criticalFolding_physical_adjacent_gauge {m n I J : ℕ}
    (φ : Bits ((m+1)+n)→ℂ)
    (U : Matrix (Bits m) (Fin I) ℂ) (V : Matrix (Fin I) (Bits (n+1)) ℂ)
    (U' : Matrix (Bits (m+1)) (Fin J) ℂ) (V' : Matrix (Fin J) (Bits n) ℂ)
    (s : Fin I→ℝ) (t : Fin J→ℝ) (hs : ∀ i, 0<s i) (ht : ∀ j, 0<t j)
    (hPrev : criticalFoldingPrevCut φ=U*V)
    (hNext : criticalCutCoefficients (m+1) n φ=U'*V')
    (hU : Uᴴ*U=diagonal (fun i => (s i : ℂ))) (hV : V*Vᴴ=diagonal (fun i => (s i : ℂ)))
    (hU' : U'ᴴ*U'=diagonal (fun i => (t i : ℂ))) (hV' : V'*V'ᴴ=diagonal (fun i => (t i : ℂ))) :
    ∃ A : Bool → Matrix (Fin I) (Fin J) ℂ,
      (∀ a b j, (U*A b) a j = U' (Fin.snoc a b) j) ∧
      (∀ b i c, (A b*V') i c = V i (Fin.cons b c)) ∧
      criticalFoldingKraus A (diagonal fun j => (t j : ℂ)) = diagonal (fun i => (s i : ℂ)) ∧
      criticalFoldingKraus (fun a => (A a)ᴴ) (diagonal fun i => (s i : ℂ)) =
        diagonal fun j => (t j : ℂ) := by
  classical
  obtain ⟨L,_,hL,_⟩ := criticalFolding_balanced_frame_inverses U V s hs hU hV
  obtain ⟨_,R,_,hR⟩ := criticalFolding_balanced_frame_inverses U' V' t ht hU' hV'
  let X (a : Bool) : Matrix (Bits m) (Fin J) ℂ := Matrix.of fun b j => U' (Fin.snoc b a) j
  let Y (a : Bool) : Matrix (Fin I) (Bits n) ℂ := Matrix.of fun i c => V i (Fin.cons a c)
  have hUV (a) : U*Y a=X a*V' := by
    ext b c
    change (U*V) b (Fin.cons a c) = (U'*V') (Fin.snoc b a) c
    rw [← hPrev,← hNext]
    exact criticalFolding_cut_word_match φ b c a
  have hX : (Matrix.of (fun p : Bits m×Bool => fun j : Fin J => X p.2 p.1 j))ᴴ *
      Matrix.of (fun p : Bits m×Bool => fun j : Fin J => X p.2 p.1 j) =
      diagonal (fun j => (t j : ℂ)) := by
    ext i j
    rw [← hU']
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,X]
    let e : Bits m×Bool ≃ Bits (m+1) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (m+1) => Bool))
    exact e.sum_comp (fun a => star (U' a i)*U' a j)
  have hY : (Matrix.of (fun i : Fin I => fun p : Bool×Bits n => Y p.1 i p.2)) *
      (Matrix.of (fun i : Fin I => fun p : Bool×Bits n => Y p.1 i p.2))ᴴ =
      diagonal (fun i => (s i : ℂ)) := by
    ext i j
    rw [← hV]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Y]
    exact (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
      (fun a => V i a*star (V j a))
  obtain ⟨A,hA,hB,hC,hD⟩ := criticalFolding_neighboring_frames_balanced U V' L R X Y
    hL hR hUV s t hU hV' hX hY
  exact ⟨A,fun a b j => congrFun (congrFun (hA b) a) j,
    fun b i c => congrFun (congrFun (hB b) i) c,hC,hD⟩

end CornerActualScan
end IsingInAField
