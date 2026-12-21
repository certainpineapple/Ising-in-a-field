import IsingInAField.CriticalFoldingLocalBound
import IsingInAField.CriticalFoldingHorizontalReflection
import Mathlib.Data.Matrix.Kronecker

open Matrix
open scoped BigOperators Kronecker
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_scan_map {I : Type*} [Fintype I] [DecidableEq I]
    {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (n : ℕ) (M : Fin n → Matrix I I R) :
    f.mapMatrix (scanMatrixProduct n M)=scanMatrixProduct n (fun i => f.mapMatrix (M i)) := by
  induction n with
  | zero => simp [scanMatrixProduct]
  | succ n ih => rw [scanMatrixProduct,scanMatrixProduct,map_mul,ih]

private theorem criticalFolding_scan_kronecker {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (n : ℕ) (A : Fin n → Matrix I I ℂ) (B : Fin n → Matrix J J ℂ) :
    scanMatrixProduct n (fun t => A t ⊗ₖ B t) =
      scanMatrixProduct n A ⊗ₖ scanMatrixProduct n B := by
  induction n with
  | zero => simp [scanMatrixProduct,one_kronecker_one]
  | succ n ih =>
    rw [scanMatrixProduct,scanMatrixProduct,scanMatrixProduct,ih,mul_kronecker_mul]

/-- Product of local doubled transfers equals the expansion over the
two entire spin words, including all open horizontal and virtual legs. -/
theorem criticalFolding_word_expansion {D : ℕ} (n : ℕ) (q : ℝ)
    (A : Fin n → Bool → Matrix (Fin D) (Fin D) ℂ)
    (x y : Bool×(Fin D×Fin D)) :
    scanMatrixProduct n (fun i => criticalFoldingB q (A i)) x y =
      ∑ a : Bits n, ∑ b : Bits n,
        (criticalFoldingWordSlice q a b x.1 y.1 : ℂ) *
          scanMatrixProduct n (fun i => A i (a i)) x.2.1 y.2.1 *
          star (scanMatrixProduct n (fun i => A i (b i)) x.2.2 y.2.2) := by
  classical
  let K (i : Fin n) (p : Bool×Bool) :=
    (Complex.ofRealHom.mapMatrix (criticalLocalSlice q p.1 p.2)) ⊗ₖ
      (A i p.1 ⊗ₖ (starRingEnd ℂ).mapMatrix (A i p.2))
  have hlocal (i : Fin n) : criticalFoldingB q (A i) = ∑ p : Bool×Bool, K i p := by
    ext u v
    rw [criticalFoldingB_eq_spin_slice, Matrix.sum_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change _ = (criticalLocalSlice q a b u.1 v.1 : ℂ) *
      (A i a u.2.1 v.2.1 * star (A i b u.2.2 v.2.2))
    ring
  simp_rw [hlocal]
  rw [scanMatrixProduct_sum_choices,Matrix.sum_apply]
  let e : (Fin n → Bool×Bool) ≃ Bits n×Bits n := Equiv.arrowProdEquivProdArrow _ _ _
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change scanMatrixProduct n (fun i => K i (a i,b i)) x y = _
  unfold K
  rw [criticalFolding_scan_kronecker,criticalFolding_scan_kronecker,
    ← criticalFolding_scan_map,← criticalFolding_scan_map]
  change (criticalFoldingWordSlice q a b x.1 y.1 : ℂ) *
    (scanMatrixProduct n (fun i => A i (a i)) x.2.1 y.2.1 *
      star (scanMatrixProduct n (fun i => A i (b i)) x.2.2 y.2.2)) = _
  ring

end CornerActualScan
end IsingInAField
