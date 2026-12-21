import IsingInAField.CriticalMPSArcProduct
import IsingInAField.CornerActualScan

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Padded left frame realized by multiplying the first i physical
tensors and fixing the exterior index to zero. -/
noncomputable def criticalFoldingPrefixAmplitudes {D L : ℕ} [NeZero D]
    (A : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ)
    (i : ℕ) (hi : i≤L) : Matrix (Bits i) (Fin D) ℂ :=
  Matrix.of fun a j =>
    scanMatrixProduct i (fun t => A (Fin.castLE hi t) (a t)) 0 j

private theorem criticalFolding_scan_snoc {B : Type*} [Fintype B] [DecidableEq B]
    (n : ℕ) (M : Fin (n+1) → Matrix B B ℂ) :
    scanMatrixProduct (n+1) M =
      scanMatrixProduct n (fun i => M i.castSucc) * M (Fin.last n) := by
  simp only [criticalMPS_scan_eq_list_prod]
  rw [List.ofFn_succ',List.concat_eq_append,List.prod_append]
  simp

theorem criticalFolding_prefix_snoc {D L : ℕ} [NeZero D]
    (A : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ)
    (i : ℕ) (hi : i+1≤L) (a : Bits i) (b : Bool) (j : Fin D) :
    criticalFoldingPrefixAmplitudes A (i+1) hi (Fin.snoc a b) j =
      (criticalFoldingPrefixAmplitudes A i (by omega)*A ⟨i,by omega⟩ b) a j := by
  simp only [criticalFoldingPrefixAmplitudes,Matrix.of_apply,Matrix.mul_apply]
  rw [criticalFolding_scan_snoc]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,Matrix.mul_apply]
  rfl

/-- Any collection of prefix frames with the physical adjoining-site
recurrence and normalized left boundary is exactly the open product. -/
theorem criticalFolding_prefix_frames_eq_products {D L : ℕ} [NeZero D]
    (A : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ)
    (U : ∀ (i : ℕ), i≤L → Matrix (Bits i) (Fin D) ℂ)
    (h0 : ∀ a j, U 0 (by omega) a j=if j=0 then 1 else 0)
    (hstep : ∀ i (hi : i+1≤L) (a : Bits i) (b : Bool) (j : Fin D),
      U (i+1) hi (Fin.snoc a b) j=(U i (by omega)*A ⟨i, by omega⟩ b) a j) :
    ∀ i (hi : i≤L), U i hi=criticalFoldingPrefixAmplitudes A i hi := by
  intro i
  induction i with
  | zero =>
    intro hi
    ext a j
    rw [h0]
    simp [criticalFoldingPrefixAmplitudes,scanMatrixProduct,Matrix.one_apply,eq_comm]
  | succ i ih =>
    intro hi
    ext a j
    obtain ⟨⟨b,c⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (i+1) => Bool)).surjective a
    change U (i+1) hi (Fin.snoc c b) j = criticalFoldingPrefixAmplitudes A (i+1) hi (Fin.snoc c b) j
    rw [hstep,criticalFolding_prefix_snoc,ih (by omega)]

/-- Padded right frame realized by multiplying the final n physical
tensors and fixing the exterior index to zero. -/
noncomputable def criticalFoldingSuffixAmplitudes {D L : ℕ} [NeZero D]
    (A : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ)
    (n : ℕ) (hn : n≤L) : Matrix (Fin D) (Bits n) ℂ :=
  Matrix.of fun j a =>
    scanMatrixProduct n (fun t => A ⟨L-n+t.val,by have := t.isLt; omega⟩ (a t)) j 0

theorem criticalFolding_suffix_cons {D L : ℕ} [NeZero D]
    (A : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ)
    (n : ℕ) (hn : n+1≤L) (a : Bits n) (b : Bool) (j : Fin D) :
    criticalFoldingSuffixAmplitudes A (n+1) hn j (Fin.cons b a) =
      (A ⟨L-(n+1),by omega⟩ b*criticalFoldingSuffixAmplitudes A n (by omega)) j a := by
  simp only [criticalFoldingSuffixAmplitudes,Matrix.of_apply]
  rw [scanMatrixProduct]
  simp only [Fin.cons_zero,Fin.cons_succ,Matrix.mul_apply]
  have hidx (t : Fin n) : (⟨L-(n+1)+t.succ.val,by have := t.succ.isLt; omega⟩ : Fin L) =
      ⟨L-n+t.val,by have := t.isLt; omega⟩ := Fin.ext (by simp; omega)
  simp only [hidx]
  rfl

/-- Reverse induction certifies the padded right frames as the actual
suffix products, independently of the chosen left frame gauges. -/
theorem criticalFolding_suffix_frames_eq_products {D L : ℕ} [NeZero D]
    (A : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ)
    (V : ∀ (n : ℕ), n≤L → Matrix (Fin D) (Bits n) ℂ)
    (h0 : ∀ j a, V 0 (by omega) j a=if j=0 then 1 else 0)
    (hstep : ∀ n (hn : n+1≤L) (a : Bits n) (b : Bool) (j : Fin D),
      V (n+1) hn j (Fin.cons b a)=(A ⟨L-(n+1),by omega⟩ b*V n (by omega)) j a) :
    ∀ n (hn : n≤L), V n hn=criticalFoldingSuffixAmplitudes A n hn := by
  intro n
  induction n with
  | zero =>
    intro hn
    ext j a
    rw [h0]
    simp [criticalFoldingSuffixAmplitudes,scanMatrixProduct,Matrix.one_apply]
  | succ n ih =>
    intro hn
    ext j a
    obtain ⟨⟨b,c⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective a
    change V (n+1) hn j (Fin.cons b c) = criticalFoldingSuffixAmplitudes A (n+1) hn j (Fin.cons b c)
    rw [hstep,criticalFolding_suffix_cons,ih (by omega)]

end CornerActualScan
end IsingInAField
