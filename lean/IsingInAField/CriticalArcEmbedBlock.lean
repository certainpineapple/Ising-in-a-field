import IsingInAField.CriticalSingularUniformOperations
import IsingInAField.CriticalSingularScale

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Embed one arc-to-arc matrix into the full rectangular array, with
all entries outside its block set to zero. -/
noncomputable def criticalArcEmbedBlock {m n : ℕ} (a b : Fin m) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun i j => if i.1=a ∧ j.1=b then A i.2 j.2 else 0

private def criticalArcBlockSites {m n : ℕ} (a : Fin m) :
    Fin n ≃ {x : Fin m × Fin n // x.1=a} where
  toFun i := ⟨(a,i),rfl⟩
  invFun i := i.val.2
  left_inv _ := rfl
  right_inv i := Subtype.ext (Prod.ext i.property.symm rfl)

private def criticalArcBlockOrder {m n : ℕ} (a : Fin m) :
    (Fin n ⊕ {x : Fin m × Fin n // x.1≠a}) ≃ Fin m × Fin n :=
  (Equiv.sumCongr (criticalArcBlockSites a) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun x : Fin m × Fin n => x.1 = a))

theorem criticalArcEmbedBlock_count {m n : ℕ} (a b : Fin m)
    (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (criticalArcEmbedBlock a b A) t).card =
      (criticalSingularHigh A t).card := by
  let P := @criticalArcBlockOrder m n a
  let Q := @criticalArcBlockOrder m n b
  let B := (Matrix.fromBlocks A 0 0 0 : Matrix
    (Fin n ⊕ {x : Fin m × Fin n // x.1≠a})
    (Fin n ⊕ {x : Fin m × Fin n // x.1≠b}) ℝ)
  have hB : criticalArcEmbedBlock a b A = Matrix.reindex P Q B := by
    ext i j
    obtain ⟨i,rfl⟩ := P.surjective i
    obtain ⟨j,rfl⟩ := Q.surjective j
    change _ = B.submatrix P.symm Q.symm (P i) (Q j)
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rcases i with i|⟨i,hi⟩ <;> rcases j with j|⟨j,hj⟩ <;>
      simp [P,Q,B,criticalArcBlockOrder,criticalArcBlockSites,criticalArcEmbedBlock,
        Equiv.sumCompl_apply_inl,Equiv.sumCompl_apply_inr] <;> simp_all
  rw [hB,criticalSingularHigh_reindex _ _ _ ht,criticalSingularHigh_fromBlocks _ _ ht,
    criticalSingularHigh_zero _ ht,add_zero]

theorem criticalArcEmbedBlock_sum {m n : ℕ} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    A = ∑ ab : Fin m × Fin m, criticalArcEmbedBlock ab.1 ab.2
      (A.submatrix (fun i => (ab.1,i)) (fun j => (ab.2,j))) := by
  ext i j
  simp only [Matrix.sum_apply,criticalArcEmbedBlock,Matrix.of_apply,Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (i.1,j.1)]
  · simp
  · intro q _ hq
    have h : ¬(i.1=q.1 ∧ j.1=q.2) := by
      rintro ⟨h₁,h₂⟩
      exact hq (Prod.ext h₁.symm h₂.symm)
    rw [if_neg h]
  · simp

end CornerActualScan
end IsingInAField
