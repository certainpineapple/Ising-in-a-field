import IsingInAField.CriticalFoldingRectangularPad

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Zero-padding compatible local maps and then composing retains exactly
the single common support at the intermediate bond. -/
theorem criticalPadRect_mul {I J K I' J' K' : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype I'] [Fintype J']
    [DecidableEq I'] [DecidableEq J'] [DecidableEq K'] [DecidableEq J]
    (e : I ↪ I') (f : J ↪ J') (g : K ↪ K')
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    criticalPadRect e f A * criticalPadRect f g B = criticalPadRect e g (A*B) := by
  unfold criticalPadRect
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (criticalPadIsometry f)ᴴ (criticalPadIsometry f),
    criticalPadIsometry_star_mul f, Matrix.one_mul]

theorem criticalPadRect_conjTranspose {I J I' J' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I'] [DecidableEq J']
    (e : I ↪ I') (f : J ↪ J') (A : Matrix I J ℂ) :
    (criticalPadRect e f A)ᴴ = criticalPadRect f e Aᴴ := by
  simp only [criticalPadRect, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem criticalPadRect_id_left {I J J' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J']
    (f : J ↪ J') (A : Matrix I J ℂ) :
    criticalPadRect (Function.Embedding.refl I) f A = A * (criticalPadIsometry f)ᴴ := by
  have h : criticalPadIsometry (Function.Embedding.refl I) = (1 : Matrix I I ℂ) := by
    ext i j
    simp [criticalPadIsometry, Matrix.one_apply]
  simp [criticalPadRect,h]

theorem criticalPadRect_id_right {I J I' : Type*}
    [Fintype I] [Fintype J] [DecidableEq I'] [DecidableEq J]
    (e : I ↪ I') (A : Matrix I J ℂ) :
    criticalPadRect e (Function.Embedding.refl J) A = criticalPadIsometry e * A := by
  have h : criticalPadIsometry (Function.Embedding.refl J) = (1 : Matrix J J ℂ) := by
    ext i j
    simp [criticalPadIsometry, Matrix.one_apply]
  simp [criticalPadRect,h]

theorem criticalPadRect_frob_mass {I J I' J' : Type*}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    (e : I ↪ I') (f : J ↪ J') (A : Matrix I J ℂ) :
    (∑ i, ∑ j, Complex.normSq (criticalPadRect e f A i j)) =
      ∑ i, ∑ j, Complex.normSq (A i j) := by
  classical
  have hrow (i : I') :
      (∑ j, Complex.normSq (criticalPadRect e f A i j)) =
      ∑ j : J, Complex.normSq (criticalPadRect e f A i (f j)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
    · simp
    · intro j _ hj
      have ho : j ∉ Set.range f := by
        simpa only [Set.mem_range,Finset.mem_map,Finset.mem_univ,true_and] using hj
      simp [criticalPadRect_right_off _ _ _ _ ho]
  simp_rw [hrow]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
  · simp [criticalPadRect_on]
  · intro i _ hi
    have ho : i ∉ Set.range e := by
      simpa only [Set.mem_range,Finset.mem_map,Finset.mem_univ,true_and] using hi
    simp [criticalPadRect_left_off _ _ _ ho]

end CornerActualScan
end IsingInAField
