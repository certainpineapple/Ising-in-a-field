import IsingInAField.CriticalFermionicAction
import IsingInAField.CriticalGaussianExpandRows
import Mathlib.LinearAlgebra.Matrix.Reindex

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalFermionicConj {L : ℕ} (σ : Equiv.Perm (Fin L)) :
    Matrix (Bits L) (Bits L) ℂ →+* Matrix (Bits L) (Bits L) ℂ where
  toFun A := criticalFermionicReorder σ * A * (criticalFermionicReorder σ).conjTranspose
  map_zero' := by simp
  map_one' := by simpa using Matrix.mul_eq_one_comm.mp (criticalFermionicReorder_unitary σ)
  map_add' A B := by simp [Matrix.add_mul,Matrix.mul_add]
  map_mul' A B := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (criticalFermionicReorder σ).conjTranspose,
      criticalFermionicReorder_unitary σ,one_mul]

private theorem criticalFermionicConj_smul {L : ℕ} (σ : Equiv.Perm (Fin L))
    (z : ℂ) (A : Matrix (Bits L) (Bits L) ℂ) :
    criticalFermionicConj σ (z • A) = z • criticalFermionicConj σ A := by
  simp [criticalFermionicConj,Matrix.mul_smul,Matrix.smul_mul]

private theorem criticalFermionicConj_majorana {L : ℕ} (σ : Equiv.Perm (Fin L))
    (j : Fin L) (y : Bool) :
    criticalFermionicConj σ (criticalMajorana (j,y)) = criticalMajorana (σ j,y) := by
  change (criticalFermionicReorder σ * criticalMajorana (j,y)) *
    (criticalFermionicReorder σ).conjTranspose = _
  rw [criticalFermionicReorder_intertwines,Matrix.mul_assoc,
    Matrix.mul_eq_one_comm.mp (criticalFermionicReorder_unitary σ),mul_one]

/-- Covariance matrix expressed in the reordered mode labels. -/
noncomputable def criticalReorderedPhase {L : ℕ} (σ : Equiv.Perm (Fin L))
    (O : Matrix (Fin L) (Fin L) ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.reindex σ σ O

theorem criticalReorderedPhase_orthogonal {L : ℕ} (σ : Equiv.Perm (Fin L))
    (O : Matrix (Fin L) (Fin L) ℝ) (hO : O*O.transpose = 1) :
    criticalReorderedPhase σ O * (criticalReorderedPhase σ O).transpose = 1 := by
  let r := Matrix.reindexAlgEquiv ℝ ℝ σ
  have hT : (r O).transpose = r O.transpose := by
    ext i j
    rfl
  change r O * (r O).transpose = 1
  rw [hT,← map_mul,hO,map_one]

private theorem criticalFermionicConj_rotated {L : ℕ} (σ : Equiv.Perm (Fin L))
    (O : Matrix (Fin L) (Fin L) ℝ) (j : Fin L) (b : Bool) :
    criticalFermionicConj σ (criticalRotatedMajorana 1 O (j,b)) =
      criticalRotatedMajorana 1 (criticalReorderedPhase σ O) (σ j,b) := by
  cases b
  all_goals
    simp only [criticalRotatedMajorana,criticalMajoranaMode,if_true,if_false,Bool.false_eq_true,
      map_sum,criticalFermionicConj_smul,criticalFermionicConj_majorana]
    apply Fintype.sum_equiv σ
    intro i
    simp [criticalReorderedPhase,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.one_apply]

private theorem critical_noncommProd_reindex {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [Monoid A] (e : Equiv.Perm ι) (f : ι → A)
    (h : ∀ i j, i ≠ j → Commute (f i) (f j)) :
    Finset.univ.noncommProd (fun i => f (e i))
        (fun i _ j _ hij => h _ _ (e.injective.ne hij)) =
      Finset.univ.noncommProd f (fun i _ j _ hij => h i j hij) := by
  let L := (Finset.univ : Finset ι).toList
  have hL : L.toFinset = Finset.univ := Finset.toList_toFinset _
  have hM : (L.map e).toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_univ,iff_true]
    exact ⟨e.symm i,by simp [L],e.apply_symm_apply i⟩
  have hLn : L.Nodup := Finset.nodup_toList _
  have hMn : (L.map e).Nodup := hLn.map e.injective
  calc
    _ = (L.map (fun i => f (e i))).prod := by
      rw [← hL,Finset.noncommProd_toFinset _ _ _ hLn]
    _ = ((L.map e).map f).prod := by simp only [List.map_map,Function.comp_def]
    _ = _ := by
      have hm := Finset.noncommProd_toFinset (L.map e) f (fun i _ j _ hij => h i j hij) hMn
      exact hm.symm.trans (Finset.noncommProd_congr hM (fun _ _ => rfl) _)

/-- The true fermion reordering acts on the all-plus projector by
permuting both indices of its physical covariance. -/
theorem criticalFermionicConj_phaseProjector {L : ℕ} (σ : Equiv.Perm (Fin L))
    (O : Matrix (Fin L) (Fin L) ℝ) (hO : O*O.transpose = 1) :
    criticalFermionicConj σ (criticalJointProjector 1 O (by simp) hO (fun _ => false)) =
      criticalJointProjector 1 (criticalReorderedPhase σ O) (by simp)
        (criticalReorderedPhase_orthogonal σ O hO) (fun _ => false) := by
  classical
  let D := criticalReorderedPhase σ O
  let f := criticalJointFactor 1 D (fun _ => false)
  have h (j : Fin L) :
      criticalFermionicConj σ (criticalJointFactor 1 O (fun _ => false) j) = f (σ j) := by
    simp only [f,D,criticalJointFactor,criticalRotatedSign,map_add,map_one,map_mul,
      criticalFermionicConj_smul,criticalFermionicConj_rotated]
  unfold criticalJointProjector criticalJointPartialProjector
  rw [Finset.map_noncommProd]
  have hcomm (i j : Fin L) (hij : i ≠ j) : Commute (f i) (f j) := by
    let S := criticalRotatedSign (1 : Matrix (Fin L) (Fin L) ℝ) D
    have hS := criticalRotatedSign_pairwise (1 : Matrix (Fin L) (Fin L) ℝ) D
      (by simp) (criticalReorderedPhase_orthogonal σ O hO) i j hij
    change Commute (((2 : ℂ)⁻¹) • (1 + (chainSpin false : ℂ) • S i))
      (((2 : ℂ)⁻¹) • (1 + (chainSpin false : ℂ) • S j))
    exact ((Commute.add_left (Commute.one_left _)
      (Commute.add_right (Commute.one_right _)
        ((hS.smul_left _).smul_right _))).smul_left _).smul_right _
  exact (Finset.noncommProd_congr rfl (fun j _ => h j) _).trans
    (critical_noncommProd_reindex σ f hcomm)

end CornerActualScan
end IsingInAField
