import IsingInAField.CriticalTrialOperatorNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Matrix
open scoped Matrix.L2OpNorm

namespace IsingInAField
namespace CornerActualScan

/-- Coordinate parameterization with the Euclidean/Frobenius metric
on the two local matrices, distinct from their output operator norms. -/
abbrev CriticalTrialCoords (D : ℕ) := EuclideanSpace ℂ (Bool × Fin D × Fin D)

def criticalTrialPairFromCoords {D : ℕ} (x : CriticalTrialCoords D) :
    Bool → Matrix (Fin D) (Fin D) ℂ := fun a => Matrix.of fun i j => x (a,i,j)

def criticalTrialCoordsFromPair {D : ℕ} (A : Bool → Matrix (Fin D) (Fin D) ℂ) :
    CriticalTrialCoords D := (WithLp.equiv 2 _).symm fun a => A a.1 a.2.1 a.2.2

theorem criticalTrialPairFromCoords_roundTrip {D : ℕ} (A : Bool → Matrix (Fin D) (Fin D) ℂ) :
    criticalTrialPairFromCoords (criticalTrialCoordsFromPair A) = A := by
  funext b
  ext i j
  rfl

private theorem criticalTrialCoord_continuous {D : ℕ} (a : Bool × Fin D × Fin D) :
    Continuous (fun x : CriticalTrialCoords D => x a) :=
  (EuclideanSpace.proj a).continuous

theorem criticalTrialE_coords_continuous (D : ℕ) :
    Continuous (fun x : CriticalTrialCoords D => criticalTrialE (criticalTrialPairFromCoords x)) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun x : CriticalTrialCoords D =>
    ∑ b : Bool, x (b,i.1,j.1) * star (x (b,i.2,j.2)))
  exact continuous_finset_sum _ (fun b _ =>
    (criticalTrialCoord_continuous _).mul (criticalTrialCoord_continuous _).star)

theorem criticalTrialB_coords_continuous (D : ℕ) (q : ℝ) :
    Continuous (fun x : CriticalTrialCoords D => criticalTrialB q (criticalTrialPairFromCoords x)) := by
  apply continuous_matrix
  intro i j
  simp only [criticalTrialB,criticalTrialPencil,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,
    criticalTrialPairFromCoords,smul_eq_mul]
  apply continuous_finset_sum
  intro s _
  have hb (u v : Fin D) : Continuous (fun x : CriticalTrialCoords D =>
    ∑ b : Bool, (criticalLocalColumn q s b : ℂ)*x (b,u,v)) :=
    continuous_finset_sum _ fun b _ => continuous_const.mul (criticalTrialCoord_continuous _)
  exact (continuous_const.mul (hb _ _)).mul ((hb _ _).star)

theorem criticalTrialE_eq_zero_iff {D : ℕ} (A : Bool → Matrix (Fin D) (Fin D) ℂ) :
    criticalTrialE A=0 ↔ A=0 := by
  constructor
  · intro h
    funext b
    ext i j
    have he := congrFun (congrFun h (i,i)) (j,j)
    change (∑ a : Bool, A a i j * star (A a i j)) = 0 at he
    have hsum : (∑ a : Bool, Complex.normSq (A a i j)) = 0 := by
      apply Complex.ofReal_injective
      push_cast
      simpa only [Complex.mul_conj,Complex.star_def] using he
    have hb : Complex.normSq (A b i j) ≤ 0 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun a _ => Complex.normSq_nonneg (A a i j)) (Finset.mem_univ b)
    exact Complex.normSq_eq_zero.mp (le_antisymm hb (Complex.normSq_nonneg _))
  · rintro rfl
    ext i j
    simp [criticalTrialE]

theorem criticalTrialE_smul_real {D : ℕ} (A : Bool → Matrix (Fin D) (Fin D) ℂ) (r : ℝ) :
    criticalTrialE ((r : ℂ) • A) = ((r^2 : ℝ) : ℂ) • criticalTrialE A := by
  ext i j
  simp only [criticalTrialE,Pi.smul_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
    Complex.ofReal_pow,StarMul.star_mul,Complex.star_def,Complex.conj_ofReal,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem criticalTrialB_smul_real {D : ℕ} (q : ℝ) (A : Bool → Matrix (Fin D) (Fin D) ℂ) (r : ℝ) :
    criticalTrialB q ((r : ℂ) • A) = ((r^2 : ℝ) : ℂ) • criticalTrialB q A := by
  have hP (s : Bool) :
      criticalTrialPencil q s ((r : ℂ) • A) = (r : ℂ) • criticalTrialPencil q s A := by
    ext i j
    simp only [criticalTrialPencil,Matrix.sum_apply,Matrix.smul_apply,Pi.smul_apply,
      smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  ext i j
  simp only [criticalTrialB,Matrix.of_apply,hP,Matrix.smul_apply,smul_eq_mul,
    Complex.ofReal_pow,StarMul.star_mul,Complex.star_def,Complex.conj_ofReal,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

end CornerActualScan
end IsingInAField
