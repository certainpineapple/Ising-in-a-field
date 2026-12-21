import IsingInAField.CriticalMajoranaModeGrid
import Mathlib.Data.Matrix.Notation

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Scalar coefficients for the hyperbolic conjugation on a pair of modes. -/
noncomputable def criticalModeConjugationMatrix (t r u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c := Complex.cosh (t*(2*r))
  let s := Complex.sinh (t*(2*r))
  !![c, Complex.I*u*s; -Complex.I*star u*s, c]

/-- Entrywise action of a matrix of coefficients on a vector of operators. -/
noncomputable def criticalModeOperatorMix {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    [Module ℂ R] (C : Matrix ι ι ℂ) (v : ι → R) (j : ι) : R :=
  ∑ k, C j k • v k

theorem criticalModeOperatorMix_mul {ι R : Type*} [Fintype ι] [AddCommMonoid R] [Module ℂ R]
    (C D : Matrix ι ι ℂ) (v : ι → R) :
    criticalModeOperatorMix C (criticalModeOperatorMix D v) =
      criticalModeOperatorMix (C*D) v := by
  funext j
  simp_rw [criticalModeOperatorMix,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_comm

/-- Sandwiching by fixed matrices acts linearly on a Majorana operator. -/
noncomputable def criticalSandwich {ι : Type*} [Fintype ι] (P Q : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun A := P*A*Q
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' t A := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

/-- The standard sum-indexed pair of the two Majorana flavors. -/
noncomputable def criticalMajoranaModePair {L : ℕ} (f : Fin L → ℂ) :
    Fin 2 → Matrix (Bits L) (Bits L) ℂ :=
  ![criticalMajoranaMode f false,criticalMajoranaMode f true]

theorem criticalMajoranaModePair_action {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ)
    (f : Fin L → ℂ) (t r u : ℂ) (hu : u * star u = 1)
    (hT : M.transpose.mulVec f = (r*u) • f) (hM : M.mulVec f = (r*star u) • f) :
    let H := criticalMajoranaHamiltonian M
    let V := NormedSpace.exp ℂ (t • H)
    let W := NormedSpace.exp ℂ (-(t • H))
    criticalSandwich V W ∘ criticalMajoranaModePair f =
      criticalModeOperatorMix (criticalModeConjugationMatrix t r u) (criticalMajoranaModePair f) := by
  dsimp only
  have h := criticalMajoranaMode_exp_conj M f t r u hu hT hM
  funext j
  fin_cases j
  · exact h.1.trans (by simp [criticalModeConjugationMatrix,criticalModeOperatorMix,
      criticalMajoranaModePair,Fin.sum_univ_two])
  · exact h.2.trans (by
      simp [criticalModeConjugationMatrix,criticalModeOperatorMix,criticalMajoranaModePair,
        Fin.sum_univ_two,add_comm])

private theorem criticalModeOperatorMix_map {ι R S : Type*} [Fintype ι]
    [AddCommMonoid R] [Module ℂ R] [AddCommMonoid S] [Module ℂ S]
    (F : R →ₗ[ℂ] S) (C : Matrix ι ι ℂ) (v : ι → R) :
    F ∘ criticalModeOperatorMix C v = criticalModeOperatorMix C (F ∘ v) := by
  funext j
  simp [criticalModeOperatorMix,map_sum,map_smul]

/-- The coefficient matrix for composed conjugations. Each constituent
matrix acts on the same fixed Majorana mode pair. -/
theorem criticalSandwich_mode_triple {ι : Type*} [Fintype ι]
    (A A' B B' : Matrix ι ι ℂ) (C D : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin 2 → Matrix ι ι ℂ)
    (hA : criticalSandwich A A' ∘ v = criticalModeOperatorMix C v)
    (hB : criticalSandwich B B' ∘ v = criticalModeOperatorMix D v) :
    criticalSandwich (A*B*A) (A'*B'*A') ∘ v = criticalModeOperatorMix (C*D*C) v := by
  have hfinite : criticalSandwich (A*B*A) (A'*B'*A') ∘ v =
      criticalSandwich A A' ∘ (criticalSandwich B B' ∘ (criticalSandwich A A' ∘ v)) := by
    funext j
    change (A*B*A) * v j * (A'*B'*A') =
      A * (B * (A * v j * A') * B') * A'
    simp only [Matrix.mul_assoc]
  rw [hfinite,hA,criticalModeOperatorMix_map,hB,criticalModeOperatorMix_mul,
    criticalModeOperatorMix_map,hA,criticalModeOperatorMix_mul]

end CornerActualScan
end IsingInAField
