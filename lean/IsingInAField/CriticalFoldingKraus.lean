import IsingInAField.CriticalFoldingOrderUnit
import IsingInAField.CriticalPhysicalTopIndex

open Matrix Filter
open scoped BigOperators ComplexOrder Matrix.L2OpNorm
namespace IsingInAField
namespace CornerActualScan

/-- The local double-layer transfer of a possibly rectangular MPS tensor. -/
noncomputable def criticalFoldingE {I J : Type*}
    (A : Bool → Matrix I J ℂ) : Matrix (I×I) (J×J) ℂ :=
  Matrix.of fun x y => ∑ a, A a x.1 y.1 * star (A a x.2 y.2)

/-- The same transfer in the operator picture. -/
noncomputable def criticalFoldingKraus {I J : Type*} [Fintype I] [Fintype J]
    (A : Bool → Matrix I J ℂ) : Matrix J J ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun X := ∑ a, A a * X * (A a)ᴴ
  map_add' X Y := by simp [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' r X := by simp [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem criticalFoldingKraus_positive {I J : Type*} [Fintype I] [Fintype J]
    (A : Bool → Matrix I J ℂ) (X : Matrix J J ℂ) (hX : X.PosSemidef) :
    (criticalFoldingKraus A X).PosSemidef := by
  change (∑ a : Bool, A a * X * (A a)ᴴ).PosSemidef
  rw [Fintype.sum_bool]
  exact (hX.mul_mul_conjTranspose_same _).add (hX.mul_mul_conjTranspose_same _)

theorem criticalFoldingKraus_conjTranspose {I J : Type*} [Fintype I] [Fintype J]
    (A : Bool → Matrix I J ℂ) (X : Matrix J J ℂ) :
    (criticalFoldingKraus A X)ᴴ = criticalFoldingKraus A Xᴴ := by
  change (∑ a : Bool, A a * X * (A a)ᴴ)ᴴ = ∑ a : Bool, A a * Xᴴ * (A a)ᴴ
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- Matrix operator entries become exactly the two copies of the local
bond index in the transfer vector, without extra transposition. -/
theorem criticalFoldingE_vectorize {I J : Type*} [Fintype I] [Fintype J]
    (A : Bool → Matrix I J ℂ) (X : Matrix J J ℂ) :
    (criticalFoldingE A).mulVec (fun y => X y.1 y.2) =
      fun x => criticalFoldingKraus A X x.1 x.2 := by
  funext x
  change (∑ y : J×J, (∑ a, A a x.1 y.1 * star (A a x.2 y.2)) * X y.1 y.2) =
    (∑ a : Bool, A a * X * (A a)ᴴ) x.1 x.2
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  let f (i j : J) := (A a x.1 i * star (A a x.2 j)) * X i j
  change (∑ p : J×J, f p.1 p.2) = _
  rw [Fintype.sum_prod_type',Finset.sum_comm]
  simp only [f,Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem criticalFoldingE_conjTranspose {I J : Type*}
    (A : Bool → Matrix I J ℂ) :
    (criticalFoldingE A)ᴴ = criticalFoldingE (fun b => (A b)ᴴ) := by
  ext i j
  simp only [criticalFoldingE,Matrix.conjTranspose_apply,Matrix.of_apply,star_sum,StarMul.star_mul,star_star]
  apply Finset.sum_congr rfl
  intro b _
  ring

end CornerActualScan
end IsingInAField
