import IsingInAField.CriticalFoldingKraus

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- Appending one local tensor to the left half-chain updates its Gram
matrix by the adjoint Kraus map, with the physical bit summed only once. -/
theorem criticalFolding_left_gram_step {P I J : Type*}
    [Fintype P] [Fintype I] [Fintype J]
    (U : Matrix P I ℂ) (A : Bool → Matrix I J ℂ) :
    let V : Matrix (P×Bool) J ℂ := Matrix.of fun p j => (U*A p.2) p.1 j
    Vᴴ*V=criticalFoldingKraus (fun a => (A a)ᴴ) (Uᴴ*U) := by
  dsimp only
  ext i j
  let h (p : P) (a : Bool) := star ((U*A a) p i) * (U*A a) p j
  have hh (a : Bool) : (((U*A a)ᴴ)*(U*A a)) i j =
      ((A a)ᴴ*(Uᴴ*U)*((A a)ᴴ)ᴴ) i j := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  change (∑ x : P×Bool, h x.1 x.2) =
    (∑ a : Bool, (A a)ᴴ*(Uᴴ*U)*((A a)ᴴ)ᴴ) i j
  rw [Fintype.sum_prod_type',Finset.sum_comm,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact hh a

/-- Prepending one local tensor on the right updates its Gram matrix
by the forward Kraus map. -/
theorem criticalFolding_right_gram_step {Q I J : Type*}
    [Fintype Q] [Fintype I] [Fintype J]
    (V : Matrix J Q ℂ) (A : Bool → Matrix I J ℂ) :
    let U : Matrix I (Bool×Q) ℂ := Matrix.of fun i q => (A q.1*V) i q.2
    U*Uᴴ=criticalFoldingKraus A (V*Vᴴ) := by
  dsimp only
  ext i j
  let h (a : Bool) (q : Q) := (A a*V) i q * star ((A a*V) j q)
  have hh (a : Bool) : ((A a*V)*(A a*V)ᴴ) i j =
      (A a*(V*Vᴴ)*(A a)ᴴ) i j := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  change (∑ x : Bool×Q, h x.1 x.2) = (∑ a : Bool, A a*(V*Vᴴ)*(A a)ᴴ) i j
  rw [Fintype.sum_prod_type',Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact hh a

end CornerActualScan
end IsingInAField
