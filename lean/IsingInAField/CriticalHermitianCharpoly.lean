import IsingInAField.CriticalSingularHighSubspace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

open Matrix Polynomial

namespace IsingInAField
namespace CornerActualScan

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- An orthogonal diagonalization gives all characteristic roots,
with their multiplicities. -/
theorem criticalOrthogonal_charpoly_roots {A U : Matrix κ κ ℝ} {d : κ → ℝ}
    (hU : U * star U = 1) (hU' : star U * U = 1)
    (hdiag : star U * A * U = diagonal d) :
    A.charpoly.roots = Finset.univ.val.map d := by
  have haux (x : ℝ) :
      star U * (Matrix.scalar κ x - A) * U = diagonal (fun i => x - d i) := by
    rw [mul_sub,sub_mul,hdiag]
    have hs : star U * Matrix.scalar κ x * U = Matrix.scalar κ x := by
      have hc : star U * Matrix.scalar κ x = Matrix.scalar κ x * star U := by
        ext i j
        simp [Matrix.scalar_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
      rw [hc,mul_assoc,hU',mul_one]
    rw [hs,Matrix.scalar_apply,← Matrix.diagonal_sub]
  have hχ : A.charpoly = ∏ i : κ, (X-C (d i)) := by
    apply Polynomial.funext
    intro x
    rw [Matrix.charpoly,Matrix.eval_det,Matrix.matPolyEquiv_charmatrix,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_prod]
    simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    have hh := congrArg Matrix.det (haux x)
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal] at hh
    have hd := congrArg Matrix.det hU
    rw [Matrix.det_mul,Matrix.det_one] at hd
    calc
      _ = (star U).det * (Matrix.scalar κ x-A).det * U.det := by
        calc
          _ = ((scalar κ x-A).det)*(U.det*(star U).det) := by rw [hd,mul_one]
          _ = _ := by ring
      _ = _ := hh
  rw [hχ]
  change (Finset.univ.val.map (fun i => X - C (d i))).prod.roots = _
  simpa only [Multiset.map_map,Function.comp_def] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map d)

/-- The roots of the characteristic polynomial retain the multiplicity
of the finite Hermitian eigenvalue family. -/
theorem criticalHermitian_charpoly_roots {A : Matrix κ κ ℝ} (hA : A.IsHermitian) :
    A.charpoly.roots = Finset.univ.val.map hA.eigenvalues := by
  refine criticalOrthogonal_charpoly_roots
    (unitary.coe_mul_star_self hA.eigenvectorUnitary)
    (unitary.coe_star_mul_self hA.eigenvectorUnitary) ?_
  simpa using hA.star_mul_self_mul_eq_diagonal

end CornerActualScan
end IsingInAField
