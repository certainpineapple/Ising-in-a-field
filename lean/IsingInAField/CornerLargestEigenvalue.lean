import IsingInAField.CornerExteriorSpectrum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

open Matrix
open scoped BigOperators

namespace IsingInAField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The maximum of the values on a nonempty finite type. -/
noncomputable def finiteRealMaximum (f : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

omit [DecidableEq ι] in
theorem le_finiteRealMaximum (f : ι → ℝ) (i : ι) : f i ≤ finiteRealMaximum f :=
  Finset.le_sup' f (Finset.mem_univ i)

omit [DecidableEq ι] in
theorem finiteRealMaximum_le (f : ι → ℝ) {a : ℝ} (h : ∀ i, f i ≤ a) :
    finiteRealMaximum f ≤ a :=
  Finset.sup'_le _ _ (fun i _ => h i)

/-- For an orthogonally diagonalized real matrix, the largest eigenvalue
is close to the largest entry of a nearby diagonal matrix. This estimate
uses only the entrywise maximum bound and serves also for exterior powers. -/
theorem finiteRealMaximum_diag_bound (A Q : Matrix ι ι ℝ) (eigen d : ι → ℝ)
    (hQ₁ : Qᵀ * Q = 1) (hQ₂ : Q * Qᵀ = 1)
    (hA : A = Q * diagonal eigen * Qᵀ)
    (ε : ℝ) (hε : 0 ≤ ε) (hclose : ∀ i j, |A i j - diagonal d i j| ≤ ε) :
    |finiteRealMaximum eigen - finiteRealMaximum d| ≤ Fintype.card ι * ε := by
  classical
  have hrow (i : ι) : (∑ j : ι, (Q i j)^2) = 1 := by
    have he := congrArg (fun M : Matrix ι ι ℝ => M i i) hQ₂
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using he
  have hcol (j : ι) : (∑ i : ι, (Q i j)^2) = 1 := by
    have he := congrArg (fun M : Matrix ι ι ℝ => M j j) hQ₁
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using he
  have hConvex (i : ι) : A i i ≤ finiteRealMaximum eigen := by
    calc
      A i i = ∑ j : ι, (Q i j)^2 * eigen j := by
        rw [hA,Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        ring
      _ ≤ ∑ j : ι, (Q i j)^2 * finiteRealMaximum eigen :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_finiteRealMaximum eigen j) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul,hrow,one_mul]
  have hLower : finiteRealMaximum d ≤ finiteRealMaximum eigen + ε := by
    apply finiteRealMaximum_le
    intro i
    have he := (abs_le.mp (hclose i i)).1
    rw [Matrix.diagonal_apply_eq] at he
    linarith [hConvex i]
  have hEigen : (A - diagonal d) * Q = Q * diagonal eigen - diagonal d * Q := by
    rw [sub_mul,hA,mul_assoc (Q * diagonal eigen) Qᵀ Q,hQ₁,mul_one]
  have hUpper : finiteRealMaximum eigen ≤ finiteRealMaximum d + Fintype.card ι * ε := by
    apply finiteRealMaximum_le
    intro t
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i : ι => |Q i t|) Finset.univ_nonempty
    have hmax (i : ι) : |Q i t| ≤ |Q j t| := hj i (Finset.mem_univ i)
    have hpos : 0 < |Q j t| := by
      apply abs_pos.mpr
      intro hz
      have hall (i : ι) : Q i t = 0 := by
        have hh := hmax i
        rw [hz,abs_zero] at hh
        exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
      have hh := hcol t
      simp [hall] at hh
    have he := congrArg (fun M : Matrix ι ι ℝ => M j t) hEigen
    simp only [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul] at he
    have hsum : (∑ i : ι, (A j i - diagonal d j i) * Q i t) =
        (eigen t - d j)*Q j t := by
      change ((A - diagonal d) * Q) j t = _
      rw [he]
      ring
    have hb : |eigen t - d j| * |Q j t| ≤ (Fintype.card ι : ℝ)*ε * |Q j t| := by
      calc
        _ = |(eigen t - d j)*Q j t| := (abs_mul _ _).symm
        _ = |∑ i : ι, (A j i - diagonal d j i)*Q i t| := by rw [hsum]
        _ ≤ ∑ i : ι, |(A j i - diagonal d j i)*Q i t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, ε * |Q j t| := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul (hclose _ _) (hmax _) (abs_nonneg _) hε
        _ = _ := by simp [nsmul_eq_mul,mul_assoc]
    have hc := (mul_le_mul_right hpos).mp hb
    have hd := le_finiteRealMaximum d j
    linarith [le_abs_self (eigen t-d j)]
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hε' : ε ≤ Fintype.card ι * ε := by nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end IsingInAField
