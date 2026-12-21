import IsingInAField.CornerUniformGrades
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Real.Sqrt

open Matrix Filter Asymptotics
open scoped BigOperators Topology

namespace IsingInAField
namespace CornerActualScan

private theorem eval_isBigO_pow_of_X_pow_dvd {p : Polynomial ℝ} {k : ℕ}
    (h : Polynomial.X^k ∣ p) : (fun x : ℝ => p.eval x) =O[𝓝 0] fun x => x^k := by
  obtain ⟨g,rfl⟩ := h
  have hg := (Polynomial.continuousAt (p := g) (a := (0 : ℝ))).tendsto.isBigO_one ℝ
  have hp := isBigO_refl (fun x : ℝ => x^k) (𝓝 0)
  simpa only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,mul_one] using hp.mul hg

/-- The manuscript's real corner matrix at activity x and boundary
bond q, with the real triangular factor V and its tensor power. -/
noncomputable def cornerRealGradedMatrix (N : ℕ) (q x : ℝ) :
    Matrix (Bits (N+1)) (Bits (N+1)) ℝ :=
  (cornerUniformGradedMatrix N q (Real.sqrt (1-q^2))).map (Polynomial.evalRingHom x)

private theorem cornerRealGradedMatrix_exterior_eval {N : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (q x : ℝ) (S T : ScanFamily (N+1) n) :
    cornerExteriorMatrix (n := n) (cornerRealGradedMatrix N q x) S T =
      (cornerExteriorMatrix (n := n)
        (cornerUniformGradedMatrix N q (Real.sqrt (1-q^2))) S T).eval x := by
  change (((cornerUniformGradedMatrix N q (Real.sqrt (1-q^2))).submatrix
    S.embedding T.embedding).map (Polynomial.evalRingHom x)).det = _
  exact ((Polynomial.evalRingHom x).map_det _).symm

open Classical in
/-- The exact polynomial grading implies the paper's real asymptotic,
entry by entry, at zero activity. -/
theorem cornerRealGradedMatrix_exterior_grade_isBigO {N : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (q : ℝ) (hq : 0 < q) (hq₁ : q < 1)
    (S T : ScanFamily (N+1) n) :
    let E := cornerFiniteMinimumWeight (Fintype.card n) (N+1)
    let c : ℝ := if S = T ∧ IsMinimumCornerFamily (N+1)
        (cornerFamilyOfBits S.embedding) then ∏ s : n, cornerLeadingWeight q (S.embedding s) else 0
    (fun x : ℝ => cornerExteriorMatrix (n := n) (cornerRealGradedMatrix N q x) S T - c*x^E)
      =O[𝓝 0] fun x => x^(E+1) := by
  classical
  dsimp only
  have hq2 : 0 ≤ 1-q^2 := by nlinarith
  have hr := Real.sq_sqrt hq2
  have h := cornerUniformGradedMatrix_exterior_grade q (Real.sqrt (1-q^2)) hq.ne' hr S T
  simpa only [Polynomial.eval_sub,Polynomial.eval_monomial,cornerRealGradedMatrix_exterior_eval] using
    eval_isBigO_pow_of_X_pow_dvd h

end CornerActualScan
end IsingInAField
