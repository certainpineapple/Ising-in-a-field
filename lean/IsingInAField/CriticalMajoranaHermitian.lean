import IsingInAField.CriticalJordanWignerHamiltonian
import IsingInAField.CriticalMajoranaTrace

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_complex_map_isHermitian {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (A.map Complex.ofRealHom).IsHermitian := by
  ext i j
  have h := congrFun (congrFun hA i) j
  simpa [Matrix.conjTranspose_apply,Matrix.transpose_apply,Matrix.map_apply,Complex.star_def] using
    congrArg Complex.ofReal h

private theorem criticalZSite_isSymm {L : ℕ} (j : Fin L) :
    (criticalZSite j).IsSymm := Matrix.diagonal_transpose _

private theorem criticalXSite_isSymm {L : ℕ} (j : Fin L) :
    (criticalXSite j).IsSymm := by
  have hx : criticalPauliX.transpose = criticalPauliX := by
    ext a b
    simp [criticalPauliX,Matrix.transpose_apply,eq_comm]
  unfold Matrix.IsSymm criticalXSite
  rw [cornerBitTensor_transpose]
  apply congrArg cornerBitTensor
  funext i
  split_ifs <;> simp [hx]

private theorem criticalXSite_commute {L : ℕ} (j k : Fin L) :
    Commute (criticalXSite j) (criticalXSite k) := by
  change criticalXSite j * criticalXSite k = criticalXSite k * criticalXSite j
  simp only [criticalXSite,cornerBitTensor_mul]
  apply congrArg cornerBitTensor
  funext i
  split_ifs <;> simp

private theorem criticalXX_isHermitian {L : ℕ} (j k : Fin L) :
    ((criticalXSite j).map Complex.ofRealHom * (criticalXSite k).map Complex.ofRealHom).IsHermitian := by
  change (Complex.ofRealHom.mapMatrix (criticalXSite j) *
    Complex.ofRealHom.mapMatrix (criticalXSite k)).IsHermitian
  rw [← map_mul]
  apply critical_complex_map_isHermitian
  change (criticalXSite j * criticalXSite k).transpose = criticalXSite j * criticalXSite k
  rw [Matrix.transpose_mul,criticalXSite_isSymm j,criticalXSite_isSymm k]
  exact (criticalXSite_commute j k).eq.symm

private theorem critical_I_smul_cancel {ι : Type*} (A : Matrix ι ι ℂ) :
    Complex.I • (-Complex.I • A) = A := by
  rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

private theorem hermitian_of_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hA₂ : A*A = 1)
    (hAB : B*A = -(A*B)) (hC : (-Complex.I • (A*B)).IsHermitian) :
    B.IsHermitian := by
  let C := -Complex.I • (A*B)
  have hright : A*(A*B) = B := by rw [← Matrix.mul_assoc,hA₂,one_mul]
  have hleft : (A*B)*A = -B := by
    rw [Matrix.mul_assoc,hAB,Matrix.mul_neg,hright]
  have hCA : C*A = -(A*C) := by
    simp only [C,Matrix.smul_mul,Matrix.mul_smul,hleft,hright,smul_neg]
  have hB : B = Complex.I • (A*C) := by
    unfold C
    rw [Matrix.mul_smul,hright,critical_I_smul_cancel]
  change C.conjTranspose = C at hC
  change A.conjTranspose = A at hA
  change B.conjTranspose = B
  calc
    _ = (Complex.I • (A*C)).conjTranspose := congrArg Matrix.conjTranspose hB
    _ = Complex.I • (A*C) := by
      rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,hA,hC,hCA,
        Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]
    _ = B := hB.symm

private theorem criticalMajorana_a_hermitian (n : ℕ) (j : Fin (n+1)) :
    (criticalMajorana (j,false)).IsHermitian := by
  have hb (j : Fin (n+1)) (h : (criticalMajorana (j,false)).IsHermitian) :
      (criticalMajorana (j,true)).IsHermitian := by
    apply hermitian_of_bilinear _ _ h (criticalMajorana_sq _) (criticalMajorana_swap (by simp))
    rw [criticalMajorana_eq_ZSite]
    exact critical_complex_map_isHermitian (criticalZSite_isSymm j)
  have ha (i : ℕ) (hi : i < n+1) : (criticalMajorana ((⟨i,hi⟩ : Fin (n+1)),false)).IsHermitian := by
    induction i with
    | zero =>
      change (criticalMajorana ((0 : Fin (n+1)),false)).IsHermitian
      rw [criticalMajorana_eq_XZero]
      exact critical_complex_map_isHermitian (criticalXSite_isSymm _)
    | succ i ih =>
      let j : Fin (n+1) := ⟨i,by omega⟩
      let k : Fin (n+1) := ⟨i+1,hi⟩
      change (criticalMajorana (k,false)).IsHermitian
      apply hermitian_of_bilinear _ _ (hb j (ih j.isLt)) (criticalMajorana_sq _)
        (criticalMajorana_swap (by simp))
      rw [criticalMajorana_eq_XX_interior j k rfl]
      exact criticalXX_isHermitian j k
  exact ha j.val j.isLt

theorem criticalMajorana_isHermitian (n : ℕ) (p : Fin (n+1) × Bool) :
    (criticalMajorana p).IsHermitian := by
  obtain ⟨j,b⟩ := p
  cases b
  · exact criticalMajorana_a_hermitian n j
  · apply hermitian_of_bilinear _ _ (criticalMajorana_a_hermitian n j) (criticalMajorana_sq _)
      (criticalMajorana_swap (by simp))
    rw [criticalMajorana_eq_ZSite]
    exact critical_complex_map_isHermitian (criticalZSite_isSymm j)

theorem criticalMajoranaHamiltonian_isHermitian (n : ℕ)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    (criticalMajoranaHamiltonian (M.map Complex.ofRealHom)).IsHermitian := by
  let C (j k : Fin (n+1)) :=
    -Complex.I • (criticalMajorana (j,false) * criticalMajorana (k,true))
  have hC (j k : Fin (n+1)) : (C j k).conjTranspose = C j k := by
    have ha : (criticalMajorana (j,false)).conjTranspose = criticalMajorana (j,false) :=
      criticalMajorana_isHermitian n (j,false)
    have hb : (criticalMajorana (k,true)).conjTranspose = criticalMajorana (k,true) :=
      criticalMajorana_isHermitian n (k,true)
    unfold C
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,ha,hb,
      criticalMajorana_swap (p := (k,true)) (q := (j,false)) (by simp),
      star_neg,Complex.star_def,Complex.conj_I,neg_neg,smul_neg,neg_smul]
  have hM : criticalMajoranaHamiltonian (M.map Complex.ofRealHom) =
      ∑ j, ∑ k, (M j k : ℂ) • C j k := by
    unfold criticalMajoranaHamiltonian C
    simp only [Matrix.map_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    exact smul_comm (-Complex.I) (M j k : ℂ) _
  change (criticalMajoranaHamiltonian (M.map Complex.ofRealHom)).conjTranspose = _
  simp_rw [hM,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,hC,Complex.star_def,Complex.conj_ofReal]

theorem criticalMajoranaHamiltonian_trace {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) :
    trace (criticalMajoranaHamiltonian M) = 0 := by
  have h (j k : Fin L) : trace (criticalMajorana (j,false) * criticalMajorana (k,true)) = 0 := by
    simpa [criticalMajoranaMonomial] using criticalMajoranaMonomial_trace_zero
      [(j,false),(k,true)] (by simp) (by simp)
  unfold criticalMajoranaHamiltonian
  simp [Matrix.trace_smul,Matrix.trace_sum,h]

end CornerActualScan
end IsingInAField
