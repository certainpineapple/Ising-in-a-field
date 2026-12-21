import IsingInAField.CriticalFoldingEndGram
import IsingInAField.CriticalFoldingHorizontalReflection
import IsingInAField.CriticalFoldingRayleigh

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- The two horizontal legs are grouped as one row index, and the two
physical words are grouped as one column index. -/
noncomputable def criticalFoldingEndFeature {m : ℕ} (q : ℝ) :
    Matrix (Bool×Bool) (Bits m×Bits m) ℂ :=
  Matrix.of fun h a => (criticalFoldingWordSlice q a.1 a.2 h.1 h.2 : ℂ)

/-- Canonical reshuffling of the endpoint horizontal Gram kernel. -/
noncomputable def criticalFoldingEndKernel {H X : Type*} [Fintype H]
    (F : Matrix H (X×X) ℂ) : Matrix (X×X) (X×X) ℂ :=
  Matrix.of fun ac bd => (Fᴴ*F) (ac.1,bd.1) (ac.2,bd.2)

theorem criticalFolding_end_mass_eq_pairing {H X J : Type*} [Fintype H] [Fintype X] [Fintype J]
    (F : Matrix H (X×X) ℂ) (U : Matrix X J ℂ) :
    let P := criticalFoldingEndPair U
    let Z (x : X×X) := (U*Uᴴ) x.1 x.2
    (∑ h, ∑ j, Complex.normSq ((F*P) h j)) =
      (dotProduct (star Z) ((criticalFoldingEndKernel F).mulVec Z)).re := by
  dsimp only
  rw [criticalFolding_end_trace_identity]
  congr 1
  let G := U*Uᴴ
  let K := Fᴴ*F
  let P := criticalFoldingEndPair U
  have hG : G.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose U).isHermitian
  have hg (i j : X) : G j i = star (G i j) := by
    exact (congrArg (fun M : Matrix X X ℂ => M j i) hG).symm
  let f (a b c d : X) := K (a,b) (c,d) * (G c a * star (G d b))
  have hl : Matrix.trace (K*(P*Pᴴ)) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
    simp only [Matrix.trace,Matrix.diag_apply]
    change (∑ p : X×X, ∑ q : X×X, K p q * (P*Pᴴ) q p) = _
    rw [Fintype.sum_prod_type (fun p : X×X => ∑ q : X×X, K p q * (P*Pᴴ) q p)]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type (fun q : X×X => K (a,b) q * (P*Pᴴ) q (a,b))]
    simp only [f,P,G,criticalFoldingEndPair_gram]
  rw [hl]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  unfold dotProduct Matrix.mulVec
  change (∑ a, ∑ c, ∑ b, ∑ d, f a b c d) =
    ∑ ac : X×X, star (G ac.1 ac.2) * ∑ bd : X×X, K (ac.1,bd.1) (ac.2,bd.2) * G bd.1 bd.2
  rw [Fintype.sum_prod_type (fun ac : X×X => star (G ac.1 ac.2) *
    ∑ bd : X×X, K (ac.1,bd.1) (ac.2,bd.2) * G bd.1 bd.2)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type (fun bd : X×X => K (a,bd.1) (c,bd.2) * G bd.1 bd.2)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  unfold f
  rw [hg a c,hg b d,star_star]
  ring

/-- The reshuffled horizontal Gram kernel equals the true periodic transfer
on the doubled word, after reversal of the second word. -/
theorem criticalFolding_end_kernel_physical {m : ℕ} (hm : 0<m)
    (q : ℝ) (hq : q^2≤1) (a b c d : Bits m) :
    criticalFoldingEndKernel (criticalFoldingEndFeature (m:=m) q) (a,c) (b,d) =
      (criticalPeriodicTransfer (m+m) q (Fin.append a (fun i => c i.rev))
        (Fin.append b (fun i => d i.rev)) : ℂ) := by
  rw [criticalFolding_reflected_row_entry hm q hq]
  simp only [criticalFoldingEndKernel,criticalFoldingEndFeature,Matrix.of_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_ofReal,
    Matrix.trace,Matrix.diag_apply,Matrix.transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [Fintype.sum_prod_type (fun x : Bool×Bool =>
    (criticalFoldingWordSlice q a b x.1 x.2 : ℂ) *
    (criticalFoldingWordSlice q c d x.1 x.2 : ℂ))]

end CornerActualScan
end IsingInAField
