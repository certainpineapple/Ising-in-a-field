import IsingInAField.CriticalAlternatingTrialSchmidtBound
import IsingInAField.CriticalSchmidtOverlapExponent

open Filter Matrix
open scoped Topology ComplexOrder BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Put both inequalities of revised E23 L248 on the actual least-multiple
width schedule, using a normalized physical leading vector at each width. -/
theorem criticalManuscript_overlap_upper_eventually
    {m : ℕ} (hm : 0<m) {b α : ℝ} (hb : 12<b) (hα : 1<α)
    (w : (n : ℕ) → Bits (m*n+m*n) → ℂ)
    (hw : ∀ᶠ n : ℕ in atTop,
      dotProduct (star (w n)) (w n)=1 ∧
      (criticalComplexPhysicalTransfer (m*n+m*n)).mulVec (w n) =
        (criticalPeriodicTopEigenvalue (m*n+m*n) criticalSquareCoupling
          criticalSquareCoupling_pos : ℂ) • w n) :
    let arc (D : ℕ) := ⌈(D : ℝ)^b/(2*(m : ℝ))⌉₊
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ D : ℕ in atTop,
      ∀ [NeZero D] (A : Bool → Matrix (Fin D) (Fin D) ℂ),
        criticalTrialE_singularNorm A=1 →
        let n := arc D
        let v := criticalSiteProductTrial (criticalPhysicalAlternatingTensors (L:=m*n+m*n) A)
        Complex.normSq (dotProduct (star (w n)) v) ≤
          (D : ℝ)^(2-(m : ℝ)*(α-1)*(b*((1+1/α)/12)-2)/α+ε D) := by
  dsimp only
  let arc (D : ℕ) := ⌈(D : ℝ)^b/(2*(m : ℝ))⌉₊
  let L (n : ℕ) := m*n+m*n
  let w' (n : ℕ) := (physicalRotationComplex (L n))ᴴ.mulVec (w n)
  let S (D : ℕ) := criticalPhysicalCutRenyi
    (criticalEqualArcOldOrder m (arc D)).symm (w' (arc D)) α
  have hL (n : ℕ) : n ≤ L n := by
    have h := Nat.mul_le_mul_right n (show 1 ≤ m by omega)
    simp only [Nat.one_mul] at h
    exact h.trans (Nat.le_add_right _ _)
  have ht : Tendsto (fun n : ℕ => L n - 2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.sub_le_sub_right (hL n) 2)
      (tendsto_sub_atTop_nat 2)
  have hw' : ∀ᶠ n in atTop, (∑ j, star (w' n j)*w' n j = 1) ∧
      (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (L n))).mulVec (w' n) =
        (criticalPhysicalGridValue (L n) true : ℂ) • w' n := by
    filter_upwards [hw,ht.eventually criticalPeriodicTopEigenvalue_eq_grid_eventually,
      eventually_ge_atTop (2 : ℕ)] with n h hn hn2
    have he : L n - 2 + 2 = L n := Nat.sub_add_cancel (hn2.trans (hL n))
    change criticalPeriodicTopEigenvalue (L n-2+2) criticalSquareCoupling criticalSquareCoupling_pos =
      criticalPhysicalGridValue (L n-2+2) true at hn
    rw [he] at hn
    let R := physicalRotationComplex (L n)
    have hR : Rᴴ*R=1 := physicalRotation_isUnitary _
    have hR' : R*Rᴴ=1 := Matrix.mul_eq_one_comm.mp hR
    have hRU : (Rᴴ)ᴴ*Rᴴ=1 := by rwa [Matrix.conjTranspose_conjTranspose]
    constructor
    · exact (criticalUnitary_dot_preserve Rᴴ hRU (w n) (w n)).trans h.1
    · have hh := h.2
      change (criticalComplexPhysicalTransfer (L n)).mulVec (w n) =
        (criticalPeriodicTopEigenvalue (L n) criticalSquareCoupling criticalSquareCoupling_pos : ℂ) • w n at hh
      rw [hn] at hh
      rw [physicalRotation_similar]
      change ((Rᴴ * criticalComplexPhysicalTransfer (L n) * R).mulVec (Rᴴ.mulVec (w n))) = _
      rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_assoc,hR',mul_one,
        ← Matrix.mulVec_mulVec,hh,Matrix.mulVec_smul]
  have hS := criticalSelectedArc_renyi_scale hm hb hα w' hw'
  obtain ⟨ε,hε,hEq⟩ := criticalSchmidt_exponent_asymptotic S m b α hS
  refine ⟨ε,hε,?_⟩
  have ha := criticalSelectedArcLen_tendsto hm hb
  filter_upwards [hEq,ha.eventually hw,ha.eventually (eventually_ge_atTop (1 : ℕ))]
      with D hEq hwD hd
  intro hInst A hA
  have h := criticalAlternatingTrial_equalArc_overlap_le hm
    (show 0<arc D by exact hd) A hA (w (arc D)) hwD.1 hα
  exact h.trans_eq hEq

end CornerActualScan
end IsingInAField
