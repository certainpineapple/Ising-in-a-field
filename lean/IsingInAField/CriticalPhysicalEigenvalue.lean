import IsingInAField.CriticalPhysicalSignedSpectrum

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalPhysicalSignedValue (L : ℕ) (anti : Bool) (s : Bits L) : ℝ :=
  (Real.exp (-criticalSquareCoupling) / Real.cosh criticalSquareCoupling)^L *
    Real.exp (criticalSignedEnergy L anti s)

abbrev CriticalPhysicalSign (L : ℕ) :=
  { p : Bool × Bits L // (criticalSignAssignmentParity p.2 : ℂ) = criticalMomentumParity p.1 }

private theorem criticalParityProjector_sum_compl (L : ℕ) :
    criticalParityProjector L false + criticalParityProjector L true = 1 := by
  simp only [criticalParityProjector,criticalMomentumParity,if_true,Bool.false_eq_true,if_false,
    one_smul,neg_one_smul,← smul_add]
  have h : (1+-criticalSpinParity L)+(1+criticalSpinParity L) = (2 : ℂ) •
      (1 : Matrix (Bits L) (Bits L) ℂ) := by rw [two_smul]; abel
  rw [h,smul_smul,inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul]

private theorem criticalPhysicalJoint_sum (n : ℕ) :
    (∑ b : Bool, ∑ s ∈ Finset.univ.filter (fun s : Bits (n+2) =>
      (criticalSignAssignmentParity s : ℂ) = criticalMomentumParity b),
      criticalGaussianJointProjector n b s) = 1 := by
  classical
  rw [Fintype.sum_bool,← criticalParityProjector_eq_gaussian_sum,←
    criticalParityProjector_eq_gaussian_sum]
  simpa only [add_comm (criticalParityProjector (n+2) false)] using
    criticalParityProjector_sum_compl (n+2)
private theorem criticalPeriodicRotatedTransfer_mul_eigenprojector (n : ℕ) (anti : Bool)
    (s : Bits (n+2)) (hs : (criticalSignAssignmentParity s : ℂ) = criticalMomentumParity anti) :
    Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2)) *
        criticalGaussianJointProjector n anti s =
      (criticalPhysicalSignedValue (n+2) anti s : ℂ) • criticalGaussianJointProjector n anti s := by
  have h := congrArg Matrix.conjTranspose (criticalPeriodicRotatedTransfer_eigenprojector n anti s hs)
  have hP : (criticalGaussianJointProjector n anti s).conjTranspose =
      criticalGaussianJointProjector n anti s := criticalGaussianJointProjector_isHermitian n anti s
  have hTT : (criticalPeriodicRotatedTransfer (n+2)).transpose =
      criticalPeriodicRotatedTransfer (n+2) := by
    unfold criticalPeriodicRotatedTransfer
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    congr 1
    have hp := criticalPeriodicTransfer_posDef (n+2) (Real.exp (-2*criticalSquareCoupling))
      (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith [criticalSquareCoupling_pos]))
    have hs : (criticalPeriodicTransfer (n+2) (Real.exp (-2*criticalSquareCoupling))).transpose =
        criticalPeriodicTransfer (n+2) (Real.exp (-2*criticalSquareCoupling)) := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq
    rw [hs]
  have hT : (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2))).conjTranspose =
      Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2)) := by
    ext a b
    simpa [Matrix.conjTranspose_apply,Complex.star_def] using
      congrArg Complex.ofReal (congrFun (congrFun hTT a) b)
  simpa only [Matrix.conjTranspose_mul,hT,hP,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,criticalPhysicalSignedValue] using h

private theorem critical_sum_mulVec {ι α : Type*} [Fintype α]
    (S : Finset ι) (P : ι → Matrix α α ℂ) (v : α → ℂ) :
    (∑ p ∈ S, P p).mulVec v = ∑ p ∈ S, (P p).mulVec v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi,Matrix.add_mulVec,ih,Finset.sum_insert hi]

private theorem criticalPhysical_joint_mulVec_ne (n : ℕ) {z : ℂ}
    (v : Bits (n+2) → ℂ)
    (hv : (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2))).mulVec v = z • v)
    (p : CriticalPhysicalSign (n+2)) (hp : (criticalPhysicalSignedValue (n+2) p.val.1 p.val.2 : ℂ) ≠ z) :
    (criticalGaussianJointProjector n p.val.1 p.val.2).mulVec v = 0 := by
  let P := criticalGaussianJointProjector n p.val.1 p.val.2
  let T := Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2))
  let x : ℂ := criticalPhysicalSignedValue (n+2) p.val.1 p.val.2
  have h := criticalPeriodicRotatedTransfer_eigenprojector n p.val.1 p.val.2 p.property
  change P*T = x • P at h
  have hl : (x-z) • (P.mulVec v) = 0 := by
    rw [sub_smul,← Matrix.smul_mulVec_assoc,← h,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,sub_self]
  exact (smul_eq_zero.mp hl).resolve_left (sub_ne_zero.mpr hp)

/-- Each physical eigenvalue is attained by an admissible sign assignment
in the actual periodic transfer after its real orthogonal basis change. -/
theorem criticalPhysical_eigenvalue_iff (n : ℕ) (z : ℂ) :
    (∃ v : Bits (n+2) → ℂ, v ≠ 0 ∧
      (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2))).mulVec v = z • v) ↔
    ∃ p : CriticalPhysicalSign (n+2),
      (criticalPhysicalSignedValue (n+2) p.val.1 p.val.2 : ℂ) = z := by
  classical
  constructor
  · rintro ⟨v,hv₀,hv⟩
    by_contra! hn
    have h := congrArg (fun A : Matrix (Bits (n+2)) (Bits (n+2)) ℂ => A.mulVec v)
      (criticalPhysicalJoint_sum n)
    simp only [critical_sum_mulVec,Matrix.one_mulVec] at h
    have hh (b : Bool) : (∑ s ∈ Finset.univ.filter (fun s : Bits (n+2) =>
          (criticalSignAssignmentParity s : ℂ) = criticalMomentumParity b),
          (criticalGaussianJointProjector n b s).mulVec v) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      let p : CriticalPhysicalSign (n+2) := ⟨(b,s),(Finset.mem_filter.mp hs).2⟩
      exact criticalPhysical_joint_mulVec_ne n v hv p (hn p)
    simp only [hh,Finset.sum_const_zero] at h
    exact hv₀ h.symm
  · rintro ⟨p,rfl⟩
    let P := criticalGaussianJointProjector n p.val.1 p.val.2
    have hP : P ≠ 0 := by
      intro hp
      have ht : trace P = 1 := criticalGaussianJointProjector_trace n p.val.1 p.val.2
      rw [hp,Matrix.trace_zero] at ht
      exact zero_ne_one ht
    have hx : ∃ i, P.mulVec (Pi.single i (1 : ℂ)) ≠ 0 := by
      by_contra hn
      push_neg at hn
      apply hP
      ext a b
      have he := congrFun (hn b) a
      simpa [Matrix.mulVec_single] using he
    obtain ⟨i,hi⟩ := hx
    refine ⟨_,hi,?_⟩
    rw [Matrix.mulVec_mulVec]
    have h := criticalPeriodicRotatedTransfer_mul_eigenprojector n p.val.1 p.val.2 p.property
    change _ * P = (criticalPhysicalSignedValue (n+2) p.val.1 p.val.2 : ℂ) • P at h
    rw [h,Matrix.smul_mulVec_assoc]

/-- When exactly one allowed sign configuration gives an eigenvalue,
its Gaussian joint projection is the corresponding eigenspace projection. -/
theorem criticalPhysical_eigenprojector_unique (n : ℕ) (p : CriticalPhysicalSign (n+2))
    (hp : ∀ q, (criticalPhysicalSignedValue (n+2) q.val.1 q.val.2 : ℂ) =
      criticalPhysicalSignedValue (n+2) p.val.1 p.val.2 → q = p)
    (v : Bits (n+2) → ℂ) :
    (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2))).mulVec v =
        (criticalPhysicalSignedValue (n+2) p.val.1 p.val.2 : ℂ) • v ↔
      (criticalGaussianJointProjector n p.val.1 p.val.2).mulVec v = v := by
  classical
  constructor
  · intro hv
    have h := congrArg (fun A : Matrix (Bits (n+2)) (Bits (n+2)) ℂ => A.mulVec v)
      (criticalPhysicalJoint_sum n)
    simp only [critical_sum_mulVec,Matrix.one_mulVec] at h
    rw [Finset.sum_eq_single p.val.1] at h
    · rw [Finset.sum_eq_single p.val.2] at h
      · exact h
      · intro s hs hne
        let q : CriticalPhysicalSign (n+2) := ⟨(p.val.1,s),(Finset.mem_filter.mp hs).2⟩
        exact criticalPhysical_joint_mulVec_ne n v hv q
          (fun he => hne (congrArg (fun x : CriticalPhysicalSign (n+2) => x.val.2) (hp q he)))
      · intro hn
        exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.property⟩))
    · intro b _ hne
      apply Finset.sum_eq_zero
      intro s hs
      let q : CriticalPhysicalSign (n+2) := ⟨(b,s),(Finset.mem_filter.mp hs).2⟩
      exact criticalPhysical_joint_mulVec_ne n v hv q
        (fun he => hne (congrArg (fun x : CriticalPhysicalSign (n+2) => x.val.1) (hp q he)))
    · simp
  · intro hv
    have h := criticalPeriodicRotatedTransfer_mul_eigenprojector n p.val.1 p.val.2 p.property
    calc
      _ = (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2))).mulVec
          ((criticalGaussianJointProjector n p.val.1 p.val.2).mulVec v) := by rw [hv]
      _ = _ := by
        rw [Matrix.mulVec_mulVec]
        change (_ * criticalGaussianJointProjector n p.val.1 p.val.2).mulVec v = _
        rw [h,Matrix.smul_mulVec_assoc,hv]

end CornerActualScan
end IsingInAField
