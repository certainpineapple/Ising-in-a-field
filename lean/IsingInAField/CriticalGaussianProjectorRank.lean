import IsingInAField.CriticalGaussianEigenprojector
import Mathlib.LinearAlgebra.Trace

open Matrix

namespace IsingInAField
namespace CornerActualScan

private theorem critical_matrix_projector_trace_eq_finrank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P*P = P) :
    trace P = (Module.finrank ℂ (LinearMap.range P.toLin') : ℂ) := by
  let f := P.toLin'
  have h : IsIdempotentElem f := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul,hP]
  have hProj : LinearMap.IsProj (LinearMap.range f) f := by
    constructor
    · intro x
      exact LinearMap.mem_range_self f x
    · rintro y ⟨x,rfl⟩
      exact DFunLike.congr_fun h x
  have ht := LinearMap.IsProj.trace hProj
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)] at ht
  have hm : LinearMap.toMatrix (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) f = P := by
    ext i j
    simp [LinearMap.toMatrix_apply,f,Matrix.toLin'_apply,Pi.basisFun_apply]
  rw [hm] at ht
  exact ht

/-- Every exact Gaussian sign projector has a one-dimensional range. -/
theorem criticalGaussianJointProjector_finrank (n : ℕ) (anti : Bool) (s : Bits (n+2)) :
    Module.finrank ℂ (LinearMap.range (criticalGaussianJointProjector n anti s).toLin') = 1 := by
  have h := critical_matrix_projector_trace_eq_finrank _
    (criticalGaussianJointProjector_idempotent n anti s)
  rw [criticalGaussianJointProjector_trace,← Nat.cast_one] at h
  exact_mod_cast h.symm

end CornerActualScan
end IsingInAField
