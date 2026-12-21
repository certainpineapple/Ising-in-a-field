import IsingInAField.CriticalPeriodicPauli

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private def jwTensor {L : ℕ} (M : Fin L → Matrix Bool Bool ℂ) : Matrix (Bits L) (Bits L) ℂ :=
  Matrix.of fun a b => ∏ i, M i (a i) (b i)

private theorem jwTensor_mul {L : ℕ} (A B : Fin L → Matrix Bool Bool ℂ) :
    jwTensor A * jwTensor B = jwTensor (fun j => A j * B j) := by
  classical
  ext a b
  simp only [jwTensor,Matrix.mul_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i (s : Bool) => A i (a i) s * B i s (b i))).symm

private theorem jwTensor_one (L : ℕ) :
    jwTensor (fun _ : Fin L => (1 : Matrix Bool Bool ℂ)) = 1 := by
  classical
  ext a b
  by_cases h : a = b
  · subst b
    simp [jwTensor,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (fun eq => h (funext eq))
    simp only [jwTensor,Matrix.of_apply,Matrix.one_apply,if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem jwTensor_neg_at {L : ℕ} (A B : Fin L → Matrix Bool Bool ℂ) (j : Fin L)
    (hj : A j = -B j) (hrest : ∀ i, i ≠ j → A i = B i) :
    jwTensor A = -jwTensor B := by
  ext a b
  simp only [jwTensor,Matrix.of_apply,Matrix.neg_apply]
  rw [← Finset.mul_prod_erase _ (fun i => A i (a i) (b i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => B i (a i) (b i)) (Finset.mem_univ j),
      hj,Matrix.neg_apply,neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [hrest i (Finset.mem_erase.mp hi).1]

private noncomputable def jwZ : Matrix Bool Bool ℂ :=
  diagonal (fun s => (chainSpin s : ℂ))

private def jwXY (isY : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then 0 else if isY then
    (if b then -Complex.I else Complex.I) else 1

private theorem jwZ_sq : jwZ * jwZ = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [jwZ,chainSpin,Matrix.mul_apply,Fintype.sum_bool,Matrix.one_apply]

private theorem jwXY_sq (b : Bool) : jwXY b * jwXY b = 1 := by
  ext a c
  cases a <;> cases b <;> cases c <;>
    simp [jwXY,Matrix.mul_apply,Fintype.sum_bool,Matrix.one_apply,Complex.I_mul_I]

private theorem jwXY_Z_swap (b : Bool) : jwXY b * jwZ = -(jwZ * jwXY b) := by
  ext a c
  cases a <;> cases b <;> cases c <;>
    simp [jwZ,jwXY,chainSpin,Matrix.mul_apply,Fintype.sum_bool]

private theorem jwXY_swap {a b : Bool} (h : a ≠ b) :
    jwXY a * jwXY b = -(jwXY b * jwXY a) := by
  ext s t
  cases a <;> cases b <;> cases s <;> cases t <;>
    simp_all [jwXY,Matrix.mul_apply,Fintype.sum_bool]

private noncomputable def jwFactors {L : ℕ} (j : Fin L) (isY : Bool) (i : Fin L) :
    Matrix Bool Bool ℂ :=
  if i < j then jwZ else if i = j then jwXY isY else 1

/-- Jordan–Wigner Majoranas for the E23 local rotation. The Boolean
flavor distinguishes a (false) from b (true). -/
noncomputable def criticalMajorana {L : ℕ} (p : Fin L × Bool) :
    Matrix (Bits L) (Bits L) ℂ := jwTensor (jwFactors p.1 p.2)

theorem criticalMajorana_sq {L : ℕ} (p : Fin L × Bool) :
    criticalMajorana p * criticalMajorana p = 1 := by
  rw [criticalMajorana,jwTensor_mul,← jwTensor_one L]
  apply congrArg jwTensor
  funext i
  unfold jwFactors
  split_ifs <;> simp [jwZ_sq,jwXY_sq]

private theorem criticalMajorana_swap_lt {L : ℕ} {j k : Fin L} (h : j < k) (a b : Bool) :
    criticalMajorana (j,a) * criticalMajorana (k,b) =
      -(criticalMajorana (k,b) * criticalMajorana (j,a)) := by
  simp only [criticalMajorana,jwTensor_mul]
  apply jwTensor_neg_at _ _ j
  · simp [jwFactors,h, jwXY_Z_swap]
  · intro i hi
    by_cases hij : i < j
    · simp [jwFactors,hij,lt_trans hij h]
    · simp [jwFactors,hij,hi]

/-- Distinct Pauli strings anticommute, including the two flavors on one site. -/
theorem criticalMajorana_swap {L : ℕ} {p q : Fin L × Bool} (h : p ≠ q) :
    criticalMajorana p * criticalMajorana q = -(criticalMajorana q * criticalMajorana p) := by
  obtain ⟨j,a⟩ := p
  obtain ⟨k,b⟩ := q
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact criticalMajorana_swap_lt hjk a b
  · subst k
    have hab : a ≠ b := fun eq => h (by simp [eq])
    simp only [criticalMajorana,jwTensor_mul]
    apply jwTensor_neg_at _ _ j
    · simpa [jwFactors] using jwXY_swap hab
    · intro i hi
      simp [jwFactors,hi]
  · rw [criticalMajorana_swap_lt hjk b a,neg_neg]

theorem criticalMajorana_anticommutator {L : ℕ} (p q : Fin L × Bool) :
    criticalMajorana p * criticalMajorana q + criticalMajorana q * criticalMajorana p =
      if p = q then 2 • (1 : Matrix (Bits L) (Bits L) ℂ) else 0 := by
  by_cases h : p = q
  · subst q
    rw [if_pos rfl,criticalMajorana_sq,two_nsmul]
  · rw [criticalMajorana_swap h,neg_add_cancel,if_neg h]

private theorem jwTensor_smul_at {L : ℕ} (A B : Fin L → Matrix Bool Bool ℂ) (j : Fin L)
    (c : ℂ) (hj : A j = c • B j) (hrest : ∀ i, i ≠ j → A i = B i) :
    jwTensor A = c • jwTensor B := by
  ext a b
  simp only [jwTensor,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← Finset.mul_prod_erase _ (fun i => A i (a i) (b i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => B i (a i) (b i)) (Finset.mem_univ j),
      hj,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  rw [hrest i (Finset.mem_erase.mp hi).1]

private theorem jwXY_mul {L : ℕ} (j : Fin L) :
    (criticalXSite j).map Complex.ofRealHom =
      jwTensor (fun i => if i = j then jwXY false else 1) := by
  ext a b
  simp only [criticalXSite,Matrix.map_apply,cornerBitTensor,Matrix.of_apply,jwTensor,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = j
  · simp [hi,criticalPauliX,jwXY]
  · by_cases h : a i = b i <;> simp [hi,h,Matrix.one_apply]

/-- The first a generator has an empty Jordan–Wigner string. -/
theorem criticalMajorana_eq_XZero (n : ℕ) :
    criticalMajorana ((0 : Fin (n+1)),false) =
      (criticalXSite (0 : Fin (n+1))).map Complex.ofRealHom := by
  rw [jwXY_mul,criticalMajorana]
  apply congrArg jwTensor
  funext i
  simp only [jwFactors,not_lt_of_ge (Fin.zero_le i),if_false]
private theorem jwZ_site {L : ℕ} (j : Fin L) :
    (criticalZSite j).map Complex.ofRealHom =
      jwTensor (fun i => if i = j then jwZ else 1) := by
  ext a b
  simp only [criticalZSite,Matrix.map_apply,Matrix.diagonal_apply,jwTensor,Matrix.of_apply]
  by_cases h : a = b
  · subst b
    rw [if_pos rfl]
    symm
    refine Finset.prod_eq_single j ?_ ?_ |>.trans ?_
    · intro i _ hij
      simp [hij,Matrix.one_apply]
    · simp
    · simp [jwZ]
  · obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (fun eq => h (funext eq))
    rw [if_neg h,map_zero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hij : i = j
    · subst i
      simp [hi,jwZ,Matrix.diagonal_apply]
    · simp [hij,hi,Matrix.one_apply]

private theorem jwX_Y : jwXY false * jwXY true = Complex.I • jwZ := by
  ext a b
  cases a <;> cases b <;>
    simp [jwXY,jwZ,chainSpin,Matrix.mul_apply,Fintype.sum_bool,smul_eq_mul]

private theorem jwY_Z : jwXY true * jwZ = Complex.I • jwXY false := by
  ext a b
  cases a <;> cases b <;>
    simp [jwXY,jwZ,chainSpin,Matrix.mul_apply,Fintype.sum_bool,smul_eq_mul]

private theorem jwZ_Y : jwZ * jwXY true = -Complex.I • jwXY false := by
  calc
    _ = -(jwXY true * jwZ) := by rw [jwXY_Z_swap,neg_neg]
    _ = _ := by rw [jwY_Z,neg_smul]

private theorem jw_smul_cancel_I {ι : Type*} (M : Matrix ι ι ℂ) :
    -Complex.I • (Complex.I • M) = M := by
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

/-- The individual transverse field equals the product of its two Majoranas. -/
theorem criticalMajorana_eq_ZSite {L : ℕ} (j : Fin L) :
    -Complex.I • (criticalMajorana (j,false) * criticalMajorana (j,true)) =
      (criticalZSite j).map Complex.ofRealHom := by
  rw [jwZ_site]
  simp only [criticalMajorana,jwTensor_mul]
  rw [jwTensor_smul_at _ _ j Complex.I]
  · exact jw_smul_cancel_I _
  · simpa [jwFactors] using jwX_Y
  · intro i hi
    by_cases hij : i < j <;> simp [jwFactors,hij,hi,jwZ_sq]

/-- Exact interior-bond Jordan–Wigner relation, with zero-based neighboring sites. -/
theorem criticalMajorana_eq_XX_interior {L : ℕ} (j k : Fin L) (h : j.val + 1 = k.val) :
    -Complex.I • (criticalMajorana (j,true) * criticalMajorana (k,false)) =
      (criticalXSite j).map Complex.ofRealHom * (criticalXSite k).map Complex.ofRealHom := by
  have hjk : j < k := by change j.val < k.val; omega
  have hjne : j ≠ k := ne_of_lt hjk
  simp only [criticalMajorana,jwXY_mul,jwTensor_mul]
  rw [jwTensor_smul_at _ _ j Complex.I]
  · exact jw_smul_cancel_I _
  · simpa [jwFactors,hjk,hjne] using jwY_Z
  · intro i hi
    by_cases hik : i = k
    · subst i
      simp [jwFactors,not_lt_of_ge hjk.le,hi,Ne.symm hjne]
    · by_cases hij : i < j
      · simp [jwFactors,hij,lt_trans hij hjk,hi,hik,jwZ_sq]
      · have hik' : ¬ i < k := by
          change ¬ i.val < k.val
          have hhij : ¬ i.val < j.val := hij
          have hne : i.val ≠ j.val := fun eq => hi (Fin.ext eq)
          omega
        simp [jwFactors,hij,hik',hi,hik]

/-- The spin parity on the rotated periodic row. -/
noncomputable def criticalSpinParity (L : ℕ) : Matrix (Bits L) (Bits L) ℂ :=
  jwTensor (fun _ => jwZ)

theorem criticalSpinParity_sq (L : ℕ) :
    criticalSpinParity L * criticalSpinParity L = 1 := by
  simp [criticalSpinParity,jwTensor_mul,jwZ_sq,jwTensor_one]

/-- A single Majorana reverses spin parity. Products of two Majoranas
therefore preserve the parity sectors. -/
theorem criticalSpinParity_majorana_anticommutes {L : ℕ} (p : Fin L × Bool) :
    criticalSpinParity L * criticalMajorana p = -(criticalMajorana p * criticalSpinParity L) := by
  simp only [criticalSpinParity,criticalMajorana,jwTensor_mul]
  apply jwTensor_neg_at _ _ p.1
  · simp only [jwFactors,lt_irrefl,if_false,if_true,if_pos rfl]
    rw [jwXY_Z_swap,neg_neg]
  · intro i hi
    by_cases h : i < p.1 <;> simp [jwFactors,h,hi]
/-- The periodic bond includes global parity in the Jordan–Wigner basis. -/
theorem criticalMajorana_eq_XX_boundary (n : ℕ) :
    Complex.I • (criticalSpinParity (n+2) *
      (criticalMajorana (Fin.last (n+1),true) * criticalMajorana (0,false))) =
      (criticalXSite (Fin.last (n+1))).map Complex.ofRealHom *
        (criticalXSite (0 : Fin (n+2))).map Complex.ofRealHom := by
  have hzero : (0 : Fin (n+2)) < Fin.last (n+1) := by
    change 0 < n+1
    omega
  have hne := ne_of_lt hzero
  simp only [criticalSpinParity,criticalMajorana,jwXY_mul,jwTensor_mul]
  rw [jwTensor_smul_at _ _ (Fin.last (n+1)) (-Complex.I)]
  · rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  · simpa [jwFactors,ne_comm,not_lt_of_ge hzero.le,hne] using jwZ_Y
  · intro i hi
    have hil : i < Fin.last (n+1) := lt_of_le_of_ne (Fin.le_last i) hi
    by_cases hi0 : i = 0
    · subst i
      simp [jwFactors,hzero,jwZ_sq,← Matrix.mul_assoc]
    · simp [jwFactors,hil,hi,hi0,jwZ_sq,not_lt_of_ge (Fin.zero_le i)]
end CornerActualScan
end IsingInAField
