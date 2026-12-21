import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Bitwise

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace IsingInAField

private def rowMasks (w : ℕ) := List.range (2^w)

def windingRowWeight (w y : ℕ) := (List.range w).countP y.testBit

def windingRowDist (w x y : ℕ) := windingRowWeight w (x ^^^ y)

def windingRowRotate (w y : ℕ) := ((y <<< 1) % (2^w)) + (y >>> (w-1))

/-- The integer row weight in the width-three/six pressure obstruction. -/
def windingObstructionRow (w x y : ℕ) : ℕ :=
  31 ^ windingRowWeight w y * 2 ^ (7*w - windingRowDist w x y - windingRowDist w y (windingRowRotate w y) - 5*windingRowWeight w y)

private def columns : ℕ → List (List ℕ) → List (List ℕ)
  | 0, _ => []
  | n+1, rows => (rows.map (fun row => row.headD 0)) :: columns n (rows.map List.tail)

private def dot (x y : List ℕ) : ℕ := (List.zipWith (· * ·) x y).sum

private def rowSquare (w : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  let cols := columns (2^w) rows
  rows.map (fun row => cols.map (dot row))

private def rowPower (w : ℕ) : List (List ℕ) :=
  let rows := (rowMasks w).map (fun x => (rowMasks w).map (windingObstructionRow w x))
  rowSquare w (rowSquare w (rowSquare w rows))

/-- The positive integer traces of the cyclic row matrix to powers eight and sixteen. -/
def windingObstructionTraces (w : ℕ) : ℕ × ℕ :=
  let rows := rowPower w
  ((List.zipWith (fun x row => row[x]!) (rowMasks w) rows).sum,
    (List.zipWith dot rows (columns (2^w) rows)).sum)

private theorem zip_ofFn {α β γ : Type*} {n : ℕ}
    (f : α → β → γ) (a : Fin n → α) (b : Fin n → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  apply List.ext_getElem
  · simp
  · intros
    simp [List.getElem_zipWith]

private theorem columns_eq_range (n : ℕ) (rows : List (List ℕ)) :
    columns n rows = (List.range n).map (fun i => rows.map (fun row => row[i]!)) := by
  induction n generalizing rows with
  | zero => rfl
  | succ n ih =>
    rw [columns, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def]
    congr 1
    · apply List.map_congr_left
      intro row _
      cases row <;> rfl
    · apply List.map_congr_left
      intro i _
      apply List.map_congr_left
      intro row _
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_tail, Nat.succ_eq_add_one]

private def matRows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : List (List ℕ) :=
  List.ofFn (fun x => List.ofFn (M x))

private theorem columns_matRows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    columns n (matRows M) = matRows M.transpose := by
  rw [columns_eq_range, ← List.map_coe_finRange]
  simp only [List.map_map, Function.comp_def, ← List.ofFn_eq_map, matRows, List.map_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp [Function.comp_def, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem, i.isLt]

private theorem rowSquare_matRows (w : ℕ) (M : Matrix (Fin (2^w)) (Fin (2^w)) ℕ) :
    rowSquare w (matRows M) = matRows (M * M) := by
  unfold rowSquare
  rw [columns_matRows]
  simp [matRows, List.map_ofFn, Function.comp_def, dot, zip_ofFn, List.sum_ofFn]
  rfl

/-- The integer row matrix of the specified periodic spin model. -/
def windingObstructionMatrix (w : ℕ) : Matrix (Fin (2^w)) (Fin (2^w)) ℕ :=
  Matrix.of (fun x y => windingObstructionRow w x y)

private theorem matRows_obstruction (w : ℕ) :
    (rowMasks w).map (fun x => (rowMasks w).map (windingObstructionRow w x)) =
      matRows (windingObstructionMatrix w) := by
  simp only [rowMasks, ← List.map_coe_finRange, List.map_map, Function.comp_def,
    ← List.ofFn_eq_map]
  simp [List.map_ofFn, matRows, Function.comp_def, windingObstructionMatrix]
  rfl

theorem windingObstructionTraces_eq_trace (w : ℕ) :
    windingObstructionTraces w =
      (Matrix.trace ((windingObstructionMatrix w)^8),
        Matrix.trace ((windingObstructionMatrix w)^16)) := by
  unfold windingObstructionTraces rowPower
  simp only []
  rw [matRows_obstruction, rowSquare_matRows, rowSquare_matRows, rowSquare_matRows,
    columns_matRows]
  generalize windingObstructionMatrix w = M
  let U := M*M*(M*M)*(M*M*(M*M))
  change ((List.zipWith (fun x row => row[x]!) (rowMasks w) (matRows U)).sum,
    (List.zipWith dot (matRows U) (matRows U.transpose)).sum) = _
  have h8 : U = M^8 := by
    simp only [U, ← pow_two, ← pow_mul]
    rfl
  have h16 : U*U = M^16 := by rw [← pow_two, h8, ← pow_mul]
  rw [← h8, ← h16]
  unfold matRows
  rw [rowMasks, ← List.map_coe_finRange, ← List.ofFn_eq_map, zip_ofFn, zip_ofFn]
  simp [Matrix.trace, List.sum_ofFn, dot, zip_ofFn, Matrix.mul_apply,
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem, Fin.isLt]

theorem windingObstruction_traces_three :
    windingObstructionTraces 3 =
      (10374861084329588964787695647767303548418328327356416,
       104746954618241814594166656174569120529542537339524030992147297529803118397388505665538295840987085275136) := by
  decide +kernel

end IsingInAField
