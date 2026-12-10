import DetLean.Prelude
import Mathlib

/-!
# Determinants

Two definitions of the determinant of an integer matrix: the zig-zag
(Leibniz) sum over permutations, and the recursive expansion along the
first column. Both are shown to agree with each other and with Mathlib's
`Matrix.det`.
-/

namespace Det

open Matrix

/-- The zig-zag (Leibniz) determinant, as a function of the entries. -/
def detZigzag (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) * ∏ i : Fin n, A (σ i) i

/-- The matrix obtained from `A` by deleting row `i` and column `0`. -/
def minorOf {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℤ :=
  A.submatrix (fun k => i.succAbove k) (fun k => k.succ)

/-- The recursive determinant, expanding along the first column. -/
def detRec : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) * A i 0 * detRec n (minorOf A i)

theorem det_eq_mathlib (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    detRec n A = A.det := by
  induction n with
  | zero => exact det_fin_zero (A := A).symm
  | succ n ih =>
    rw [detRec, det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih]
    congr 1

theorem det_eq_zigzag (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    detRec n A = detZigzag n A := by
  rw [det_eq_mathlib, Matrix.det_apply']
  rfl

theorem detZigzag_eq_mathlib (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    detZigzag n A = A.det := by
  rw [← det_eq_zigzag, det_eq_mathlib]

theorem detRec_zero (A : Matrix (Fin 0) (Fin 0) ℤ) : detRec 0 A = 1 := by
  rfl

theorem detRec_one (A : Matrix (Fin 1) (Fin 1) ℤ) : detRec 1 A = A 0 0 := by
  simp [detRec, minorOf]

theorem detRec_two (A : Matrix (Fin 2) (Fin 2) ℤ) :
    detRec 2 A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  simp [detRec, minorOf, Fin.sum_univ_two]
  ring

end Det
