import Mathlib

/-!
# Matrices, minors, cofactors and the adjugate

Skeleton of the matrix layer: integer matrices, the `(i|j)`-minor and cofactor,
the classical adjugate, and the basic transpose/determinant identities.
-/

namespace Det

open Matrix

/-! ## Matrices over integers -/

/-- Integer matrices of shape `m × n`. -/
abbrev Mat (m n : Type*) := Matrix m n ℤ

/-! ## Submatrix -/

section Submatrix

variable {n : ℕ}

/-- The `(i|j)`-minor: delete row `i` and column `j`. -/
def minor (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ :=
  match n with
  | 0 => Fin.elim0 i
  | k + 1 => (A.submatrix (Fin.succAbove i) (Fin.succAbove j) : Matrix (Fin k) (Fin k) ℤ)

/-- The `(i,j)`-cofactor: signed determinant of the `(i|j)`-minor. -/
def cofactor (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℤ :=
  (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * (minor A i j).det

end Submatrix

/-! ## Classical adjugate -/

section Adjugate

/-- The classical adjugate (transpose of the cofactor matrix). -/
def adjugate (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  A.adjugate

/-- `A` times its adjugate is `det A` times the identity. -/
theorem adjugate_mul (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    A * adjugate n A = A.det • 1 := by
  exact Matrix.mul_adjugate A

/-- The adjugate times `A` is `det A` times the identity. -/
theorem mul_adjugate (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    adjugate n A * A = A.det • 1 := by
  exact Matrix.adjugate_mul A

/-- The determinant of the adjugate: `det(adj A) = (det A)^(n-1)`. -/
theorem det_adjugate (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    (adjugate n A).det = A.det ^ (n - 1) := by
  simpa [adjugate] using Matrix.det_adjugate A

end Adjugate

/-! ## Transpose and operations -/

section Transpose

variable {m n p : Type*}

/-- Transposition is an involution. -/
theorem transpose_transpose (A : Matrix m n ℤ) : Aᵀᵀ = A := by
  exact Matrix.transpose_transpose A

/-- Transposition is additive. -/
theorem transpose_add (A B : Matrix m n ℤ) : (A + B)ᵀ = Aᵀ + Bᵀ := by
  exact Matrix.transpose_add A B

/-- Transposition reverses products. -/
theorem transpose_mul [Fintype n] (A : Matrix m n ℤ) (B : Matrix n p ℤ) :
    (A * B)ᵀ = Bᵀ * Aᵀ := by
  exact Matrix.transpose_mul A B

end Transpose

section Determinant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant is invariant under transposition. -/
theorem det_transpose (A : Matrix n n ℤ) : Aᵀ.det = A.det := by
  exact Matrix.det_transpose A

/-- The determinant is multiplicative. -/
theorem det_mul (A B : Matrix n n ℤ) : (A * B).det = A.det * B.det := by
  exact Matrix.det_mul A B

/-- The determinant of the identity matrix is `1`. -/
theorem det_one : (1 : Matrix n n ℤ).det = 1 := by
  exact Matrix.det_one

/-- Scaling a matrix scales its determinant by the `n`-th power of the scalar. -/
theorem det_smul (c : ℤ) (A : Matrix n n ℤ) :
    (c • A).det = c ^ Fintype.card n * A.det := by
  exact Matrix.det_smul A c

end Determinant

end Det
