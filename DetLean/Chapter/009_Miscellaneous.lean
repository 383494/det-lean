import DetLean.Chapter.«008_BinetCauchy»

/-!
# Miscellaneous results

The scaling rule `det (k A) = k ^ n det A`, the recursive expansion of the
determinant along the first column, the block-matrix notation
`[[A, C], [B, D]]`, and the determinant of an upper block-triangular matrix.
-/

namespace Det

open Matrix

/-! ## 9.1 Scaling the determinant -/

/-- 9.1 Example: for an `n`-level matrix `A` and a number `k`,
`det (k A) = k ^ n det A`. -/
theorem example_det_smul (n : ℕ) (k : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    det n (k • A) = k ^ n * det n A := by
  change detRec n (k • A) = k ^ n * detRec n A
  rw [det_eq_mathlib, det_eq_mathlib, Matrix.det_smul]
  simp

/-! ## 9.2 The recursive definition of the determinant -/

/-- 9.2 Definition (determinant), restated: `det A = [A]_{1,1}` for a
`1`-level matrix, and for `n ≥ 2`,
`det A = ∑ᵢ (-1)^{i+1} [A]_{i,1} det A(i|1)`. -/
theorem det_recursive :
    (∀ A : Matrix (Fin 1) (Fin 1) ℤ, det 1 A = A 0 0) ∧
      (∀ (m : ℕ) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ),
        det (m + 2) A =
          ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) * A i 0 * det (m + 1) (minorOf A i)) := by
  refine ⟨fun A => detRec_one A, fun m A => ?_⟩
  rfl

/-! ## 9.3 Block-matrix notation -/

/-- 9.3 Definition: for `A` of size `m × s`, `B` of size `n × s`, `C` of size
`m × t` and `D` of size `n × t`, the notation `[[A, C], [B, D]]` denotes the
`(m + n) × (s + t)` matrix assembled from the four blocks. -/
def blockMatrix {m n s t : ℕ} (A : Matrix (Fin m) (Fin s) ℤ) (B : Matrix (Fin n) (Fin s) ℤ)
    (C : Matrix (Fin m) (Fin t) ℤ) (D : Matrix (Fin n) (Fin t) ℤ) :
    Matrix (Fin (m + n)) (Fin (s + t)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A C B D)

/-! ## 9.4 Determinant of an upper block-triangular matrix -/

/-- 9.4 Example: for `n`-level `A`, `t`-level `D`, an `n × t` matrix `C` and
the `t × n` zero matrix in the lower-left corner,
`det [[A, C], [0, D]] = det A det D`. -/
theorem example_det_blockMatrix (n t : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (C : Matrix (Fin n) (Fin t) ℤ) (D : Matrix (Fin t) (Fin t) ℤ) :
    det (n + t) (blockMatrix A (0 : Matrix (Fin t) (Fin n) ℤ) C D) = det n A * det t D := by
  change detRec (n + t) (blockMatrix A (0 : Matrix (Fin t) (Fin n) ℤ) C D)
    = detRec n A * detRec t D
  rw [det_eq_mathlib, det_eq_mathlib, det_eq_mathlib]
  unfold blockMatrix
  rw [det_reindex_self, det_fromBlocks_zero₂₁]

end Det
