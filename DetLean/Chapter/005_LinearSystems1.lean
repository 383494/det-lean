import DetLean.Chapter.«004_MatrixMultiplication»

/-!
# Linear systems

Two example systems, their matrix form `AX = B`, Cramer's formula in the
adjugate form `X = (det A)⁻¹ adj(A) B`, the `1 × 1` and `2 × 2` cases with the
explicit formulas `x₁ = (b₁a₂₂ - b₂a₁₂)/det` and `x₂ = (a₁₁b₂ - a₂₁b₁)/det`,
Cramer's formula in the minor form `xᵢ = det(A{i,B}) / det(A)`, and a worked
example.
-/

namespace Det

open Matrix

/-! ## 5.1–5.2 Example systems -/

/-- 5.1 Example: for `x₁ + x₂ = 35`, `2x₁ + 4x₂ = 94`, the pair `(23, 12)` is a
non-zero solution, while `(12, 23)` is not. -/
theorem example_chicken_rabbit :
    (1 : ℤ) * 23 + 12 = 35 ∧ 2 * 23 + 4 * 12 = 94 ∧
      (23, 12) ≠ (0, 0) ∧
      ¬ ((1 : ℤ) * 12 + 23 = 35 ∧ 2 * 12 + 4 * 23 = 94) := by
  norm_num

/-- 5.2 Example: for the system `x₁ + 2x₂ + 3x₃ = 0`, `4x₁ + 5x₂ + 6x₃ = 0`,
for every `k` the triple `(k, -2k, k)` is a solution (the zero solution when
`k = 0`). -/
theorem example_homogeneous_three (k : ℤ) :
    (1 : ℤ) * k + 2 * (-2 * k) + 3 * k = 0 ∧ 4 * k + 5 * (-2 * k) + 6 * k = 0 := by
  constructor <;> ring

/-! ## 5.3–5.4 The matrix form of a system -/

/-- 5.3 Example: the system `x₁ + x₂ = 35`, `2x₁ + 4x₂ = 94` is
`A X = B` with `A = [[1,1],[2,4]]` and `B = [35, 94]ᵀ`; the column `C = [23, 12]ᵀ`
is a solution, while `D = [12, 23]ᵀ` is not. -/
theorem example_system_matrix :
    (!![1, 1; 2, 4] : Matrix (Fin 2) (Fin 2) ℤ) * (!![23; 12] : Matrix (Fin 2) (Fin 1) ℤ)
        = (!![35; 94] : Matrix (Fin 2) (Fin 1) ℤ) ∧
      (!![1, 1; 2, 4] : Matrix (Fin 2) (Fin 2) ℤ) * (!![12; 23] : Matrix (Fin 2) (Fin 1) ℤ)
        ≠ (!![35; 94] : Matrix (Fin 2) (Fin 1) ℤ) := by
  decide +kernel

/-- 5.4 Example: the homogeneous system `x₁ + 2x₂ + 3x₃ = 0`,
`4x₁ + 5x₂ + 6x₃ = 0` is `A X = 0` with `A = [[1,2,3],[4,5,6]]`, and
`C = k [1, -2, 1]ᵀ` is a solution for every `k`. -/
theorem example_homogeneous_matrix (k : ℤ) :
    (!![1, 2, 3; 4, 5, 6] : Matrix (Fin 2) (Fin 3) ℤ) * (k • !![1; -2; 1]) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ## 5.5 Cramer's formula, 1 -/

/-- 5.5 Theorem (Cramer's formula, 1): if `det A ≠ 0`, the system `A X = B`
has the unique solution `X = (det A)⁻¹ adj(A) B`, over the rationals. -/
theorem cramer_one (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin 1) ℤ)
    (h : det n A ≠ 0) :
    let Aq : Matrix (Fin n) (Fin n) ℚ := A.map (fun x => (x : ℚ))
    let Bq : Matrix (Fin n) (Fin 1) ℚ := B.map (fun x => (x : ℚ))
    let X : Matrix (Fin n) (Fin 1) ℚ :=
      (((det n A : ℚ))⁻¹ • (adjugate n A).map (fun x => (x : ℚ))) * Bq
    Aq * X = Bq ∧ ∀ Y : Matrix (Fin n) (Fin 1) ℚ, Aq * Y = Bq → Y = X := by
  dsimp only
  set M : Matrix (Fin n) (Fin n) ℚ :=
    ((det n A : ℚ))⁻¹ • (adjugate n A).map (fun x => (x : ℚ)) with hM
  set Aq : Matrix (Fin n) (Fin n) ℚ := A.map (fun x => (x : ℚ)) with hAq
  set Bq : Matrix (Fin n) (Fin 1) ℚ := B.map (fun x => (x : ℚ)) with hBq
  have hMA : M * Aq = 1 := by
    rw [hM, hAq]
    exact (inverse_via_adjugate n A h).1
  have hAM : Aq * M = 1 := by
    rw [hM, hAq]
    exact (inverse_via_adjugate n A h).2
  constructor
  · show Aq * (M * Bq) = Bq
    rw [← Matrix.mul_assoc, hAM, Matrix.one_mul]
  · intro Y hY
    have h2 : Y = M * Bq := by
      conv_lhs => rw [← Matrix.one_mul Y, ← hMA]
      rw [Matrix.mul_assoc, hY]
    rw [h2]

/-! ## 5.6–5.7 The `1 × 1` and `2 × 2` cases -/

/-- 5.6 Example: the one-variable equation `a x = b` with `a ≠ 0` is the
`1 × 1` case of Cramer's formula: `det [a] = a`, `adj [a] = [1]`, and the
solution is `x = b / a`. -/
theorem example_cramer_one (a b : ℤ) (ha : a ≠ 0) :
    let A : Matrix (Fin 1) (Fin 1) ℤ := !![a]
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![b]
    det 1 A = a ∧
      ((((det 1 A : ℚ))⁻¹ • (adjugate 1 A).map (fun x => (x : ℚ))) * B.map (fun x => (x : ℚ))
        = !![(b : ℚ) / a]) ∧
      (a : ℚ) * ((b : ℚ) / a) = b := by
  dsimp only
  have hdet : det 1 (!![a] : Matrix (Fin 1) (Fin 1) ℤ) = a := detRec_one _
  have hadj : adjugate 1 (!![a] : Matrix (Fin 1) (Fin 1) ℤ) = !![1] := by
    ext i j
    fin_cases i
    fin_cases j
    rw [adjugate_entry]
    show (-1 : ℤ) ^ (0 + 0) * det 0 (minor (!![a] : Matrix (Fin 1) (Fin 1) ℤ) 0 0) = 1
    rfl
  refine ⟨hdet, ?_, ?_⟩
  · rw [hdet, hadj]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply]
    field_simp
  · field_simp

/-- 5.7 Example: applying Cramer's formula to the `2 × 2` system with
`A = [[1,1],[2,4]]` and `B = [35, 94]ᵀ` (whose determinant is `2`) gives
`X = [23, 12]ᵀ`. -/
theorem example_cramer_two :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 2, 4]
    let B : Matrix (Fin 2) (Fin 1) ℤ := !![35; 94]
    det 2 A = 2 ∧
      ((((det 2 A : ℚ))⁻¹ • (adjugate 2 A).map (fun x => (x : ℚ))) * B.map (fun x => (x : ℚ))
        = !![23; 12]) := by
  dsimp only
  constructor
  · exact detRec_two _
  · have hadj : adjugate 2 (!![1, 1; 2, 4] : Matrix (Fin 2) (Fin 2) ℤ) = !![4, -1; -2, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        rw [adjugate_entry] <;>
        simp only [minor, det, Fin.isValue, Fin.val_zero, pow_zero, one_mul, Nat.reduceSub,
          Nat.reduceAdd, Fin.succAbove_right_inj] <;>
        (try rw [detRec_one]) <;> rfl
    have hdet : det 2 (!![1, 1; 2, 4] : Matrix (Fin 2) (Fin 2) ℤ) = 2 := detRec_two _
    rw [hdet, hadj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;> norm_num

/-! ## 5.8–5.10 Cramer's formula, 2 -/

/-- 5.8 Theorem (Cramer's formula, 2): if `det A ≠ 0` and `X` solves
`A X = B`, then `xᵢ = det(A{i,B}) / det(A)` for every `i`, where `A{i,B}` is
`A` with column `i` replaced by `B`. -/
theorem cramer_two (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin 1) ℤ)
    (h : det n A ≠ 0) (X : Matrix (Fin n) (Fin 1) ℚ)
    (hX : A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ))) (i : Fin n) :
    X i 0 = (det n (A.updateCol i (fun r => B r 0)) : ℚ) / (det n A : ℚ) := by
  set Aq : Matrix (Fin n) (Fin n) ℚ := A.map (fun x => (x : ℚ)) with hAq
  set Bq : Matrix (Fin n) (Fin 1) ℚ := B.map (fun x => (x : ℚ)) with hBq
  set M : Matrix (Fin n) (Fin n) ℚ :=
    ((det n A : ℚ))⁻¹ • (adjugate n A).map (fun x => (x : ℚ)) with hM
  have hX' : Aq * X = Bq := hX
  have hMA : M * Aq = 1 := by
    rw [hM, hAq]
    exact (inverse_via_adjugate n A h).1
  have hXM : X = M * Bq := by
    conv_lhs => rw [← Matrix.one_mul X, ← hMA]
    rw [Matrix.mul_assoc, hX']
  rw [hXM, hM, hBq]
  have hcramer : Matrix.adjugate A *ᵥ (fun j => B j 0)
      = fun i => (A.updateCol i (fun r => B r 0)).det := by
    rw [← Matrix.cramer_eq_adjugate_mulVec]
    funext i
    exact (Matrix.cramer_apply A (fun j => B j 0) i).symm
  have hcramer' : (adjugate n A) *ᵥ (fun j => B j 0)
      = fun i => (A.updateCol i (fun r => B r 0)).det := hcramer
  have hmul : ∀ i : Fin n,
      ((((det n A : ℚ))⁻¹ • (adjugate n A).map (fun x => (x : ℚ))) * B.map (fun x => (x : ℚ))) i 0
      = ((det n A : ℚ))⁻¹ * ((adjugate n A *ᵥ fun j => B j 0) i : ℚ) := by
    intro i
    simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.mulVec, dotProduct, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hmul, hcramer']
  simp only
  have hd : (det n A : ℚ) ≠ 0 := by exact_mod_cast h
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  show ((A.updateCol i (fun r => B r 0)).det : ℚ)
      = ((detRec n (A.updateCol i (fun r => B r 0)) : ℤ) : ℚ)
  rw [det_eq_mathlib]

/-- 5.9 Example: the `2 × 2` case of Cramer's formula written out: for
`a₁₁x₁ + a₁₂x₂ = b₁`, `a₂₁x₁ + a₂₂x₂ = b₂` with `a₁₁a₂₂ - a₂₁a₁₂ ≠ 0`,
`x₁ = (b₁a₂₂ - b₂a₁₂)/(a₁₁a₂₂ - a₂₁a₁₂)` and
`x₂ = (a₁₁b₂ - a₂₁b₁)/(a₁₁a₂₂ - a₂₁a₁₂)`. -/
theorem example_cramer_two_explicit (a11 a12 a21 a22 b1 b2 x1 x2 : ℚ)
    (h : a11 * a22 - a21 * a12 ≠ 0)
    (h1 : a11 * x1 + a12 * x2 = b1) (h2 : a21 * x1 + a22 * x2 = b2) :
    x1 = (b1 * a22 - b2 * a12) / (a11 * a22 - a21 * a12) ∧
      x2 = (a11 * b2 - a21 * b1) / (a11 * a22 - a21 * a12) := by
  constructor
  · field_simp
    linear_combination a22 * h1 - a12 * h2
  · field_simp
    linear_combination a11 * h2 - a21 * h1

/-- 5.10 Example: solving `x₁ + x₂ = 35`, `2x₁ + 4x₂ = 94` by the `2 × 2`
formula gives `x₁ = 23`, `x₂ = 12`, which indeed satisfy the system. -/
theorem example_cramer_two_worked :
    (35 * 4 - 94 * 1 : ℚ) / (1 * 4 - 2 * 1) = 23 ∧
      (1 * 94 - 2 * 35 : ℚ) / (1 * 4 - 2 * 1) = 12 ∧
      (1 : ℚ) * 23 + 12 = 35 ∧ 2 * 23 + 4 * 12 = 94 := by
  norm_num

end Det
