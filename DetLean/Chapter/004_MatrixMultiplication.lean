import DetLean.Chapter.«003_PropertiesOfDeterminants»

/-!
# Matrix multiplication

The product of two matrices, its basic properties and its action on columns,
multiplicativity of the determinant, the vanishing of the determinant expansion
along another index, the adjugate-sum identity, the adjugate, the identity
`adj(A) A = det A I = A adj(A)`, and the inverse via the adjugate when the
determinant is nonzero.
-/

namespace Det

open Matrix

/-! ## 4.1 The matrix product -/

/-- 4.1 Definition: the product `AB` of an `m × s` matrix `A` and an `s × n`
matrix `B` is the `m × n` matrix with `[AB]_{i,j} = ∑ₖ [A]_{i,k} [B]_{k,j}`. -/
def matMul {m s n : Type} [Fintype s] (A : Matrix m s ℤ) (B : Matrix s n ℤ) :
    Matrix m n ℤ :=
  A * B

/-! ## 4.2–4.3 Examples -/

/-- 4.2 Example: `[[3,2],[10,7]] * [[5,4],[11,9]] = [[37,30],[127,103]]` while
`[[5,4],[11,9]] * [[3,2],[10,7]] = [[55,38],[123,85]]`; even products of
same-size matrices need not commute. -/
theorem example_mul :
    (!![3, 2; 10, 7] : Matrix (Fin 2) (Fin 2) ℤ) * !![5, 4; 11, 9] = !![37, 30; 127, 103] ∧
      (!![5, 4; 11, 9] : Matrix (Fin 2) (Fin 2) ℤ) * !![3, 2; 10, 7]
        = !![55, 38; 123, 85] ∧
      (!![3, 2; 10, 7] : Matrix (Fin 2) (Fin 2) ℤ) * !![5, 4; 11, 9]
        ≠ (!![5, 4; 11, 9] : Matrix (Fin 2) (Fin 2) ℤ) * !![3, 2; 10, 7] := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- 4.3 Example: the nonzero matrices `A = [[0,0],[1,0]]` and `B = [[0,0],[0,1]]`
satisfy `AB = 0`. -/
theorem example_mul_zero :
    (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 0, 1] = 0 ∧
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 ∧
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-! ## 4.4 Properties of the product -/

/-- 4.4 Theorem: matrix multiplication is associative,
`(AB)C = A(BC)`; distributive, `(A+D)B = AB+DB` and `A(B+G) = AB+AG`; the
identity matrices are neutral, `Iₘ A = A = A Iₛ`; and scalars pass through,
`(xA)B = x(AB) = A(xB)`. -/
theorem mul_properties (m s n p : ℕ) (A : Matrix (Fin m) (Fin s) ℤ)
    (B : Matrix (Fin s) (Fin n) ℤ) (C : Matrix (Fin n) (Fin p) ℤ)
    (D : Matrix (Fin m) (Fin s) ℤ) (G : Matrix (Fin s) (Fin n) ℤ) (x : ℤ) :
    (A * B) * C = A * (B * C) ∧
      (A + D) * B = A * B + D * B ∧
      A * (B + G) = A * B + A * G ∧
      identityMatrix m * A = A ∧ A * identityMatrix s = A ∧
      (x • A) * B = x • (A * B) ∧ A * (x • B) = x • (A * B) := by
  have hI : ∀ (n : ℕ), identityMatrix n = (1 : Matrix (Fin n) (Fin n) ℤ) := by
    intro n
    ext i j
    simp only [identityMatrix, delta, Matrix.one_apply, Fin.ext_iff]
  refine ⟨Matrix.mul_assoc A B C, Matrix.add_mul A D B, Matrix.mul_add A B G, ?_, ?_,
    Matrix.smul_mul x A B, Matrix.mul_smul A x B⟩
  · rw [hI m, Matrix.one_mul]
  · rw [hI s, Matrix.mul_one]

/-! ## 4.5–4.6 The product on columns -/

/-- 4.5 Theorem: if `A = [a₁, …, aₙ]`, then `BA = [Ba₁, …, Baₙ]`. -/
theorem mul_fromColumns (m s n : ℕ) (B : Matrix (Fin s) (Fin m) ℤ)
    (cs : Fin n → Matrix (Fin m) (Fin 1) ℤ) :
    B * fromColumns m n cs = fromColumns s n (fun j => B * cs j) := by
  ext i j
  simp [Matrix.mul_apply, fromColumns]

/-- 4.6 Theorem: if `A = [a₁, …, aₙ]` and `X` is `n × 1`, then
`AX = [X]_{1,1} a₁ + ⋯ + [X]_{n,1} aₙ`. -/
theorem mul_fromColumns_vec (m n : ℕ) (cs : Fin n → Matrix (Fin m) (Fin 1) ℤ)
    (X : Matrix (Fin n) (Fin 1) ℤ) :
    fromColumns m n cs * X = ∑ j : Fin n, X j 0 • cs j := by
  ext i j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  rw [Matrix.mul_apply]
  simp only [fromColumns]
  rw [show (∑ j : Fin n, X j 0 • cs j) i = ∑ j : Fin n, (X j 0 • cs j) i from Finset.sum_apply ..]
  rw [show (∑ j : Fin n, (X j 0 • cs j) i) 0 = ∑ j : Fin n, (X j 0 • cs j) i 0 from Finset.sum_apply ..]
  apply Finset.sum_congr rfl
  intro k _
  show cs k i 0 * X k 0 = X k 0 * cs k i 0
  rw [mul_comm]

/-! ## 4.7–4.8 Multiplicativity of the determinant -/

/-- 4.7 Theorem: for `n`-level matrices `A`, `B`, `det(BA) = det(B) det(A)`. -/
theorem det_mul_det (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    det n (B * A) = det n B * det n A := by
  show detRec n (B * A) = detRec n B * detRec n A
  rw [det_eq_mathlib, det_eq_mathlib, det_eq_mathlib, Matrix.det_mul]

/-- 4.8 Example: checking `det(BA) = det(B) det(A)` numerically on two
`2`-level matrices. -/
theorem example_det_mul :
    det 2 ((!![5, 4; 11, 9] : Matrix (Fin 2) (Fin 2) ℤ) * !![3, 2; 10, 7])
      = det 2 (!![5, 4; 11, 9] : Matrix (Fin 2) (Fin 2) ℤ) *
        det 2 (!![3, 2; 10, 7] : Matrix (Fin 2) (Fin 2) ℤ) :=
  det_mul_det 2 _ _

/-! ## 4.9–4.10 Expansion restated -/

/-- 4.9 Theorem: expansion about any column. For `1 ≤ j ≤ n`,
`det A = ∑ᵢ (-1)^{i+j} [A]_{i,j} det A(i|j)`. -/
theorem columnExpansion (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    det n A = ∑ i : Fin n, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * A i j * det (n - 1) (minor A i j) :=
  det_expansion_any_column n hn A j

/-- 4.10 Theorem: expansion about any row. For `1 ≤ i ≤ n`,
`det A = ∑ⱼ (-1)^{i+j} [A]_{i,j} det A(i|j)`. -/
theorem rowExpansion (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    det n A = ∑ j : Fin n, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * A i j * det (n - 1) (minor A i j) :=
  det_expansion_any_row n hn A i

/-! ## 4.11–4.12 Expansion along another index vanishes -/

/-- 4.11 Theorem: if `k ≠ j`, then
`∑ₗ (-1)^{ℓ+k} [A]_{ℓ,j} det A(ℓ|k) = 0`; similarly,
`∑ₛ (-1)^{k+s} [A]_{i,s} det A(k|s) = 0` when `i ≠ k`. -/
theorem expansion_other_index (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (i j k : Fin n) :
    (k ≠ j → (∑ l : Fin n, (-1 : ℤ) ^ ((l : ℕ) + (k : ℕ)) * A l j * det (n - 1) (minor A l k))
      = 0) ∧
      (i ≠ k → (∑ s : Fin n, (-1 : ℤ) ^ ((k : ℕ) + (s : ℕ)) * A i s * det (n - 1) (minor A k s))
        = 0) := by
  constructor
  · intro hkj
    cases n with
    | zero => exact Fin.elim0 k
    | succ n' =>
      have hcol : (∑ l : Fin (n' + 1), (-1 : ℤ) ^ ((l : ℕ) + (k : ℕ)) * A l j *
          det (n' + 1 - 1) (minor A l k))
          = det (n' + 1) (A.updateCol k (fun r => A r j)) := by
        rw [det_expansion_any_column (n' + 1) (by omega) (A.updateCol k (fun r => A r j)) k]
        apply Finset.sum_congr rfl
        intro l _
        rw [Matrix.updateCol_self]
        have hminor : minor (A.updateCol k (fun r => A r j)) l k = minor A l k := by
          ext a b
          simp only [minor, dif_pos (show n' + 1 ≠ 0 by omega), Matrix.submatrix_apply]
          exact Matrix.updateCol_ne (Fin.succAbove_ne k b)
        rw [hminor]
      rw [hcol]
      apply det_alternating_columns (n' + 1) _ k j hkj
      intro r
      rw [Matrix.updateCol_self, Matrix.updateCol_ne (Ne.symm hkj)]
  · intro hik
    cases n with
    | zero => exact Fin.elim0 k
    | succ n' =>
      have hrow : (∑ s : Fin (n' + 1), (-1 : ℤ) ^ ((k : ℕ) + (s : ℕ)) * A i s *
          det (n' + 1 - 1) (minor A k s))
          = det (n' + 1) (A.updateRow k (fun c => A i c)) := by
        rw [det_expansion_any_row (n' + 1) (by omega) (A.updateRow k (fun c => A i c)) k]
        apply Finset.sum_congr rfl
        intro s _
        rw [Matrix.updateRow_self]
        have hminor : minor (A.updateRow k (fun c => A i c)) k s = minor A k s := by
          ext a b
          simp only [minor, dif_pos (show n' + 1 ≠ 0 by omega), Matrix.submatrix_apply]
          rw [Matrix.updateRow_ne (Fin.succAbove_ne k a)]
        rw [hminor]
      rw [hrow]
      apply det_alternating_rows (n' + 1) _ k i (Ne.symm hik)
      intro c
      rw [Matrix.updateRow_self]
      rw [Matrix.updateRow_ne hik]

/-- 4.12 Example: for `A = [[1,4,8],[2,6,5],[3,9,7]]`,
`-3[A]_{1,j} + 44[A]_{2,j} - 28[A]_{3,j} = 0` for `j = 2, 3`. -/
theorem example_other_index :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 4, 8; 2, 6, 5; 3, 9, 7]
    ∀ j : Fin 3, j ≠ 0 → (-3) * A 0 j + 44 * A 1 j + (-28) * A 2 j = 0 := by
  intro A j hj
  fin_cases j
  · exact absurd rfl hj
  · decide +kernel
  · decide +kernel

/-! ## 4.13–4.14 The adjugate-sum identity and the adjugate -/

/-- 4.13 Theorem: `∑ₗ (-1)^{ℓ+k} det A(ℓ|k) [A]_{ℓ,j} = det A · δ(k,j)`, and
the row analogue
`∑ₛ [A]_{i,s} (-1)^{k+s} det A(k|s) = det A · δ(i,k)`. -/
theorem adjugate_sum (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (i j k : Fin n) :
    (∑ l : Fin n, (-1 : ℤ) ^ ((l : ℕ) + (k : ℕ)) * det (n - 1) (minor A l k) * A l j
        = det n A * delta k j) ∧
      (∑ s : Fin n, A i s * (-1 : ℤ) ^ ((k : ℕ) + (s : ℕ)) * det (n - 1) (minor A k s)
        = det n A * delta i k) := by
  have hswap : ∀ l : Fin n,
      (-1 : ℤ) ^ ((l : ℕ) + (k : ℕ)) * det (n - 1) (minor A l k) * A l j
        = (-1 : ℤ) ^ ((l : ℕ) + (k : ℕ)) * A l j * det (n - 1) (minor A l k) := by
    intro l; ring
  have hswap2 : ∀ s : Fin n,
      A i s * (-1 : ℤ) ^ ((k : ℕ) + (s : ℕ)) * det (n - 1) (minor A k s)
        = (-1 : ℤ) ^ ((k : ℕ) + (s : ℕ)) * A i s * det (n - 1) (minor A k s) := by
    intro s; ring
  simp only [hswap, hswap2]
  constructor
  · by_cases hkj : k = j
    · subst hkj
      rw [columnExpansion n (Fin.pos k) A k]
      simp [delta]
    · have h := (expansion_other_index n A i j k).1 hkj
      rw [h]
      have hne : ¬ (k : ℕ) = j := fun hh => hkj (Fin.ext hh)
      simp [delta, hne]
  · by_cases hik : i = k
    · subst hik
      rw [rowExpansion n (Fin.pos i) A i]
      simp [delta]
    · have h := (expansion_other_index n A i j k).2 hik
      rw [h]
      have hne : ¬ (i : ℕ) = k := fun hh => hik (Fin.ext hh)
      simp [delta, hne]

/-- 4.14 Definition (adjugate, classical adjoint): `[adj(A)]_{i,j}` is
`(-1)^{j+i} det A(j|i)`. -/
theorem adjugate_entry (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    adjugate n A i j = (-1 : ℤ) ^ ((j : ℕ) + (i : ℕ)) * det (n - 1) (minor A j i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n' =>
    rw [adjugate, Matrix.adjugate_fin_succ_eq_det_submatrix]
    congr 2
    show (A.submatrix j.succAbove i.succAbove).det = det n' (A.submatrix j.succAbove i.succAbove)
    exact (det_eq_mathlib n' (A.submatrix j.succAbove i.succAbove)).symm

/-! ## 4.15–4.17 The adjugate and the determinant -/

/-- 4.15 Example: the adjugate of `A = [[1,4,8],[2,6,5],[3,9,7]]`, computed
from nine `2`-level determinants. -/
theorem example_adjugate_entry :
    adjugate 3 (!![1, 4, 8; 2, 6, 5; 3, 9, 7] : Matrix (Fin 3) (Fin 3) ℤ)
      = !![ -3, 44, -28; 1, -17, 11; 0, 3, -2] := by
  decide +kernel

/-- 4.16 Theorem: `adj(A) A = det(A) I = A adj(A)`. -/
theorem adjugate_mul_det (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    adjugate n A * A = det n A • identityMatrix n ∧
      A * adjugate n A = det n A • identityMatrix n := by
  have hI : identityMatrix n = (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    simp only [identityMatrix, delta, Matrix.one_apply, Fin.ext_iff]
  have hdet : det n A = A.det := by
    show detRec n A = A.det
    exact det_eq_mathlib n A
  constructor
  · rw [hI, adjugate, hdet]
    exact Matrix.adjugate_mul A
  · rw [hI, adjugate, hdet]
    exact Matrix.mul_adjugate A

/-- 4.17 Example: for `A = [[1,4,8],[2,6,5],[3,9,7]]`, whose determinant is
`1`, one has `adj(A) A = 1 · I = A adj(A)`. -/
theorem example_adjugate_mul :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 4, 8; 2, 6, 5; 3, 9, 7]
    det 3 A = 1 ∧ adjugate 3 A * A = (1 : ℤ) • identityMatrix 3 ∧
      A * adjugate 3 A = (1 : ℤ) • identityMatrix 3 := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · rw [(adjugate_mul_det 3 A).1]
    decide +kernel
  · rw [(adjugate_mul_det 3 A).2]
    decide +kernel

/-! ## 4.18 The inverse via the adjugate -/

/-- 4.18 Theorem: if `det A ≠ 0`, then `B = (det A)⁻¹ adj(A)` satisfies
`B A = I = A B`. -/
theorem inverse_via_adjugate (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (h : det n A ≠ 0) :
    (((det n A : ℚ))⁻¹ • (adjugate n A).map (fun x => (x : ℚ))) * A.map (fun x => (x : ℚ)) = 1 ∧
      A.map (fun x => (x : ℚ)) * (((det n A : ℚ))⁻¹ • (adjugate n A).map (fun x => (x : ℚ)))
        = 1 := by
  have hcast : ((det n A : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h
  have hdet : (A.map (fun x => (x : ℚ))).det = (det n A : ℚ) := by
    have h1 : (A.map (fun x => (x : ℚ))).det = ((A.det : ℤ) : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) A).symm
    have h2 : det n A = A.det := by
      show detRec n A = A.det
      exact det_eq_mathlib n A
    rw [h1, ← h2]
  have hadj : (adjugate n A).map (fun x => (x : ℚ)) = (A.map (fun x => (x : ℚ))).adjugate := by
    rw [adjugate]
    simpa using ((Int.castRingHom ℚ).map_adjugate A)
  have hunit : IsUnit (A.map (fun x => (x : ℚ))).det :=
    isUnit_iff_ne_zero.mpr (by rw [hdet]; exact hcast)
  have hsingle : ((det n A : ℚ))⁻¹ • (A.map (fun x => (x : ℚ))).adjugate
      = (A.map (fun x => (x : ℚ)))⁻¹ := by
    rw [Matrix.inv_def, hdet]
    congr 1
    exact (congrFun Ring.inverse_eq_inv' _).symm
  constructor
  · rw [hadj, hsingle]
    exact Matrix.nonsing_inv_mul (A := A.map (fun x => (x : ℚ))) hunit
  · rw [hadj, hsingle]
    exact Matrix.mul_nonsing_inv (A := A.map (fun x => (x : ℚ))) hunit

end Det
