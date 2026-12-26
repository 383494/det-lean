import DetLean.Chapter.«004_MatrixMultiplication»

/-!
# Pfaffians

Transposition identities, symplectic and antisymmetric matrices, the canonical
block form of an antisymmetric matrix, the recursive definition of the pfaffian
with its first properties, and the diagonalization of arbitrary matrices by row
and column additions.
-/

namespace Det

open Finset
open Matrix

/-! ## Transposition -/

/-- 1. Theorem: `(A + B)ᵀ = Aᵀ + Bᵀ`, `(kA)ᵀ = kAᵀ` and `(AC)ᵀ = Cᵀ Aᵀ`. -/
theorem transpose_add_smul_mul {m n s : Type*} [Fintype n] (A B : Matrix m n ℤ)
    (C : Matrix n s ℤ) (k : ℤ) :
    (A + B)ᵀ = Aᵀ + Bᵀ ∧ (k • A)ᵀ = k • Aᵀ ∧ (A * C)ᵀ = Cᵀ * Aᵀ := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · ext i j
    simp
  · exact Matrix.transpose_mul A C

/-- The product `A 0 * A 1 * ⋯ * A (k-1)` of a chain of matrices, where `A j` is
a `d j × d (j+1)` matrix (so consecutive factors are compatible). -/
def chainProd : (k : ℕ) → (d : ℕ → ℕ) →
    ((j : Fin k) → Matrix (Fin (d j)) (Fin (d ((j : ℕ) + 1))) ℤ) →
    Matrix (Fin (d 0)) (Fin (d k)) ℤ
  | 0, _, _ => 1
  | k + 1, d, A => chainProd k d (fun j => A j.castSucc) * A ⟨k, Nat.lt_succ_self k⟩

/-- The product `A (k-1)ᵀ * ⋯ * A 1ᵀ * A 0ᵀ` of the transposes of a chain, in
reverse order. -/
def chainProdRev : (k : ℕ) → (d : ℕ → ℕ) →
    ((j : Fin k) → Matrix (Fin (d j)) (Fin (d ((j : ℕ) + 1))) ℤ) →
    Matrix (Fin (d k)) (Fin (d 0)) ℤ
  | 0, _, _ => 1
  | k + 1, d, A => (A ⟨k, Nat.lt_succ_self k⟩)ᵀ * chainProdRev k d (fun j => A j.castSucc)

/-- 2. Theorem: the transpose of a product of matrices reverses the order,
`(A₁ ⋯ Aₙ)ᵀ = Aₙᵀ ⋯ A₁ᵀ`.  The chain `A` consists of compatible rectangular
matrices: `A j` is a `d j × d (j+1)` matrix. -/
theorem transpose_prod {k : ℕ} (d : ℕ → ℕ)
    (A : (j : Fin k) → Matrix (Fin (d j)) (Fin (d ((j : ℕ) + 1))) ℤ) :
    (chainProd k d A)ᵀ = chainProdRev k d A := by
  induction k with
  | zero => simp [chainProd, chainProdRev]
  | succ k ih =>
    rw [chainProd, chainProdRev, Matrix.transpose_mul, ih]

/-! ## Symplectic matrices -/

/-- `K_m = [[0, I_m], [-I_m, 0]]`. -/
def K (m : ℕ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) 1 (-1) 0)

/-- 3. Definition: a `2m`-square matrix `A` with `Aᵀ K_m A = K_m` is symplectic. -/
def IsSymplectic (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ) : Prop :=
  Aᵀ * K m * A = K m

/-- 4. Theorem: `I_{2m}` and `K_m` are symplectic; a symplectic `A` has
`(det A)^2 = 1`; if `A`, `B` are symplectic and `t^2 = 1`, then `AB`, `tA`,
`Aᵀ` and `adj(A)` are symplectic. -/
private theorem K_mul_self (m : ℕ) : K m * K m = -1 := by
  have h2 : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) (-1) 0) *
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) (-1) 0) =
      -(1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ) := by
    rw [Matrix.fromBlocks_multiply]
    rw [show (0 : Matrix (Fin m) (Fin m) ℤ) * 0 + 1 * (-1) = -1 from by
      rw [Matrix.zero_mul, Matrix.mul_neg, Matrix.mul_one, zero_add]]
    rw [show (0 : Matrix (Fin m) (Fin m) ℤ) * 1 + 1 * 0 = 0 from by
      rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]]
    rw [show (-1 : Matrix (Fin m) (Fin m) ℤ) * 0 + 0 * (-1) = 0 from by
      rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]]
    rw [show (-1 : Matrix (Fin m) (Fin m) ℤ) * 1 + 0 * 0 = -1 from by
      rw [Matrix.mul_one, Matrix.zero_mul, add_zero]]
    rw [show (Matrix.fromBlocks (-1 : Matrix (Fin m) (Fin m) ℤ) 0 0 (-1)) =
        fromBlocks (-1) (-0) (-0) (-1) from by rw [neg_zero]]
    rw [← Matrix.fromBlocks_neg]
    rw [Matrix.fromBlocks_one]
  have hKm : K m = (Matrix.reindexAlgEquiv ℤ ℤ finSumFinEquiv)
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) 1 (-1) 0) := by
    rw [Matrix.reindexAlgEquiv_apply]
    rfl
  rw [hKm]
  rw [← map_mul, h2, map_neg, map_one]

/-- If `Aᵀ K A = K` and `(det A)² = 1`, then `A K Aᵀ = K`. -/
private theorem key (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : Aᵀ * K m * A = K m) (hAdet : A.det ^ 2 = 1) : A * K m * Aᵀ = K m := by
  have hunitA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Int.isUnit_iff]
    have h : A.det = 1 ∨ A.det = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' (show A.det * A.det = 1 by rw [← pow_two]; exact hAdet)
        with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    exact h
  have h2 : K m * Aᵀ * K m * A = -1 := by
    have e : K m * Aᵀ * K m * A = K m * (Aᵀ * K m * A) := by noncomm_ring
    rw [e, hA, K_mul_self]
  have h5 : A * K m * Aᵀ * K m = -1 := by
    have e : A * (K m * Aᵀ * K m * A) = (A * K m * Aᵀ * K m) * A := by noncomm_ring
    rw [h2] at e
    have h6 : (A * K m * Aᵀ * K m) * A = (-1) * A := by
      rw [← e, mul_neg, mul_one]
      rw [neg_one_mul]
    have h7 := hunitA.mul_right_cancel h6
    simpa using h7
  have h9 : A * K m * Aᵀ * K m * K m = -1 * K m := by rw [h5]
  rw [Matrix.mul_assoc, K_mul_self, Matrix.mul_neg, Matrix.mul_one] at h9
  rw [neg_one_mul] at h9
  exact neg_injective h9



private theorem K_antisym (m : ℕ) : (K m)ᵀ = -(K m) := by
  have hM : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)
      (-1) 0)ᵀ =
      -(Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) (-1) 0) := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.transpose_one,
      Matrix.transpose_neg, neg_neg]
    simp
  have hKm : K m = (Matrix.reindexAlgEquiv ℤ ℤ finSumFinEquiv)
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) 1 (-1) 0) := by
    rw [Matrix.reindexAlgEquiv_apply]
    rfl
  rw [hKm]
  have htr : ((Matrix.reindexAlgEquiv ℤ ℤ finSumFinEquiv)
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) (-1) 0))ᵀ =
      (Matrix.reindexAlgEquiv ℤ ℤ finSumFinEquiv)
        ((Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) (-1) 0)ᵀ) := by
    rw [Matrix.reindexAlgEquiv_apply, Matrix.reindexAlgEquiv_apply]
    exact (Matrix.transpose_reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) (-1) 0)).symm
  rw [htr, hM]
  exact map_neg (Matrix.reindexAlgEquiv ℤ ℤ finSumFinEquiv) _

private theorem det_K_sq (m : ℕ) : (K m).det ^ 2 = 1 := by
  have hK : K m * K m = -1 := K_mul_self m
  have hKK : K m * (-K m) = 1 := by rw [Matrix.mul_neg, hK, neg_neg]
  have h1 := congrArg Matrix.det hKK
  rw [Matrix.det_mul, Matrix.det_one] at h1
  rw [show (-K m).det = (-K m : Matrix (Fin (m + m)) (Fin (m + m)) ℤ).det from rfl] at h1
  rw [Matrix.det_neg, Fintype.card_fin, Even.add_self m |>.neg_one_pow, one_mul] at h1
  rw [pow_two]
  exact h1

private theorem det_K_ne_zero (m : ℕ) : (K m).det ≠ 0 := by
  intro h
  have := det_K_sq m
  rw [h] at this
  norm_num at this

theorem symplectic_properties (m : ℕ) :
    IsSymplectic m 1 ∧ IsSymplectic m (K m) ∧
      (∀ A, IsSymplectic m A → det (m + m) A ^ 2 = 1) ∧
      (∀ A B, IsSymplectic m A → IsSymplectic m B → IsSymplectic m (A * B)) ∧
      (∀ (t : ℤ) (A), t ^ 2 = 1 → IsSymplectic m A → IsSymplectic m (t • A)) ∧
      (∀ A, IsSymplectic m A → IsSymplectic m Aᵀ) ∧
      (∀ A, IsSymplectic m A → IsSymplectic m (adjugate (m + m) A)) := by
  have hKA : (K m)ᵀ = -(K m) := K_antisym m
  have hK1 : IsSymplectic m (K m) := by
    show (K m)ᵀ * K m * K m = K m
    rw [hKA, Matrix.neg_mul, K_mul_self, neg_neg, one_mul]
  have hAdet : ∀ A, IsSymplectic m A → A.det ^ 2 = 1 := by
    intro A hA
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
    have hK0 : (K m).det ≠ 0 := det_K_ne_zero m
    have h2 : A.det ^ 2 * (K m).det = 1 * (K m).det := by
      rw [pow_two, one_mul]
      calc A.det * A.det * (K m).det = A.det * (A.det * (K m).det) := by ring
        _ = A.det * ((K m).det * A.det) := by rw [mul_comm A.det (K m).det]
        _ = A.det * (K m).det * A.det := by ring
        _ = (K m).det := h
    exact mul_right_cancel₀ hK0 h2
  have hdet : ∀ A, IsSymplectic m A → det (m + m) A ^ 2 = 1 := by
    intro A hA
    rw [show det (m + m) A = A.det from det_eq_mathlib (m + m) A]
    exact hAdet A hA
  have hunit : ∀ A, IsSymplectic m A → IsUnit A := by
    intro A hA
    rw [Matrix.isUnit_iff_isUnit_det, Int.isUnit_iff]
    have h : A.det = 1 ∨ A.det = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' (show A.det * A.det = 1 by
        rw [← pow_two]; exact hAdet A hA) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    exact h
  refine ⟨?_, hK1, hdet, ?_, ?_, ?_, ?_⟩
  · show (1ᵀ) * K m * 1 = K m
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  · intro A B hA hB
    show (A * B)ᵀ * K m * (A * B) = K m
    rw [Matrix.transpose_mul]
    have e : Bᵀ * Aᵀ * K m * (A * B) = Bᵀ * (Aᵀ * K m * A) * B := by noncomm_ring
    rw [e, hA, hB]
  · intro t A ht hA
    show (t • A)ᵀ * K m * (t • A) = K m
    have e : (t • A)ᵀ * K m * (t • A) = (t * t) • (Aᵀ * K m * A) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [e, show t * t = 1 by rw [← pow_two]; exact ht, one_smul, hA]
  · intro A hA
    show A * K m * Aᵀ = K m
    exact key m A hA (hAdet A hA)
  · intro A hA
    show (adjugate (m + m) A)ᵀ * K m * adjugate (m + m) A = K m
    set B := adjugate (m + m) A
    have hA2 : A * K m * Aᵀ = K m := key m A hA (hAdet A hA)
    have hunitA : IsUnit A := hunit A hA
    have hunitT : IsUnit (Aᵀ) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Int.isUnit_iff]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' (show A.det * A.det = 1 by
        rw [← pow_two]; exact hAdet A hA) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have hBA : B * A = A.det • 1 := Matrix.adjugate_mul A
    have hAB : A * B = A.det • 1 := Matrix.mul_adjugate A
    have hc : A.det * A.det = 1 := by
      have := hAdet A hA
      rwa [pow_two] at this
    have hAM : Aᵀ * (Bᵀ * K m * B) * A = K m := by
      have e : Aᵀ * (Bᵀ * K m * B) * A = (B * A)ᵀ * K m * (B * A) := by
        rw [Matrix.transpose_mul]
        noncomm_ring
      rw [e, hBA]
      rw [Matrix.transpose_smul, Matrix.transpose_one]
      have h2 : A.det • (1 : Matrix (Fin (m + m)) (Fin (m + m)) ℤ) * K m *
          (A.det • (1 : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)) = K m := by
        rw [Matrix.smul_mul, Matrix.mul_smul]
        rw [Matrix.one_mul, Matrix.mul_one]
        rw [smul_smul, hc, one_smul]
      exact h2
    have hzero : Bᵀ * K m * B - K m = 0 := by
      have h1 : Aᵀ * (Bᵀ * K m * B - K m) * A = 0 := by
        have e1 : Aᵀ * (Bᵀ * K m * B - K m) * A = Aᵀ * (Bᵀ * K m * B) * A - Aᵀ * K m * A := by
          noncomm_ring
        rw [e1, hAM, hA, sub_self]
      have h2 : Aᵀ * ((Bᵀ * K m * B - K m) * A) = Aᵀ * 0 := by
        rw [← Matrix.mul_assoc, h1, Matrix.mul_zero]
      have h3 := hunitT.mul_left_cancel h2
      have h4 : (Bᵀ * K m * B - K m) * A = 0 * A := by rw [h3, Matrix.zero_mul]
      exact hunitA.mul_right_cancel h4
    exact sub_eq_zero.mp hzero
/-! ## Antisymmetric matrices -/

/-- 5. Definition: an `n`-square matrix `A` with `[A]_{i,i} = 0` and
`[A]_{i,j} + [A]_{j,i} = 0` is antisymmetric. -/
def IsAntisymmetric (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, A i j + A j i = 0

/-- An `n`-square matrix is antisymmetric exactly when its transpose is its
negative. -/
theorem isAntisymmetric_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsAntisymmetric n A ↔ Aᵀ = -A := by
  constructor
  · rintro ⟨hdiag, hoff⟩
    ext i j
    simp only [transpose_apply, neg_apply]
    have h := hoff i j
    linarith
  · intro h
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · have := congrFun (congrFun h i) i
      simp only [transpose_apply, neg_apply] at this
      linarith
    · have h1 := congrFun (congrFun h i) j
      have h2 := congrFun (congrFun h j) i
      simp only [transpose_apply, neg_apply] at h1 h2
      linarith

/-- 6. Example: the shapes of antisymmetric matrices of orders 1 to 4. -/
theorem antisymmetric_shapes :
    (∀ A : Matrix (Fin 1) (Fin 1) ℤ, IsAntisymmetric 1 A → A = !![0]) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ, IsAntisymmetric 2 A →
        A = !![0, A 0 1; -A 0 1, 0]) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) ℤ, IsAntisymmetric 3 A →
        A = !![0, A 0 1, A 0 2; -A 0 1, 0, A 1 2; -A 0 2, -A 1 2, 0]) ∧
      (∀ A : Matrix (Fin 4) (Fin 4) ℤ, IsAntisymmetric 4 A →
        A = !![0, A 0 1, A 0 2, A 0 3;
               -A 0 1, 0, A 1 2, A 1 3;
               -A 0 2, -A 1 2, 0, A 2 3;
               -A 0 3, -A 1 3, -A 2 3, 0]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    ext i j
    fin_cases i
    fin_cases j
    exact hA.1 0
  · intro A hA
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hA.1]
    all_goals linarith [hA.2 0 1]
  · intro A hA
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hA.1]
    all_goals linarith [hA.2 0 1, hA.2 0 2, hA.2 1 2]
  · intro A hA
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hA.1]
    all_goals linarith [hA.2 0 1, hA.2 0 2, hA.2 0 3, hA.2 1 2, hA.2 1 3, hA.2 2 3]

/-- 7. Example: `K_m` is antisymmetric. -/
theorem isAntisymmetric_K (m : ℕ) : IsAntisymmetric (m + m) (K m) := by
  rw [isAntisymmetric_iff]
  have hM : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)
      (-1) 0)ᵀ =
      -(Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) (-1) 0) := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.transpose_one,
      Matrix.transpose_neg, neg_neg]
    simp
  calc (K m)ᵀ = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) 1 (-1) 0)ᵀ := by
        rw [K, Matrix.transpose_reindex]
    _ = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (-(Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) 1 (-1) 0)) := by rw [hM]
    _ = -(K m) := by
        rw [K, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_neg]
        rfl

/-- 8. Theorem: for antisymmetric `A`, `B`, a number `k` and an `n × m` matrix
`X`: `0`, `A + B`, `kA` (in particular `(-1)A = -A = Aᵀ`) and `Xᵀ A X` are
antisymmetric. -/
theorem antisymmetric_operations {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (k : ℤ) (X : Matrix (Fin n) (Fin m) ℤ) (hA : IsAntisymmetric n A)
    (hB : IsAntisymmetric n B) :
    IsAntisymmetric n 0 ∧ IsAntisymmetric n (A + B) ∧ IsAntisymmetric n (k • A) ∧
      ((-1 : ℤ) • A = -A ∧ -A = Aᵀ) ∧ IsAntisymmetric m (Xᵀ * A * X) := by
  have hA' : Aᵀ = -A := isAntisymmetric_iff A |>.mp hA
  have hB' : Bᵀ = -B := isAntisymmetric_iff B |>.mp hB
  refine ⟨isAntisymmetric_iff 0 |>.mpr (by simp), isAntisymmetric_iff (A + B) |>.mpr ?_,
    isAntisymmetric_iff (k • A) |>.mpr ?_, ⟨?_, hA'.symm⟩,
    isAntisymmetric_iff (Xᵀ * A * X) |>.mpr ?_⟩
  · rw [Matrix.transpose_add, hA', hB', neg_add]
  · rw [Matrix.transpose_smul, hA', smul_neg]
  · simp
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA',
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- 9. Example: a `1`-square antisymmetric `A` is `[0]`, so `det A = 0`. -/
theorem det_antisymmetric_one (A : Matrix (Fin 1) (Fin 1) ℤ)
    (hA : IsAntisymmetric 1 A) : det 1 A = 0 := by
  rw [example_det_one]
  exact hA.1 0

/-- 10. Example: a `2`-square antisymmetric `A = [[0, a], [-a, 0]]` has
`det A = a^2 = [A]_{1,2}^2`. -/
theorem det_antisymmetric_two (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : IsAntisymmetric 2 A) : det 2 A = A 0 1 ^ 2 := by
  rw [example_det_two]
  have h00 := hA.1 0
  have h11 := hA.1 1
  have h01 := hA.2 0 1
  have h10 : A 1 0 = -A 0 1 := by linarith [hA.2 1 0]
  have h00 : A 0 0 = 0 := hA.1 0
  have h11 : A 1 1 = 0 := hA.1 1
  rw [h10, h00, h11]
  ring

/-- 11. Example: a `3`-square antisymmetric matrix has `det A = 0`. -/
theorem det_antisymmetric_three (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hA : IsAntisymmetric 3 A) : det 3 A = 0 := by
  have h : Aᵀ = -A := isAntisymmetric_iff A |>.mp hA
  have h1 : det 3 A = det 3 (-A) := by rw [← det_transpose_eq 3 A, h]
  rw [show det 3 (-A) = (-A).det from det_eq_mathlib 3 (-A), Matrix.det_neg] at h1
  norm_num [Fintype.card_fin] at h1
  have h2 : det 3 A = A.det := det_eq_mathlib 3 A
  linarith

/-- The `3 × 3` determinant expanded along its first row. -/
private theorem det_three_formula (M : Matrix (Fin 3) (Fin 3) ℤ) :
    M.det = M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)
      - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0)
      + M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  conv_lhs => rw [show M = !![M 0 0, M 0 1, M 0 2; M 1 0, M 1 1, M 1 2; M 2 0, M 2 1, M 2 2]
    from by ext i j; fin_cases i <;> fin_cases j <;> rfl]
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply,
    show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    Matrix.cons_val_succ, Matrix.cons_val_zero]
  ring

/-- For an antisymmetric `4 × 4` matrix the determinant is the square of the
`2 × 2`-minor combination `[A]₁₂[A]₃₄ - [A]₁₃[A]₂₄ + [A]₁₄[A]₂₃`. -/
private theorem det_four_explicit (A : Matrix (Fin 4) (Fin 4) ℤ)
    (hA : IsAntisymmetric 4 A) :
    A.det = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2 := by
  rw [det_succ_row _ 0]
  simp only [Fin.sum_univ_four, Fin.succAbove_zero]
  have h0 : (A.submatrix Fin.succ Fin.succ).det =
      A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
        - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
        + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) := det_three_formula _
  have h1 : (A.submatrix Fin.succ (Fin.succAbove 1)).det =
      A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2)
        - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) := det_three_formula _
  have h2 : (A.submatrix Fin.succ (Fin.succAbove 2)).det =
      A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
        - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
        + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0) := det_three_formula _
  have h3 : (A.submatrix Fin.succ (Fin.succAbove 3)).det =
      A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)
        - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
        + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0) := det_three_formula _
  rw [h0, h1, h2, h3]
  have h00 := hA.1 0
  have h11 := hA.1 1
  have h22 := hA.1 2
  have h33 := hA.1 3
  have h10 : A 1 0 = -A 0 1 := by linarith [hA.2 1 0]
  have h20 : A 2 0 = -A 0 2 := by linarith [hA.2 2 0]
  have h30 : A 3 0 = -A 0 3 := by linarith [hA.2 3 0]
  have h21 : A 2 1 = -A 1 2 := by linarith [hA.2 2 1]
  have h31 : A 3 1 = -A 1 3 := by linarith [hA.2 3 1]
  have h32 : A 3 2 = -A 2 3 := by linarith [hA.2 3 2]
  rw [h10, h20, h30, h21, h31, h32, h00, h11, h22, h33]
  have z : ((0 : Fin 4) : ℕ) = 0 := rfl
  have o : ((1 : Fin 4) : ℕ) = 1 := rfl
  have t : ((2 : Fin 4) : ℕ) = 2 := rfl
  have th : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [z, o, t, th]
  norm_num
  ring

/-- 12. Example: a `4`-square antisymmetric matrix has
`det A = ([A]_{1,2}[A]_{3,4} - [A]_{1,3}[A]_{2,4} + [A]_{1,4}[A]_{2,3})^2`. -/
theorem det_antisymmetric_four (A : Matrix (Fin 4) (Fin 4) ℤ)
    (hA : IsAntisymmetric 4 A) :
    det 4 A = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2 := by
  rw [show det 4 A = A.det from det_eq_mathlib 4 A]
  exact det_four_explicit A hA

/-- 13. Theorem: an antisymmetric matrix of odd order has `det A = 0`. -/
theorem det_antisymmetric_odd (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (hn : Odd n) : det n A = 0 := by
  have h : Aᵀ = -A := isAntisymmetric_iff A |>.mp hA
  have h1 : det n A = det n (-A) := by rw [← det_transpose_eq n A, h]
  rw [show det n (-A) = (-A).det from det_eq_mathlib n (-A), Matrix.det_neg,
    Fintype.card_fin] at h1
  rw [hn.neg_one_pow] at h1
  have h2 : det n A = A.det := det_eq_mathlib n A
  linarith

/-! ## Elementary matrices -/

/-- `E(n;p,q;s)`: the identity matrix, except that `[E]_{p,q} = s`. -/
def E (n : ℕ) (p q : Fin n) (s : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = p ∧ j = q then s else if i = j then 1 else 0


/-- The vector `e_p` with `s` at `p`, `1` at `q` and `0` elsewhere (`p ≠ q`). -/
private theorem mulVec_E_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p q : Fin n)
    (hpq : p ≠ q) (s : ℤ) :
    A *ᵥ (fun i => if i = p then s else if i = q then 1 else 0)
      = fun i => A i q + s * A i p := by
  funext i
  rw [mulVec, dotProduct]
  rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ p)]
  have hq : q ∈ Finset.univ \ {p} := by
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨Finset.mem_univ _, fun h => hpq h.symm⟩
  rw [Finset.sum_eq_add_sum_diff_singleton hq]
  rw [if_pos rfl, if_neg (fun h => hpq h.symm), if_pos rfl]
  have hrest : ∑ x ∈ (Finset.univ \ {p}) \ {q},
      A i x * (if x = p then s else if x = q then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_singleton] at hx
    rw [if_neg hx.1.2, if_neg hx.2]
    ring
  rw [hrest, add_zero]
  ring

/-- `E(n;p,q;s)` is the identity with column `q` replaced by `e_p s + e_q`. -/
private theorem E_eq_updateCol {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (s : ℤ) :
    E n p q s = (1 : Matrix (Fin n) (Fin n) ℤ).updateCol q
      (fun i => if i = p then s else if i = q then 1 else 0) := by
  ext i j
  by_cases hj : j = q
  · rw [hj, Matrix.updateCol_self]
    by_cases hip : i = p
    · rw [if_pos hip]
      simp [E, hpq, hip]
    · rw [if_neg hip]
      by_cases hiq : i = q
      · subst hiq
        rw [if_pos rfl]
        simp [E, hip]
      · rw [if_neg hiq]
        simp [E, hip, hiq, hj]
  · rw [Matrix.updateCol_ne hj]
    by_cases hij : i = j
    · subst hij
      simp [E, hj]
    · simp [E, hij, hj]

/-- 14. Theorem: adding `s` times column `p` of `A` to column `q` (leaving the
other columns) gives `A E(n;p,q;s)`, for an `m × n` matrix `A`. -/
theorem mul_E_column (n : ℕ) {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p q : Fin n)
    (hpq : p ≠ q) (s : ℤ) :
    A * E n p q s = fun i j => if j = q then A i q + s * A i p else A i j := by
  rw [E_eq_updateCol p q hpq, Matrix.mul_updateCol, Matrix.mul_one, mulVec_E_col A p q hpq]
  ext i j
  by_cases hj : j = q
  · rw [hj, if_pos rfl, Matrix.updateCol_self]
  · rw [if_neg hj, Matrix.updateCol_ne hj]

/-- 15. Theorem: adding `s` times row `p` of `A` to row `q` (leaving the other
rows) gives `E(m;q,p;s) A`, for an `m × n` matrix `A`. -/
theorem E_mul_row (m : ℕ) {n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p q : Fin m)
    (hpq : p ≠ q) (s : ℤ) :
    E m q p s * A = fun i j => if i = q then A q j + s * A p j else A i j := by
  have h := mul_E_column m Aᵀ p q hpq s
  have htr : (E m q p s)ᵀ = E m p q s := by
    ext i j
    simp only [Matrix.transpose_apply, E, eq_comm, and_comm]
  rw [← htr] at h
  have h2 := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose] at h2
  rw [h2]
  ext i j
  by_cases hi : i = q
  · rw [hi, if_pos rfl, Matrix.transpose_apply, if_pos rfl]
    simp [Matrix.transpose_apply]
  · rw [if_neg hi, Matrix.transpose_apply, if_neg hi]
    simp [Matrix.transpose_apply]


/-- 16. Theorem: for antisymmetric `A`, a column addition followed by the
corresponding row addition keeps the matrix antisymmetric; doing the row
operation first and then the column operation gives the same result. -/
theorem antisymmetric_row_column_ops (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (p q : Fin n) (_hpq : p ≠ q) (s : ℤ) :
    IsAntisymmetric n (E n q p s * (A * E n p q s)) ∧
      E n q p s * (A * E n p q s) = (E n q p s * A) * E n p q s := by
  have hE : ∀ a b : Fin n, (E n a b s)ᵀ = E n b a s := by
    intro a b
    ext i j
    simp only [Matrix.transpose_apply, E, eq_comm, and_comm]
  have hA' : Aᵀ = -A := isAntisymmetric_iff A |>.mp hA
  refine ⟨isAntisymmetric_iff _ |>.mpr ?_, (Matrix.mul_assoc _ _ _).symm⟩
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hE, hE, hA']
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- The entries of the canonical block form: zero off the `2 × 2` diagonal
blocks, `b k` above the diagonal of block `k` and `-b k` below it. -/
def canonicalEntry (n : ℕ) (b : ℕ → ℤ) (i j : Fin n) : ℤ :=
  if i = j then 0
  else if (i : ℕ) / 2 = (j : ℕ) / 2 then
    if (i : ℕ) % 2 = 0 then b ((i : ℕ) / 2) else -b ((i : ℕ) / 2)
  else 0

/-- `B` is reached from `A` by finitely many *matched* additions: a column
addition (add `s` times column `p` to column `q`) immediately followed by the
corresponding row addition (add `s` times row `p` to row `q`), with `p ≠ q`.
One step thus replaces `A` by `E(n;q,p;s) * (A * E(n;p,q;s))`. -/
inductive ReachableByMatchedAdditions (n : ℕ) :
    Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ → Prop
  | refl (A) : ReachableByMatchedAdditions n A A
  | step {A B : Matrix (Fin n) (Fin n) ℤ} (h : ReachableByMatchedAdditions n A B)
      (p q : Fin n) (hpq : p ≠ q) (s : ℤ) :
      ReachableByMatchedAdditions n A (E n q p s * (B * E n p q s))

/-- Reachability is transitive. -/
lemma acf_reachable_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℤ}
    (h1 : ReachableByMatchedAdditions n A B) (h2 : ReachableByMatchedAdditions n B C) :
    ReachableByMatchedAdditions n A C := by
  induction h2 generalizing A with
  | refl => exact h1
  | step _ p q hpq s ih => exact ReachableByMatchedAdditions.step (ih h1) p q hpq s

lemma acf_transpose_E {n : ℕ} (p q : Fin n) (s : ℤ) : (E n p q s)ᵀ = E n q p s := by
  ext i j
  simp only [Matrix.transpose_apply, E, eq_comm, and_comm]

lemma acf_E_submatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (p q : Fin n) (s : ℤ) :
    (E n p q s).submatrix σ σ = E n (σ.symm p) (σ.symm q) s := by
  ext i j
  simp only [Matrix.submatrix_apply, E]
  by_cases h : σ i = p ∧ σ j = q
  · rw [if_pos h, if_pos]
    exact ⟨by rw [← h.1, Equiv.symm_apply_apply], by rw [← h.2, Equiv.symm_apply_apply]⟩
  · have h2 : ¬ (i = σ.symm p ∧ j = σ.symm q) := by
      rintro ⟨h1, h2⟩
      exact h ⟨by rw [h1, Equiv.apply_symm_apply], by rw [h2, Equiv.apply_symm_apply]⟩
    rw [if_neg h, if_neg h2]
    by_cases hij : i = j
    · rw [hij, if_pos rfl, if_pos rfl]
    · rw [if_neg hij, if_neg (fun hh => hij (σ.injective hh))]

lemma acf_step_submatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin n) ℤ)
    (p q : Fin n) (s : ℤ) :
    (E n q p s * (B * E n p q s)).submatrix σ σ =
      E n (σ.symm q) (σ.symm p) s * (B.submatrix σ σ * E n (σ.symm p) (σ.symm q) s) := by
  rw [Matrix.submatrix_mul (E n q p s) (B * E n p q s) (⇑σ) (⇑σ) (⇑σ) σ.bijective,
    Matrix.submatrix_mul B (E n p q s) (⇑σ) (⇑σ) (⇑σ) σ.bijective,
    acf_E_submatrix, acf_E_submatrix]

/-- Permutation reindexing preserves reachability (with the permutation applied to
both the matrix and the pivots of every step). -/
lemma acf_reachable_perm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ReachableByMatchedAdditions n A B) (σ : Equiv.Perm (Fin n)) :
    ReachableByMatchedAdditions n (A.submatrix σ σ) (B.submatrix σ σ) := by
  induction h with
  | refl => exact ReachableByMatchedAdditions.refl _
  | step _ p q hpq s ih =>
    have hpq' : σ.symm p ≠ σ.symm q := fun hh =>
      hpq (by rw [← Equiv.apply_symm_apply σ p, ← Equiv.apply_symm_apply σ q, hh])
    have hstep := ReachableByMatchedAdditions.step ih (σ.symm p) (σ.symm q) hpq' s
    simpa only [acf_step_submatrix] using hstep
/-- A reachability derivation yields a list of matched additions whose elementary
factors conjugate `A` into `B`: `B = (∏ E)ᵀ * A * (∏ E)`. -/
lemma acf_reachable_exists_list {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ReachableByMatchedAdditions n A B) :
    ∃ l : List (Fin n × Fin n × ℤ), (∀ t ∈ l, t.1 ≠ t.2.1) ∧
      B = (l.map (fun t => E n t.1 t.2.1 t.2.2)).prodᵀ * A *
        (l.map (fun t => E n t.1 t.2.1 t.2.2)).prod := by
  induction h with
  | refl =>
    refine ⟨[], by simp, ?_⟩
    simp
  | step _ p q hpq s ih =>
    obtain ⟨l, hl, hB⟩ := ih
    refine ⟨l ++ [⟨p, q, s⟩], ?_, ?_⟩
    · intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · exact hl t ht
      · simp only [List.mem_singleton] at ht
        rw [ht]
        exact hpq
    · rw [List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, Matrix.mul_one]
      rw [hB]
      have hT : (List.prod (List.map (fun t => E n t.1 t.2.1 t.2.2) l) * E n p q s)ᵀ =
          E n q p s * (List.prod (List.map (fun t => E n t.1 t.2.1 t.2.2) l))ᵀ := by
        rw [Matrix.transpose_mul, acf_transpose_E]
      rw [hT]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- A list of `E`-factors with a product of length `w` gives the `Fin w →` data in
the statement of item 18. -/
lemma acf_list_to_ofFn {n : ℕ} (l : List (Fin n × Fin n × ℤ))
    (hl : ∀ t ∈ l, t.1 ≠ t.2.1) :
    ∃ (w : ℕ) (p q : Fin w → Fin n) (s : Fin w → ℤ), (∀ k, p k ≠ q k) ∧
      List.ofFn (fun k : Fin w => E n (p k) (q k) (s k)) =
        l.map (fun t => E n t.1 t.2.1 t.2.2) := by
  refine ⟨l.length, fun k => (l.get k).1, fun k => (l.get k).2.1, fun k => (l.get k).2.2, ?_, ?_⟩
  · intro k
    exact hl (l.get k) (List.get_mem l k)
  · have key : ∀ l : List (Fin n × Fin n × ℤ),
        List.ofFn (fun k : Fin l.length => E n (l.get k).1 (l.get k).2.1 (l.get k).2.2) =
          l.map (fun t => E n t.1 t.2.1 t.2.2) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, List.ofFn_succ]
        show _ = _
        have h : (List.ofFn fun i : Fin l.length => E n ((a :: l).get i.succ).1 ((a :: l).get i.succ).2.1 ((a :: l).get i.succ).2.2) =
            List.ofFn (fun k : Fin l.length => E n (l.get k).1 (l.get k).2.1 (l.get k).2.2) := by
          congr 1
        rw [h, ih]
        rfl
    exact key l
/-- The entry of `E n p q s` in column `q`. -/
lemma acf_E_entry {n : ℕ} (p q : Fin n) (s : ℤ) (k : Fin n) :
    E n p q s k q = if k = p then s else if k = q then 1 else 0 := by
  unfold E
  by_cases h : k = p
  · rw [if_pos (show k = p ∧ q = q from ⟨h, rfl⟩), if_pos h]
  · rw [if_neg (fun hh => h hh.1)]
    by_cases h2 : k = q
    · rw [if_pos h2, if_neg h]
    · rw [if_neg h2, if_neg h]

/-- Column `q` of `A * E n p q s`. -/
lemma acf_mul_E_col {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (s : ℤ) (i : Fin n) : (A * E n p q s) i q = A i q + s * A i p := by
  rw [mul_E_column n A p q hpq s]
  simp

/-- Row `q` of `E n q p s * A`. -/
lemma acf_row_mul_E {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (s : ℤ) (i : Fin n) : (E n q p s * A) q i = A q i + s * A p i := by
  rw [E_mul_row n A p q hpq s]
  simp

/-- Row `p` of `A * E n p q s`: only the `q`-entry changes. -/
lemma acf_row_E (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (s : ℤ) (j : Fin n) : (A * E n p q s) p j = A p j + if j = q then s * A p p else 0 := by
  have h : (A * E n p q s) p j = if j = q then A p q + s * A p p else A p j := by
    rw [mul_E_column n A p q hpq s]
  rw [h]
  by_cases hj : j = q
  · subst hj
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg hj, if_neg hj, add_zero]

/-- A matched addition on the pair `{q,r}` changes the `(p,r)` entry by `s` times the
entry `A p q`. -/
lemma acf_step_pr (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p q r : Fin n) (hqr : q ≠ r)
    (hpr : p ≠ r) (s : ℤ) : (E n r q s * (A * E n q r s)) p r = A p r + s * A p q := by
  have h1 : (E n r q s * (A * E n q r s)) p r =
      if p = r then (A * E n q r s) r r + s * (A * E n q r s) q r else (A * E n q r s) p r := by
    rw [E_mul_row n (A * E n q r s) q r hqr s]
  have h2 : (A * E n q r s) p r = A p r + s * A p q := by
    rw [mul_E_column n A q r hqr s]
    simp
  rw [h1, if_neg hpr, h2]
/-- Row `p` of `A * E n p r s`: only the `r`-entry changes, by `s * A p p`. -/
lemma acf_row_entry_formula (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p r : Fin n) (hpr : p ≠ r)
    (s : ℤ) (j : Fin n) : (A * E n p r s) p j = A p j + if j = r then s * A p p else 0 := by
  have h : (A * E n p r s) p j = if j = r then A p r + s * A p p else A p j := by
    rw [mul_E_column n A p r hpr s]
  rw [h]
  by_cases hj : j = r
  · subst hj
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg hj, if_neg hj, add_zero]

/-- A matched addition on the pair `(p,r)` changes the `(p,r)` entry by `s * A p p`. -/
lemma acf_step_pr_formula (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p q r : Fin n) (hqr : q ≠ r)
    (hpr : p ≠ r) (s : ℤ) : (E n r q s * (A * E n q r s)) p r = A p r + s * A p q := by
  have h1 : (E n r q s * (A * E n q r s)) p r =
      if p = r then (A * E n q r s) r r + s * (A * E n q r s) q r else (A * E n q r s) p r := by
    rw [E_mul_row n (A * E n q r s) q r hqr s]
  have h2 : (A * E n q r s) p r = A p r + s * A p q := by
    rw [mul_E_column n A q r hqr s]
    simp
  rw [h1, if_neg hpr, h2]

private lemma acf_canon_hform {K : ℕ} (M : Matrix (Fin K) (Fin K) ℤ) (p q : Fin K) (hpq : p ≠ q)
    (s : ℤ) (i j : Fin K) :
    (E K q p s * (M * E K p q s)) i j =
      (if i = q then
        (if j = q then (M q q + s * M q p) + s * (M p q + s * M p p) else M q j + s * M p j)
       else (if j = q then M i q + s * M i p else M i j)) := by
  rw [E_mul_row K (M * E K p q s) p q hpq s, mul_E_column K M p q hpq s]
  by_cases hi : i = q <;> by_cases hj : j = q <;> simp [hi, hj]

private lemma acf_canon_hcol {K : ℕ} (M : Matrix (Fin K) (Fin K) ℤ) (p q : Fin K) (hpq : p ≠ q)
    (s : ℤ) (i j : Fin K) (hi : i ≠ q) :
    (E K q p s * (M * E K p q s)) i j = (if j = q then M i q + s * M i p else M i j) := by
  rw [acf_canon_hform M p q hpq s i j, if_neg hi]

private lemma acf_canon_reach_antisym {K : ℕ} (A : Matrix (Fin K) (Fin K) ℤ) (hA : IsAntisymmetric K A)
    {M : Matrix (Fin K) (Fin K) ℤ} (hM : ReachableByMatchedAdditions K A M) : IsAntisymmetric K M := by
  induction hM with
  | refl => exact hA
  | step _ p q hpq s ih => exact (antisymmetric_row_column_ops K _ ih p q hpq s).1

private lemma acf_canon_lift_tail {N m : ℕ} (f : Fin m → Fin N) (hf_inj : Function.Injective f)
    (M : Matrix (Fin N) (Fin N) ℤ) (hMa : IsAntisymmetric N M)
    (hM0 : ∀ (i : Fin N) (j : Fin m), (∀ a : Fin m, f a ≠ i) → M i (f j) = 0)
    (C D : Matrix (Fin m) (Fin m) ℤ)
    (hCD : ReachableByMatchedAdditions m C D)
    (hMf : ∀ i j : Fin m, M (f i) (f j) = C i j) :
    ∃ M' : Matrix (Fin N) (Fin N) ℤ,
      ReachableByMatchedAdditions N M M' ∧
      IsAntisymmetric N M' ∧
      (∀ i j : Fin m, M' (f i) (f j) = D i j) ∧
      (∀ i j : Fin N, (∀ a, f a ≠ i) ∨ (∀ a, f a ≠ j) → M' i j = M i j) := by
  induction hCD generalizing M with
  | refl =>
    exact ⟨M, ReachableByMatchedAdditions.refl M, hMa, hMf, fun i j _ => rfl⟩
  | step hprev p q hpq s ih =>
    obtain ⟨M₁, hM₁reach, hM₁a, hM₁f, hM₁out⟩ := ih M hMa hM0 hMf
    have hpq' : f p ≠ f q := fun hh => hpq (hf_inj hh)
    set M₂ := E N (f q) (f p) s * (M₁ * E N (f p) (f q) s) with hM₂def
    have hM₂reach : ReachableByMatchedAdditions N M M₂ :=
      ReachableByMatchedAdditions.step hM₁reach (f p) (f q) hpq' s
    have hM₂a : IsAntisymmetric N M₂ :=
      (antisymmetric_row_column_ops N M₁ hM₁a (f p) (f q) hpq' s).1
    refine ⟨M₂, hM₂reach, hM₂a, ?_, ?_⟩
    · intro i j
      rw [hM₂def, acf_canon_hform M₁ (f p) (f q) hpq' s, acf_canon_hform _ p q hpq s]
      simp only [hf_inj.eq_iff, hM₁f]
    · intro i j hout
      by_cases hiq : i = f q
      · subst hiq
        have hj : ∀ a, f a ≠ j := by
          rcases hout with h | h
          · exact absurd rfl (h q)
          · exact h
        have hjiq : j ≠ f q := (hj q).symm
        have h1 : M₂ j (f q) = M j (f q) := by
          have hc := acf_canon_hcol M₁ (f p) (f q) hpq' s j (f q) hjiq
          rw [hM₂def, hc, if_pos rfl]
          have e1 : M₁ j (f q) = M j (f q) := hM₁out j (f q) (Or.inl hj)
          have e2 : M₁ j (f p) = M j (f p) := hM₁out j (f p) (Or.inl hj)
          have e3 : M j (f q) = 0 := hM0 j q hj
          have e4 : M j (f p) = 0 := hM0 j p hj
          rw [e1, e2, e3, e4]
          ring
        have h2 := hM₂a.2 j (f q)
        have h3 := hMa.2 j (f q)
        linarith
      · by_cases hjq : j = f q
        · subst hjq
          have hi : ∀ a, f a ≠ i := by
            rcases hout with h | h
            · exact h
            · exact absurd rfl (h q)
          have hc := acf_canon_hcol M₁ (f p) (f q) hpq' s i (f q) hiq
          rw [hM₂def, hc, if_pos rfl]
          have e1 : M₁ i (f q) = M i (f q) := hM₁out i (f q) (Or.inl hi)
          have e2 : M₁ i (f p) = M i (f p) := hM₁out i (f p) (Or.inl hi)
          have e3 : M i (f q) = 0 := hM0 i q hi
          have e4 : M i (f p) = 0 := hM0 i p hi
          rw [e1, e2, e3, e4]
          ring
        · have hc := acf_canon_hcol M₁ (f p) (f q) hpq' s i j hiq
          rw [hM₂def, hc, if_neg hjq]
          exact hM₁out i j hout

private lemma acf_canon_clear_row {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A)
    (r p : Fin N) (x : ℤ) (T : Finset (Fin N)) (hrT : r ∉ T) (hpT : p ∉ T)
    (M : Matrix (Fin N) (Fin N) ℤ) (hM : ReachableByMatchedAdditions N A M)
    (hp : M r p = x) (hd : ∀ k, x ∣ M r k) :
    ∃ M' : Matrix (Fin N) (Fin N) ℤ, ReachableByMatchedAdditions N A M' ∧
      (∀ k ∈ T, M' r k = 0) ∧ (∀ k, k ∉ T → M' r k = M r k) ∧
      (∀ k, M' p k = M p k) ∧ (∀ k, x ∣ M' r k) := by
  classical
  revert hrT hpT
  induction T using Finset.induction_on generalizing M with
  | empty =>
    intro _ _
    exact ⟨M, hM, by simp, by simp, fun k => rfl, hd⟩
  | insert t T ht ih =>
    intro hrT hpT
    have hrT' : r ∉ T := fun h => hrT (Finset.mem_insert_of_mem h)
    have hpT' : p ∉ T := fun h => hpT (Finset.mem_insert_of_mem h)
    have hrt : r ≠ t := by
      intro h
      apply hrT
      rw [h]
      exact Finset.mem_insert_self t T
    have hpt : p ≠ t := by
      intro h
      apply hpT
      rw [h]
      exact Finset.mem_insert_self t T
    obtain ⟨M₁, hM₁A, hM₁T, hM₁out, hM₁p, hM₁div⟩ := ih M hM hp hd hrT' hpT'
    have hM₁a : IsAntisymmetric N M₁ := acf_canon_reach_antisym A hA hM₁A
    have hM₁rp : M₁ r p = x := by rw [hM₁out p hpT', hp]
    have hcancel : (-(M₁ r t / x)) * x = -(M₁ r t) := by
      rw [neg_mul, Int.ediv_mul_cancel (hM₁div t)]
    refine ⟨E N t p (-(M₁ r t / x)) * (M₁ * E N p t (-(M₁ r t / x))),
      ReachableByMatchedAdditions.step hM₁A p t hpt (-(M₁ r t / x)), ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [acf_canon_hcol M₁ p t hpt _ r k hrt]
      by_cases hkt : k = t
      · rw [hkt, if_pos rfl, hM₁rp, hcancel]
        ring
      · rw [if_neg hkt]
        exact hM₁T k ((Finset.mem_insert.mp hk).resolve_left hkt)
    · intro k hk
      have hkt : k ≠ t := by
        intro h
        exact hk (Finset.mem_insert.mpr (Or.inl h))
      have hkT : k ∉ T := fun h => hk (Finset.mem_insert_of_mem h)
      rw [acf_canon_hcol M₁ p t hpt _ r k hrt, if_neg hkt]
      exact hM₁out k hkT
    · intro k
      rw [acf_canon_hcol M₁ p t hpt _ p k hpt]
      by_cases hkt : k = t
      · rw [hkt, if_pos rfl, hM₁a.1 p, mul_zero, add_zero]
        exact hM₁p t
      · rw [if_neg hkt]
        exact hM₁p k
    · intro k
      rw [acf_canon_hcol M₁ p t hpt _ r k hrt]
      by_cases hkt : k = t
      · rw [hkt, if_pos rfl, hM₁rp, hcancel]
        have hz : M₁ r t + -(M₁ r t) = 0 := by ring
        rw [hz]
        exact dvd_zero x
      · rw [if_neg hkt]
        exact hM₁div k

private lemma acf_canon_decouple {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A)
    (r o : Fin N) (hro : r ≠ o) (hAne : ∃ i j, A i j ≠ 0) :
    ∃ M : Matrix (Fin N) (Fin N) ℤ,
      ReachableByMatchedAdditions N A M ∧ IsAntisymmetric N M ∧
      (∀ k, k ≠ o → M r k = 0) ∧ (∀ k, k ≠ r → M o k = 0) := by
  classical
  obtain ⟨u₀, v₀, huv₀⟩ := hAne
  have hex : ∃ (M : Matrix (Fin N) (Fin N) ℤ), ReachableByMatchedAdditions N A M ∧
      ∃ j : Fin N, M r j ≠ 0 := by
    by_cases hrow : ∃ j, A r j ≠ 0
    · obtain ⟨j, hj⟩ := hrow
      exact ⟨A, ReachableByMatchedAdditions.refl A, j, hj⟩
    · push_neg at hrow
      have hu : u₀ ≠ r := by
        intro h
        apply huv₀
        rw [h]
        exact hrow v₀
      have hv : v₀ ≠ r := by
        intro h
        have h1 : A u₀ r = 0 := by
          have h3 := hA.2 r u₀
          rw [hrow u₀] at h3
          linarith [h3]
        apply huv₀
        rw [h]
        exact h1
      refine ⟨E N r u₀ 1 * (A * E N u₀ r 1), ReachableByMatchedAdditions.step (.refl A) u₀ r hu 1, v₀, ?_⟩
      rw [acf_canon_hform A u₀ r hu 1 r v₀]
      simp only [if_pos rfl, if_neg hv, one_mul, hrow v₀, zero_add]
      exact huv₀
  let Sset : Set ℕ := { k : ℕ | ∃ (M : Matrix (Fin N) (Fin N) ℤ),
    ReachableByMatchedAdditions N A M ∧ ∃ j : Fin N, M r j ≠ 0 ∧ (M r j).natAbs = k }
  obtain ⟨M₁, hM₁, j₁, hj₁⟩ := hex
  have hSne : ∃ k, k ∈ Sset := ⟨(M₁ r j₁).natAbs, M₁, hM₁, j₁, hj₁, rfl⟩
  have hspec := Nat.find_spec hSne
  change ∃ (M : Matrix (Fin N) (Fin N) ℤ), ReachableByMatchedAdditions N A M ∧
    ∃ j : Fin N, M r j ≠ 0 ∧ (M r j).natAbs = Nat.find hSne at hspec
  obtain ⟨M₀, hM₀A, v, hxv, hxm⟩ := hspec
  set m := Nat.find hSne with hmdef
  set x := M₀ r v with hxdef
  have hM₀a : IsAntisymmetric N M₀ := acf_canon_reach_antisym A hA hM₀A
  have hx : x ≠ 0 := hxv
  have hmin : ∀ (M : Matrix (Fin N) (Fin N) ℤ) (j : Fin N), ReachableByMatchedAdditions N A M →
      M r j ≠ 0 → m ≤ (M r j).natAbs := by
    intro M j hM hj
    exact Nat.find_min' hSne ⟨M, hM, j, hj, rfl⟩
  have hdiv0 : ∀ k, x ∣ M₀ r k := by
    intro t
    by_cases htr : t = r
    · rw [htr, hM₀a.1 r]; exact dvd_zero x
    by_cases htv : t = v
    · rw [htv]
    have hvt : v ≠ t := Ne.symm htv
    have htr' : r ≠ t := Ne.symm htr
    have hM₁A : ReachableByMatchedAdditions N A
        (E N t v (-(M₀ r t / x)) * (M₀ * E N v t (-(M₀ r t / x)))) :=
      ReachableByMatchedAdditions.step hM₀A v t hvt (-(M₀ r t / x))
    set rval := (M₀ r t) % x with hrval
    have heq : (E N t v (-(M₀ r t / x)) * (M₀ * E N v t (-(M₀ r t / x)))) r t = rval := by
      rw [acf_canon_hcol M₀ v t hvt (-(M₀ r t / x)) r t htr', if_pos rfl, hrval]
      have hdiv := Int.ediv_add_emod (M₀ r t) x
      linear_combination -hdiv
    have hge : 0 ≤ rval := Int.emod_nonneg _ hx
    have hlt : rval < (x.natAbs : ℤ) := Int.emod_lt _ hx
    by_cases hrz : rval = 0
    · exact Int.dvd_iff_emod_eq_zero.mpr hrz
    · exfalso
      have hMne : (E N t v (-(M₀ r t / x)) * (M₀ * E N v t (-(M₀ r t / x)))) r t ≠ 0 := by
        rw [heq]
        exact hrz
      have hmle := hmin _ t hM₁A hMne
      rw [heq] at hmle
      omega
  have hrT : r ∉ Finset.univ.filter (fun k => k ≠ r ∧ k ≠ v) := by simp
  have hvT : v ∉ Finset.univ.filter (fun k => k ≠ r ∧ k ≠ v) := by simp
  obtain ⟨M₂, hM₂A, hM₂T, hM₂out, _, _⟩ :=
    acf_canon_clear_row A hA r v x _ hrT hvT M₀ hM₀A rfl hdiv0
  have hM₂a : IsAntisymmetric N M₂ := acf_canon_reach_antisym A hA hM₂A
  have hM₂rv : M₂ r v = x := by rw [hM₂out v hvT]
  have buildM₄ : ∃ M₄ : Matrix (Fin N) (Fin N) ℤ, ReachableByMatchedAdditions N A M₄ ∧
      M₄ r o = x ∧ (∀ k, k ≠ o → M₄ r k = 0) := by
    by_cases hvo : v = o
    · refine ⟨M₂, hM₂A, by rw [← hvo]; exact hM₂rv, ?_⟩
      intro k hk
      by_cases hkr : k = r
      · rw [hkr]; exact hM₂a.1 r
      · apply hM₂T k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hkr, fun h => hk (h.trans hvo)⟩
    · have hvr : v ≠ r := by
        intro h
        apply hx
        rw [hxdef, h]
        exact hM₀a.1 r
      have hrv : r ≠ v := Ne.symm hvr
      have hro' : r ≠ o := hro
      have hov : o ≠ v := Ne.symm hvo
      have hM₃A : ReachableByMatchedAdditions N A (E N o v 1 * (M₂ * E N v o 1)) :=
        ReachableByMatchedAdditions.step hM₂A v o hvo 1
      have hM₃o : (E N o v 1 * (M₂ * E N v o 1)) r o = x := by
        rw [acf_canon_hcol M₂ v o hvo 1 r o hro', if_pos rfl]
        have hoT : o ∈ Finset.univ.filter (fun k => k ≠ r ∧ k ≠ v) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Ne.symm hro, Ne.symm hvo⟩
        rw [hM₂T o hoT, hM₂rv, zero_add]
        ring
      have hM₃v : (E N o v 1 * (M₂ * E N v o 1)) r v = x := by
        rw [acf_canon_hcol M₂ v o hvo 1 r v hro', if_neg hvo, hM₂rv]
      have hM₃other : ∀ k, k ≠ o → k ≠ v → (E N o v 1 * (M₂ * E N v o 1)) r k = 0 := by
        intro k hko hkv
        rw [acf_canon_hcol M₂ v o hvo 1 r k hro', if_neg hko]
        by_cases hkr : k = r
        · rw [hkr]; exact hM₂a.1 r
        · apply hM₂T k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hkr, hkv⟩
      have hM₄A : ReachableByMatchedAdditions N A
          (E N v o (-1) * ((E N o v 1 * (M₂ * E N v o 1)) * E N o v (-1))) :=
        ReachableByMatchedAdditions.step hM₃A o v hov (-1)
      refine ⟨_, hM₄A, ?_, ?_⟩
      · rw [acf_canon_hcol _ o v hov (-1) r o hrv, if_neg hov, hM₃o]
      · intro k hko
        rw [acf_canon_hcol _ o v hov (-1) r k hrv]
        by_cases hkv : k = v
        · rw [if_pos hkv, hM₃v, hM₃o]
          ring
        · rw [if_neg hkv]
          exact hM₃other k hko hkv
  obtain ⟨M₄, hM₄A, hM₄ro, hM₄row⟩ := buildM₄
  have hM₄a : IsAntisymmetric N M₄ := acf_canon_reach_antisym A hA hM₄A
  have hMx : M₄ o r = -x := by
    have h := hM₄a.2 r o
    rw [hM₄ro] at h
    linarith
  have hd_row_o : ∀ t, x ∣ M₄ o t := by
    intro t
    by_cases htr : t = r
    · rw [htr, hMx]
      exact dvd_neg.mpr (dvd_refl x)
    by_cases hto : t = o
    · rw [hto, hM₄a.1 o]; exact dvd_zero x
    have hrt : r ≠ t := Ne.symm htr
    have hto' : o ≠ t := Ne.symm hto
    have hseq : ∀ S : ℤ, ∃ M₆ : Matrix (Fin N) (Fin N) ℤ, ReachableByMatchedAdditions N A M₆ ∧
        M₆ r t = S * x - M₄ o t := by
      intro S
      set M₅ := E N t r S * (M₄ * E N r t S) with hM₅def
      have hM₅A : ReachableByMatchedAdditions N A M₅ := ReachableByMatchedAdditions.step hM₄A r t hrt S
      have hM₅ot : M₅ o t = M₄ o t - S * x := by
        rw [hM₅def, acf_canon_hcol M₄ r t hrt S o t hto', if_pos rfl, hMx]
        ring
      have hM₅rt : M₅ r t = 0 := by
        rw [hM₅def, acf_canon_hcol M₄ r t hrt S r t hrt, if_pos rfl, hM₄row t hto, hM₄a.1 r]
        ring
      refine ⟨E N r o (-1) * (M₅ * E N o r (-1)), ReachableByMatchedAdditions.step hM₅A o r (Ne.symm hro) (-1), ?_⟩
      rw [acf_canon_hform M₅ o r (Ne.symm hro) (-1) r t, if_pos rfl, if_neg htr, hM₅rt, hM₅ot]
      ring
    obtain ⟨M₆, hM₆A, hentry⟩ := hseq (M₄ o t / x)
    have heq : M₆ r t = -((M₄ o t) % x) := by
      rw [hentry]
      have hdiv := Int.ediv_add_emod (M₄ o t) x
      linear_combination hdiv
    have hge : 0 ≤ (M₄ o t) % x := Int.emod_nonneg _ hx
    have hlt : (M₄ o t) % x < (x.natAbs : ℤ) := Int.emod_lt _ hx
    by_cases hrz : (M₄ o t) % x = 0
    · exact Int.dvd_iff_emod_eq_zero.mpr hrz
    · exfalso
      have hMne : M₆ r t ≠ 0 := by rw [heq]; exact neg_ne_zero.mpr hrz
      have hmle := hmin M₆ t hM₆A hMne
      rw [heq] at hmle
      omega
  have hoT : o ∉ Finset.univ.filter (fun k => k ≠ r ∧ k ≠ o) := by simp
  have hrT2 : r ∉ Finset.univ.filter (fun k => k ≠ r ∧ k ≠ o) := by simp
  obtain ⟨M₇, hM₇A, hM₇T, _, hM₇rowr, _⟩ :=
    acf_canon_clear_row A hA o r (-x) _ hoT hrT2 M₄ hM₄A hMx (by
      intro k
      exact neg_dvd.mpr (hd_row_o k))
  have hM₇a : IsAntisymmetric N M₇ := acf_canon_reach_antisym A hA hM₇A
  refine ⟨M₇, hM₇A, hM₇a, ?_, ?_⟩
  · intro k hko
    rw [hM₇rowr k]
    by_cases hkr : k = r
    · rw [hkr]; exact hM₄a.1 r
    · exact hM₄row k hko
  · intro k hkr
    by_cases hko : k = o
    · rw [hko]; exact hM₇a.1 o
    · apply hM₇T k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hkr, hko⟩

private lemma acf_canon_ce_zero (m : ℕ) (i j : Fin m) :
    canonicalEntry m (fun _ => 0) i j = 0 := by
  unfold canonicalEntry
  split_ifs <;> simp

private lemma acf_canon_ce_tail (m : ℕ) (b : ℕ → ℤ) (i j : Fin m) :
    canonicalEntry (m + 2) b ⟨(i : ℕ) + 2, by omega⟩ ⟨(j : ℕ) + 2, by omega⟩ =
      canonicalEntry m (fun k => b (k + 1)) i j := by
  unfold canonicalEntry
  have h2i : ((⟨(i : ℕ) + 2, by omega⟩ : Fin (m + 2)) : ℕ) = (i : ℕ) + 2 := rfl
  have h2j : ((⟨(j : ℕ) + 2, by omega⟩ : Fin (m + 2)) : ℕ) = (j : ℕ) + 2 := rfl
  rw [h2i, h2j]
  have hdiv : ∀ x : ℕ, (x + 2) / 2 = x / 2 + 1 := fun x => by omega
  have hmod : ∀ x : ℕ, (x + 2) % 2 = x % 2 := fun x => by omega
  rw [hdiv, hdiv, hmod]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg (show ¬ (⟨(i:ℕ)+2, _⟩ : Fin (m+2)) = ⟨(j:ℕ)+2, _⟩ from fun h => hij (Fin.ext (by simp at h; omega))),
      if_neg hij]
    by_cases h : (i : ℕ) / 2 = (j : ℕ) / 2
    · rw [if_pos (by omega : (i:ℕ)/2+1 = (j:ℕ)/2+1), if_pos h]
    · rw [if_neg (by omega : ¬ ((i:ℕ)/2+1) = ((j:ℕ)/2+1)), if_neg h]

private lemma acf_canon_ce_mixed_r (m : ℕ) (b : ℕ → ℤ) (i j : Fin (m + 2))
    (hi : (i : ℕ) < 2) (hj : 2 ≤ (j : ℕ)) : canonicalEntry (m + 2) b i j = 0 := by
  unfold canonicalEntry
  rw [if_neg (by intro h; have := congrArg Fin.val h; simp only at this; omega)]
  rw [if_neg (by omega : ¬ ((i : ℕ) / 2 = (j : ℕ) / 2))]

private lemma acf_canon_ce_mixed_l (m : ℕ) (b : ℕ → ℤ) (i j : Fin (m + 2))
    (hi : 2 ≤ (i : ℕ)) (hj : (j : ℕ) < 2) : canonicalEntry (m + 2) b i j = 0 := by
  unfold canonicalEntry
  rw [if_neg (by intro h; have := congrArg Fin.val h; simp only at this; omega)]
  rw [if_neg (by omega : ¬ ((i : ℕ) / 2 = (j : ℕ) / 2))]

private lemma acf_canon_ce_first (m : ℕ) (x : ℤ) (b_tail : ℕ → ℤ)
    (z o : Fin (m + 2)) (hz : (z : ℕ) = 0) (ho : (o : ℕ) = 1) :
    canonicalEntry (m + 2) (fun k => if k = 0 then x else b_tail (k - 1)) z z = 0 ∧
    canonicalEntry (m + 2) (fun k => if k = 0 then x else b_tail (k - 1)) z o = x ∧
    canonicalEntry (m + 2) (fun k => if k = 0 then x else b_tail (k - 1)) o z = -x ∧
    canonicalEntry (m + 2) (fun k => if k = 0 then x else b_tail (k - 1)) o o = 0 := by
  have hzo : z ≠ o := by
    intro h
    have := congrArg Fin.val h
    omega
  have hoz : o ≠ z := Ne.symm hzo
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [canonicalEntry, hzo, hoz, hz, ho]

/-- 17. Theorem: for an `n`-square antisymmetric `A`, simultaneous column and
row additions (a column addition followed by the corresponding row addition)
turn `A` into block form with `2 × 2` diagonal blocks `[[0, b_i], [-b_i, 0]]`
(and a zero block when `n` is odd).

The matrix `V` is not arbitrary: it is a product of the elementary additions
actually performed, as recorded by `ReachableByMatchedAdditions`.

Proof: by induction on `n`, clearing rows/columns `1`, `2` with matched additions
and applying the induction hypothesis to the trailing `(n-2)`-square antisymmetric
submatrix. -/
theorem antisymmetric_canonical_form (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) :
    ∃ (B : Matrix (Fin n) (Fin n) ℤ) (b : ℕ → ℤ),
      ReachableByMatchedAdditions n A B ∧ ∀ i j : Fin n, B i j = canonicalEntry n b i j := by
  have main : ∀ m : ℕ, ∀ (A : Matrix (Fin m) (Fin m) ℤ), IsAntisymmetric m A →
      ∃ (B : Matrix (Fin m) (Fin m) ℤ) (b : ℕ → ℤ),
        ReachableByMatchedAdditions m A B ∧ ∀ i j : Fin m, B i j = canonicalEntry m b i j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro A hA
      rcases m with _ | _ | m
      · exact ⟨A, fun _ => 0, ReachableByMatchedAdditions.refl A, fun i _ => Fin.elim0 i⟩
      · refine ⟨A, fun _ => 0, ReachableByMatchedAdditions.refl A, ?_⟩
        intro i j
        have hij : i = j := by
          apply Fin.ext
          have := i.isLt
          have := j.isLt
          omega
        rw [hij, hA.1 j]
        simp [canonicalEntry]
      · have hz : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by
          intro h
          have := congrArg Fin.val h
          simp at this
        by_cases hAne : ∃ i j : Fin (m + 2), A i j ≠ 0
        · obtain ⟨M, hMA, hMa, hMr, hMo⟩ :=
            acf_canon_decouple A hA (⟨0, by omega⟩ : Fin (m + 2)) (⟨1, by omega⟩ : Fin (m + 2)) hz hAne
          set z : Fin (m + 2) := ⟨0, by omega⟩ with hzdef
          set o : Fin (m + 2) := ⟨1, by omega⟩ with hodef
          set x := M z o with hxdef
          set f : Fin m → Fin (m + 2) := fun a => ⟨(a : ℕ) + 2, by omega⟩ with hfdef
          have hfval : ∀ a : Fin m, ((f a : Fin (m + 2)) : ℕ) = (a : ℕ) + 2 := by
            intro a; rw [hfdef]
          have hf_inj : Function.Injective f := by
            intro a b hab
            apply Fin.ext
            have := congrArg Fin.val hab
            rw [hfval, hfval] at this
            omega
          have hzo : z ≠ o := by
            apply Fin.ne_of_val_ne
            rw [hzdef, hodef]
            omega
          have zval : (z : ℕ) = 0 := by rw [hzdef]
          have oval : (o : ℕ) = 1 := by rw [hodef]
          have out_mem : ∀ (i : Fin (m + 2)), (∀ a : Fin m, f a ≠ i) → i = z ∨ i = o := by
            intro i hi
            have hil : (i : ℕ) < 2 := by
              by_cases h : (i : ℕ) < 2
              · exact h
              · exfalso
                have ha : ∃ a : Fin m, f a = i := by
                  refine ⟨⟨(i : ℕ) - 2, by have := i.isLt; omega⟩, ?_⟩
                  apply Fin.ext
                  rw [hfval]
                  show (i : ℕ) - 2 + 2 = (i : ℕ)
                  omega
                obtain ⟨a, ha⟩ := ha
                exact hi a ha
            by_cases h0 : (i : ℕ) = 0
            · left; apply Fin.ext; rw [zval]; exact h0
            · right; apply Fin.ext; rw [oval]; omega
          have f_ne_z : ∀ a : Fin m, f a ≠ z := by
            intro a h
            have h1 := hfval a
            have h2 := congrArg Fin.val h
            omega
          have f_ne_o : ∀ a : Fin m, f a ≠ o := by
            intro a h
            have h1 := hfval a
            have h2 := congrArg Fin.val h
            omega
          set C := M.submatrix f f with hCdef
          have hC : IsAntisymmetric m C := ⟨fun i => hMa.1 (f i), fun i j => hMa.2 (f i) (f j)⟩
          obtain ⟨D, b_tail, hCD, hDb⟩ := ih m (by omega) C hC
          have hM0 : ∀ (i : Fin (m + 2)) (j : Fin m), (∀ a : Fin m, f a ≠ i) → M i (f j) = 0 := by
            intro i j hi
            rcases out_mem i hi with hiz | hio
            · rw [hiz]
              exact hMr (f j) (f_ne_o j)
            · rw [hio]
              exact hMo (f j) (f_ne_z j)
          have hMf : ∀ i j : Fin m, M (f i) (f j) = C i j := fun i j => rfl
          obtain ⟨B, hMB, hBa, hBtail, hBout⟩ :=
            acf_canon_lift_tail f hf_inj M hMa hM0 C D hCD hMf
          have hAB : ReachableByMatchedAdditions (m + 2) A B := acf_reachable_trans hMA hMB
          refine ⟨B, (fun k => if k = 0 then x else b_tail (k - 1)), hAB, ?_⟩
          intro i j
          have hMi : ∀ (i j : Fin (m + 2)), (∀ a : Fin m, f a ≠ i) → B i j = M i j :=
            fun i j h => hBout i j (Or.inl h)
          have hMj : ∀ (i j : Fin (m + 2)), (∀ a : Fin m, f a ≠ j) → B i j = M i j :=
            fun i j h => hBout i j (Or.inr h)
          by_cases hi2 : (i : ℕ) < 2
          · have hfi : ∀ a : Fin m, f a ≠ i := by
              intro a h
              have h1 := hfval a
              have h2 := congrArg Fin.val h
              omega
            by_cases hj2 : (j : ℕ) < 2
            · have hzi : i = z ∨ i = o := by
                by_cases h0 : (i : ℕ) = 0
                · left; exact Fin.ext (by rw [zval]; exact h0)
                · right; exact Fin.ext (by rw [oval]; omega)
              have hzj : j = z ∨ j = o := by
                by_cases h0 : (j : ℕ) = 0
                · left; exact Fin.ext (by rw [zval]; exact h0)
                · right; exact Fin.ext (by rw [oval]; omega)
              obtain ⟨hzz, hzo', hoz', hoo⟩ :=
                acf_canon_ce_first m x b_tail z o zval oval
              rcases hzi with hiz | hiz <;> rcases hzj with hjz | hjz
              · subst i; subst j
                exact (hMi z z hfi).trans ((hMa.1 z).trans hzz.symm)
              · subst i; subst j
                exact (hMi z o hfi).trans hzo'.symm
              · subst i; subst j
                have hMoz : M o z = -x := by
                  have hs := hMa.2 z o
                  have hMzo : M z o = x := hxdef.symm
                  rw [hMzo] at hs
                  linarith
                exact (hMi o z hfi).trans (hMoz.trans hoz'.symm)
              · subst i; subst j
                exact (hMi o o hfi).trans ((hMa.1 o).trans hoo.symm)
            · have hjne_o : j ≠ o := by
                intro h
                have h2 := congrArg Fin.val h
                rw [oval] at h2
                omega
              have hjne_z : j ≠ z := by
                intro h
                have h2 := congrArg Fin.val h
                rw [zval] at h2
                omega
              have hM0ij : M i j = 0 := by
                rcases out_mem i hfi with hiz | hio
                · rw [hiz]; exact hMr j hjne_o
                · rw [hio]; exact hMo j hjne_z
              rw [hMi i j hfi, hM0ij]
              exact (acf_canon_ce_mixed_r m _ i j hi2 (by omega)).symm
          · have hi2' : 2 ≤ (i : ℕ) := by omega
            by_cases hj2 : (j : ℕ) < 2
            · have hfj : ∀ a : Fin m, f a ≠ j := by
                intro a h
                have h1 := hfval a
                have h2 := congrArg Fin.val h
                omega
              have hine_z : i ≠ z := by
                intro h
                have h2 := congrArg Fin.val h
                rw [zval] at h2
                omega
              have hine_o : i ≠ o := by
                intro h
                have h2 := congrArg Fin.val h
                rw [oval] at h2
                omega
              have hM0ij : M i j = 0 := by
                rcases out_mem j hfj with hjz | hjo
                · rw [hjz]
                  have hMzi : M z i = 0 := hMr i hine_o
                  have hskew := hMa.2 z i
                  rw [hMzi] at hskew
                  linarith
                · rw [hjo]
                  have hMoi : M o i = 0 := hMo i hine_z
                  have hskew := hMa.2 o i
                  rw [hMoi] at hskew
                  linarith
              rw [hMj i j hfj, hM0ij]
              exact (acf_canon_ce_mixed_l m _ i j hi2' hj2).symm
            · have hi2' : 2 ≤ (i : ℕ) := by omega
              have hj2' : 2 ≤ (j : ℕ) := by omega
              let i' : Fin m := ⟨(i : ℕ) - 2, by have := i.isLt; omega⟩
              let j' : Fin m := ⟨(j : ℕ) - 2, by have := j.isLt; omega⟩
              have hfi : f i' = i := by
                apply Fin.ext
                rw [hfval]
                show (i : ℕ) - 2 + 2 = (i : ℕ)
                omega
              have hfj : f j' = j := by
                apply Fin.ext
                rw [hfval]
                show (j : ℕ) - 2 + 2 = (j : ℕ)
                omega
              calc B i j = B (f i') (f j') := by rw [hfi, hfj]
                _ = D i' j' := hBtail i' j'
                _ = canonicalEntry m b_tail i' j' := hDb i' j'
                _ = canonicalEntry (m + 2) (fun k => if k = 0 then x else b_tail (k - 1)) (f i') (f j') := by
                    rw [hfdef, acf_canon_ce_tail]
                    congr 1
                _ = canonicalEntry (m + 2) (fun k => if k = 0 then x else b_tail (k - 1)) i j := by rw [hfi, hfj]
        · push_neg at hAne
          refine ⟨A, fun _ => 0, ReachableByMatchedAdditions.refl A, ?_⟩
          intro i j
          rw [hAne i j]
          exact (acf_canon_ce_zero (m + 2) i j).symm
  exact main n A hA

/-- 18. Theorem: there are `E₁, …, E_w` of the form `E(n;p,q;s)` such that, with
`V = E₁ E₂ ⋯ E_w`, `Vᵀ A V` is the antisymmetric matrix of the canonical form. -/
theorem antisymmetric_diagonalizable_by_E (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) :
    ∃ (w : ℕ) (p q : Fin w → Fin n) (s : Fin w → ℤ) (b : ℕ → ℤ),
      (∀ k, p k ≠ q k) ∧
      (∀ i j : Fin n,
        (((List.ofFn fun k : Fin w => E n (p k) (q k) (s k)).prod)ᵀ * A *
          (List.ofFn fun k : Fin w => E n (p k) (q k) (s k)).prod) i j
          = canonicalEntry n b i j) := by
  obtain ⟨B, b, hreach, hB⟩ := antisymmetric_canonical_form n A hA
  obtain ⟨l, hl, hB_eq⟩ := acf_reachable_exists_list hreach
  obtain ⟨w, p, q, s, hpq, heq⟩ := acf_list_to_ofFn l hl
  refine ⟨w, p, q, s, b, hpq, ?_⟩
  intro i j
  rw [heq, ← hB_eq]
  exact hB i j

/-! ## The pfaffian -/
/-- The index in `Fin (m+1)` corresponding to `j` after deleting `i` from `Fin (m+2)`. -/
private def delQ {k : ℕ} (i j : Fin (k + 2)) : Fin (k + 1) :=
  ⟨if (j : ℕ) < (i : ℕ) then (j : ℕ) else (j : ℕ) - 1, by
    have := j.isLt
    split_ifs <;> omega⟩

private lemma delQ_val {m : ℕ} (i j : Fin (m + 2)) :
    (delQ i j).val = if (j : ℕ) < (i : ℕ) then (j : ℕ) else (j : ℕ) - 1 := rfl

private lemma delIdx_castSucc_val {n : ℕ} (x : Fin n) : x.castSucc.val = x.val := rfl
private lemma delIdx_succ_val {n : ℕ} (x : Fin n) : x.succ.val = x.val + 1 := rfl

private lemma succAbove_delQ {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j) :
    Fin.succAbove i (delQ i j) = j := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  apply Fin.ext
  rw [Fin.succAbove]
  by_cases h : (delQ i j).castSucc.val < i.val
  · rw [if_pos (Fin.lt_def.mpr h), delIdx_castSucc_val, delQ_val] at *
    split_ifs at * <;> omega
  · rw [if_neg (fun hc => h (Fin.lt_def.mp hc)), delIdx_castSucc_val, delIdx_succ_val, delQ_val] at *
    split_ifs at * <;> omega

/-- The increasing enumeration of `Fin (m+2)` with `i` and `j` removed. -/
private def delIdx {m : ℕ} (i j : Fin (m + 2)) (a : Fin m) : Fin (m + 2) :=
  Fin.succAbove i (Fin.succAbove (delQ i j) a)

private lemma delIdx_strictMono {m : ℕ} (i j : Fin (m + 2)) : StrictMono (delIdx i j) :=
  (Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)

private lemma delIdx_injective {m : ℕ} (i j : Fin (m + 2)) : Function.Injective (delIdx i j) :=
  (delIdx_strictMono i j).injective

private lemma delIdx_ne_left {m : ℕ} (i j : Fin (m + 2)) (_hij : i ≠ j) (a : Fin m) :
    delIdx i j a ≠ i := Fin.succAbove_ne _ _

private lemma delIdx_ne_right {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j) (a : Fin m) :
    delIdx i j a ≠ j := by
  intro h
  have h' : Fin.succAbove i (Fin.succAbove (delQ i j) a) = Fin.succAbove i (delQ i j) := by
    rw [succAbove_delQ i j hij]
    exact h
  exact Fin.succAbove_ne (delQ i j) a (Fin.succAbove_right_injective h')

private lemma delIdx_range {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j) :
    Set.range (delIdx i j) = {x : Fin (m + 2) | x ≠ i ∧ x ≠ j} := by
  ext x
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨delIdx_ne_left i j hij a, delIdx_ne_right i j hij a⟩
  · rintro ⟨hxi, hxj⟩
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hxi
    have hbq : b ≠ delQ i j := by
      intro h
      have hb' : x = Fin.succAbove i b := hb.symm
      rw [h, succAbove_delQ i j hij] at hb'
      exact hxj hb'
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hbq
    refine ⟨a, ?_⟩
    rw [delIdx, ha, hb]

private lemma delIdx_unique {m : ℕ} {i j : Fin (m + 2)} (hij : i ≠ j)
    (f : Fin m → Fin (m + 2)) (hf : StrictMono f)
    (hfr : Set.range f = {x : Fin (m + 2) | x ≠ i ∧ x ≠ j}) : f = delIdx i j := by
  apply (StrictMono.range_inj hf (delIdx_strictMono i j)).mp
  rw [hfr, delIdx_range i j hij]

private lemma delIdx_comm {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j) :
    delIdx i j = delIdx j i := by
  apply delIdx_unique hij.symm (delIdx i j) (delIdx_strictMono i j)
  rw [delIdx_range i j hij]
  ext x
  simp only [Set.mem_setOf_eq]
  tauto

/-- The matrix obtained from `A` by deleting rows and columns `i` and `j`. -/
def deleteIJ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (_hij : i ≠ j) :
    Matrix (Fin (n - 2)) (Fin (n - 2)) ℤ :=
  match n with
  | 0 => fun a => Fin.elim0 a
  | 1 => fun a => Fin.elim0 a
  | _ + 2 =>
    (A.submatrix (Fin.succAbove i) (Fin.succAbove i)).submatrix
      (Fin.succAbove (delQ i j)) (Fin.succAbove (delQ i j))

private lemma card_Iio_fin {N : ℕ} (y : Fin N) : (Finset.Iio y).card = (y : ℕ) := by
  have h : Finset.Iio y = Finset.univ.filter (fun i : Fin N => i < y) := by
    ext i
    simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h, Finset.card_filter]
  have hsum : ∑ i : Fin N, (if i < y then 1 else 0) =
      ∑ i : Fin N, (if (i : ℕ) < (y : ℕ) then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hc : i < y
    · rw [if_pos hc, if_pos (Fin.lt_def.mp hc)]
    · rw [if_neg hc, if_neg (fun hh => hc (Fin.lt_def.mpr hh))]
  rw [hsum, Fin.sum_univ_eq_sum_range (n := N) (fun i => if i < (y : ℕ) then 1 else 0)]
  have h2 : ∑ i ∈ Finset.range N, (if i < (y : ℕ) then (1 : ℕ) else 0) = (y : ℕ) := by
    rw [← Finset.card_filter]
    rw [show (Finset.range N).filter (fun i => i < (y : ℕ)) = Finset.range (y : ℕ) from
      Finset.ext (fun i => by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega)]
    simp
  rw [h2]

private lemma card_filter_lt_orderEmbOfFin {N k : ℕ} (s : Finset (Fin N)) (h : s.card = k)
    (a' : Fin k) : #(s.filter (fun i => i < s.orderEmbOfFin h a')) = (a' : ℕ) := by
  have hbij : s.filter (fun i => i < s.orderEmbOfFin h a') =
      (Finset.univ.filter (fun i : Fin k => i < a')).map (s.orderEmbOfFin h).toEmbedding := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨i, hi⟩ := (s.orderIsoOfFin h).surjective ⟨x, hx⟩
      refine ⟨i, ?_, ?_⟩
      · have h2 : s.orderEmbOfFin h i < s.orderEmbOfFin h a' := by
          rw [show s.orderEmbOfFin h i = ((s.orderIsoOfFin h i : {x // x ∈ s}) : Fin N) from rfl,
            congrArg Subtype.val hi]
          exact hlt
        exact (s.orderEmbOfFin h).lt_iff_lt.mp h2
      · exact congrArg Subtype.val hi
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(s.orderIsoOfFin h i).2, (s.orderEmbOfFin h).lt_iff_lt.mpr hi⟩
  rw [hbij, Finset.card_map]
  rw [show (Finset.univ.filter (fun i : Fin k => i < a')) = Finset.Iio a' from Finset.ext (fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio])]
  exact card_Iio_fin a'

private lemma card_filter_lt_val {N : ℕ} (j : Fin N) (y : Fin N) :
    #{i ∈ (Finset.univ \ {(⟨0, by have := j.isLt; omega⟩ : Fin N), j}) | i < y} =
      (y : ℕ) - #{i ∈ ({(⟨0, by have := j.isLt; omega⟩ : Fin N), j} : Finset (Fin N)) | i < y} := by
  have h1 : ({i ∈ (Finset.univ \ {(⟨0, by have := j.isLt; omega⟩ : Fin N), j}) | i < y}) =
      (Finset.Iio y) \ {(⟨0, by have := j.isLt; omega⟩ : Fin N), j} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Iio]
    tauto
  have h2 : (({(⟨0, by have := j.isLt; omega⟩ : Fin N), j} : Finset (Fin N)) ∩ Finset.Iio y) =
      {i ∈ ({(⟨0, by have := j.isLt; omega⟩ : Fin N), j} : Finset (Fin N)) | i < y} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_Iio]
  have h3 : (Finset.Iio y) \ ({(⟨0, by have := j.isLt; omega⟩ : Fin N), j} : Finset (Fin N)) =
      (Finset.Iio y) \ (({(⟨0, by have := j.isLt; omega⟩ : Fin N), j} : Finset (Fin N)) ∩ Finset.Iio y) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [h1, h3, Finset.card_sdiff Finset.inter_subset_right, card_Iio_fin]
  rw [← h2]

private lemma succAbove_double_val {N : ℕ} (j : Fin N) (hj : 0 < (j : ℕ)) (a' : Fin (N - 2)) :
    ((((⟨0, by have := j.isLt; omega⟩ : Fin N).succAbove
          ((Fin.cast (by omega : N - 1 = (N - 2) + 1)
            (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin (N - 1))).succAbove a')) : ℕ)) =
      (a' : ℕ) + 1 + if (a' : ℕ) + 1 < (j : ℕ) then 0 else 1 := by
  haveI : NeZero N := ⟨by omega⟩
  have h0 : (⟨0, by have := j.isLt; omega⟩ : Fin N) = 0 := Fin.ext rfl
  conv_lhs => rw [h0]
  have hp : (Fin.cast (by omega : N - 1 = (N - 2) + 1)
      (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin (N - 1))) = ⟨(j : ℕ) - 1, by omega⟩ :=
    Fin.ext rfl
  conv_lhs => rw [hp]
  by_cases hc : (a' : ℕ) + 1 < (j : ℕ)
  · rw [if_pos hc]
    have h1 : ((⟨(j : ℕ) - 1, by omega⟩ : Fin ((N - 2) + 1)).succAbove a') = a'.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp only [Fin.coe_castSucc]; omega)]
    conv_lhs => rw [h1]
    show (((0 : Fin N).succAbove a'.castSucc) : ℕ) = (a' : ℕ) + 1
    rw [show (0 : Fin N).succAbove a'.castSucc = a'.castSucc.succ from
      Fin.zero_succAbove a'.castSucc]
    simp
  · rw [if_neg hc]
    have h1 : ((⟨(j : ℕ) - 1, by omega⟩ : Fin ((N - 2) + 1)).succAbove a') = a'.succ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp only [Fin.coe_castSucc]; omega)]
    conv_lhs => rw [h1]
    show (((0 : Fin N).succAbove a'.succ) : ℕ) = (a' : ℕ) + 1 + 1
    rw [show (0 : Fin N).succAbove a'.succ = a'.succ.succ from
      Fin.zero_succAbove a'.succ]
    simp

private def bidx {N : ℕ} (j : Fin N) (hj : 0 < (j : ℕ)) (a' : Fin (N - 2)) : Fin N :=
  Fin.cast (by omega : (N - 2) + 1 + 1 = N)
    (((⟨0, by have := j.isLt; omega⟩ : Fin N).succAbove
      ((Fin.cast (by omega : N - 1 = (N - 2) + 1)
        (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin (N - 1))).succAbove a')))

private lemma bidx_val {N : ℕ} (j : Fin N) (hj : 0 < (j : ℕ)) (a' : Fin (N - 2)) :
    (bidx j hj a' : ℕ) = (a' : ℕ) + 1 + if (a' : ℕ) + 1 < (j : ℕ) then 0 else 1 :=
  succAbove_double_val j hj a'

private lemma count_bidx {N : ℕ} (j : Fin N) (hj : 0 < (j : ℕ)) (a' : Fin (N - 2)) :
    #{i ∈ (Finset.univ \ {(⟨0, by have := j.isLt; omega⟩ : Fin N), j}) | i < bidx j hj a'} = (a' : ℕ) := by
  haveI : NeZero N := ⟨by omega⟩
  rw [card_filter_lt_val, bidx_val j hj a']
  have hpair : ({(⟨0, by have := j.isLt; omega⟩ : Fin N), j} : Finset (Fin N)) =
      {(0 : Fin N), j} := by rw [show (⟨0, by have := j.isLt; omega⟩ : Fin N) = 0 from Fin.ext rfl]
  rw [hpair]
  have h0lt : (0 : Fin N) < bidx j hj a' := by
    rw [Fin.lt_def, bidx_val j hj a']
    by_cases hc : (a' : ℕ) + 1 < (j : ℕ)
    · rw [if_pos hc]
      exact Nat.succ_pos _
    · rw [if_neg hc]
      exact Nat.succ_pos _
  have hjlt : (j : Fin N) < bidx j hj a' ↔ ¬ (a' : ℕ) + 1 < (j : ℕ) := by
    constructor
    · intro h hc
      have hval : (j : ℕ) < (bidx j hj a' : ℕ) := h
      rw [bidx_val j hj a'] at hval
      by_cases hc' : (a' : ℕ) + 1 < (j : ℕ)
      · rw [if_pos hc'] at hval
        omega
      · exact hc' hc
    · intro hc
      show (j : ℕ) < (bidx j hj a' : ℕ)
      rw [bidx_val j hj a']
      by_cases hc' : (a' : ℕ) + 1 < (j : ℕ)
      · rw [if_pos hc'] at *
        omega
      · rw [if_neg hc']
        omega
  have hne : (0 : Fin N) ≠ j := by
    intro h
    exact hj.ne' (by simpa using (congrArg Fin.val h).symm)
  have hset : ({(0 : Fin N), j} ∩ Finset.Iio (bidx j hj a')) =
      if (a' : ℕ) + 1 < (j : ℕ) then {(0 : Fin N)} else {(0 : Fin N), j} := by
    ext x
    by_cases hc : (a' : ℕ) + 1 < (j : ℕ)
    · rw [if_pos hc]
      simp only [Finset.mem_inter, Finset.mem_Iio, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hlt⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rfl
        · exact absurd hlt (fun h => by rw [hjlt] at h; exact h hc)
      · intro hx
        rw [hx]
        exact ⟨Finset.mem_insert_self _ _, h0lt⟩
    · rw [if_neg hc]
      simp only [Finset.mem_inter, Finset.mem_Iio, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, _⟩
        exact hx
      · intro hx
        exact ⟨hx, hx.elim (fun h => by rw [h]; exact h0lt) (fun h => by rw [h]; exact (hjlt).mpr hc)⟩
  rw [show ({(0 : Fin N), j} : Finset (Fin N)).filter (fun i => i < bidx j hj a') =
      ({(0 : Fin N), j} ∩ Finset.Iio (bidx j hj a')) from Finset.ext (fun x => by
        simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Iio])]
  rw [hset]
  split_ifs
  · simp
  · rw [Finset.card_pair hne]
    omega


/-- The increasing enumeration of the complement of `{0, j}`. -/
private def compEmb {N : ℕ} (j : Fin N) (h : (Finset.univ \ {(⟨0, by have := j.isLt; omega⟩ : Fin N), j}).card = N - 2) :
    Fin (N - 2) → Fin N :=
  (Finset.univ \ {(⟨0, by have := j.isLt; omega⟩ : Fin N), j}).orderEmbOfFin h

private lemma card_compl {N : ℕ} (j : Fin N) (hj : 0 < (j : ℕ)) :
    (Finset.univ \ {(⟨0, by have := j.isLt; omega⟩ : Fin N), j}).card = N - 2 := by
  have hne : (⟨0, by have := j.isLt; omega⟩ : Fin N) ≠ j := by
    intro h
    exact hj.ne' (by rw [← h])
  have h2 : ({(⟨0, by have := j.isLt; omega⟩ : Fin N), j} : Finset (Fin N)).card = 2 :=
    Finset.card_pair hne
  have h := Finset.card_sdiff (s := ({(⟨0, by have := j.isLt; omega⟩ : Fin N), j} : Finset (Fin N)))
    (t := Finset.univ) (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_fin, h2] at h
  omega

private lemma orderEmbOfFin_proof_irrel {N k : ℕ} (s : Finset (Fin N)) (h1 h2 : s.card = k) :
    s.orderEmbOfFin h1 = s.orderEmbOfFin h2 :=
  Finset.orderEmbOfFin_unique' h2 (fun x => Finset.orderEmbOfFin_mem s h1 x)

private lemma compEmb_eq {N : ℕ} (j : Fin N) (hj : 0 < (j : ℕ)) (hcard : (Finset.univ \
    {(⟨0, by have := j.isLt; omega⟩ : Fin N), j}).card = N - 2) (a' : Fin (N - 2)) :
    compEmb j hcard a' = (Finset.univ \ {(⟨0, by have := j.isLt; omega⟩ : Fin N), j}).orderEmbOfFin
      hcard a' := by
  show (Finset.univ \ {(⟨0, by have := j.isLt; omega⟩ : Fin N), j}).orderEmbOfFin (card_compl j hj) a' = _
  exact DFunLike.congr_fun (orderEmbOfFin_proof_irrel _ _ hcard) a'

-- the double `succAbove` used by `deleteIJ` is strictly monotone
private lemma strictMono_cidx {n : ℕ} (j : Fin (n+2)) :
    StrictMono (fun a' : Fin ((n+2) - 2) =>
      delIdx (m := n) (⟨0, by have := j.isLt; omega⟩ : Fin (n+2)) j a') :=
  delIdx_strictMono _ _

-- the double `succAbove` used by `deleteIJ` lands in the complement of `{0, j}`
private lemma mem_cidx {n : ℕ} (j : Fin (n+2)) (hj : 0 < (j : ℕ)) (a' : Fin ((n+2) - 2)) :
    delIdx (m := n) (⟨0, by have := j.isLt; omega⟩ : Fin (n+2)) j a' ∈
      (Finset.univ \ {(⟨0, by have := j.isLt; omega⟩ : Fin (n+2)), j}) := by
  have h0j : (⟨0, by have := j.isLt; omega⟩ : Fin (n+2)) ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_mk] at hv
    omega
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact not_or.mpr ⟨delIdx_ne_left _ _ h0j _, delIdx_ne_right _ _ h0j _⟩

/-- `deleteIJ A 0 j` is the submatrix of `A` on the complement of `{0, j}`,
indexed increasingly (stated with the size `n + 2` explicit). -/
private lemma deleteIJ_eq_submatrix {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (j : Fin (n + 2))
    (hj : 0 < (j : ℕ)) :
    deleteIJ A ⟨0, by omega⟩ j (by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_zero] at this
      omega) =
    A.submatrix (compEmb j (card_compl j hj)) (compEmb j (card_compl j hj)) := by
  ext a' b'
  rw [deleteIJ.eq_def]
  simp only [Matrix.submatrix_apply]
  congr 2
  · -- row index
    have hcard := card_compl j hj
    have h := congrFun (Finset.orderEmbOfFin_unique hcard (fun x => mem_cidx j hj x)
      (strictMono_cidx j)) a'
    exact h.trans (compEmb_eq j hj hcard a').symm
  · -- column index
    have hcard := card_compl j hj
    have h := congrFun (Finset.orderEmbOfFin_unique hcard (fun x => mem_cidx j hj x)
      (strictMono_cidx j)) b'
    exact h.trans (compEmb_eq j hj hcard b').symm


/-! ## Counting the crossings of a fixed-point-free involution -/

section
variable {n : ℕ}

private def complFinset (j : Fin (n + 2)) : Finset (Fin (n + 2)) :=
  Finset.univ \ {(⟨0, by omega⟩ : Fin (n + 2)), j}

private lemma mem_complFinset {j x : Fin (n + 2)} :
    x ∈ complFinset j ↔ x ≠ ⟨0, by omega⟩ ∧ x ≠ j := by
  simp only [complFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_univ, true_and, not_or]

private lemma card_complFinset (j : Fin (n + 2)) (hj : 0 < (j : ℕ)) :
    (complFinset j).card = n + 2 - 2 := by
  have hne : (⟨0, by omega⟩ : Fin (n + 2)) ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_mk] at this
    omega
  have h2 : ({(⟨0, by omega⟩ : Fin (n + 2)), j} : Finset (Fin (n + 2))).card = 2 :=
    Finset.card_pair hne
  have h := Finset.card_sdiff (s := ({(⟨0, by omega⟩ : Fin (n + 2)), j} : Finset (Fin (n + 2))))
    (t := Finset.univ) (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_fin, h2] at h
  exact h

/-- The increasing enumeration of the complement of `{0, j}`, as an equivalence
to the subtype `{y // y ∈ complFinset j}`. -/
private noncomputable def compEquiv (j : Fin (n + 2)) (hj : 0 < (j : ℕ)) :
    Fin (n + 2 - 2) ≃ {y : Fin (n + 2) // y ∈ complFinset j} :=
  ((Finset.orderIsoOfFin (complFinset j) (card_complFinset j hj))).toEquiv

private lemma compEquiv_lt_iff {j : Fin (n + 2)} {hj : 0 < (j : ℕ)}
    (a b : Fin (n + 2 - 2)) : compEquiv j hj a < compEquiv j hj b ↔ a < b :=
  (Finset.orderIsoOfFin (complFinset j) (card_complFinset j hj)).lt_iff_lt

private lemma compEquiv_symm_lt_iff {j : Fin (n + 2)} {hj : 0 < (j : ℕ)} (a b : Fin (n + 2))
    (ha : a ∈ complFinset j) (hb : b ∈ complFinset j) :
    ((compEquiv j hj).symm ⟨a, ha⟩ : Fin (n + 2 - 2)) < (compEquiv j hj).symm ⟨b, hb⟩ ↔ a < b := by
  rw [← compEquiv_lt_iff]
  show (compEquiv j hj ((compEquiv j hj).symm ⟨a, ha⟩) : Fin (n + 2)) <
      (compEquiv j hj ((compEquiv j hj).symm ⟨b, hb⟩) : Fin (n + 2)) ↔ a < b
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The complement of `{0, j}` is closed under an involution `σ` with `σ 0 = j`. -/
private lemma compl_iff (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j)
    (x : Fin (n + 2)) :
    (x ∈ complFinset j) ↔ (σ x ∈ complFinset j) := by
  have hz : σ j = ⟨0, by omega⟩ := by rw [← hσ0, hσ]
  rw [mem_complFinset, mem_complFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro h
      exact h2 (by rw [← hσ x, h]; exact hσ0)
    · intro h
      exact h1 (by rw [← hσ x, h]; exact hz)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro h
      exact h2 (by rw [h]; exact hσ0)
    · intro h
      exact h1 (by rw [h]; exact hz)
/-- The conjugate involution `τ = e⁻¹ ∘ σ ∘ e` on `Fin (n - 2)`. -/
private noncomputable def conjPerm (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j) :
    Equiv.Perm (Fin (n + 2 - 2)) :=
  (compEquiv j hj).symm.permCongr
    (@Equiv.Perm.subtypePerm (Fin (n + 2)) (fun y => y ∈ complFinset j)
      σ (fun x => (compl_iff j hj σ hσ hσ0 x).symm))

private lemma conjPerm_apply (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j)
    (x : Fin (n + 2 - 2)) :
    (compEquiv j hj (conjPerm j hj σ hσ hσ0 x) : Fin (n + 2)) = σ (compEquiv j hj x : Fin (n + 2)) := by
  simp only [conjPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.subtypePerm_apply,
    Equiv.symm_symm]
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private lemma conjPerm_lt_iff (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j)
    (x : Fin (n + 2 - 2)) :
    x < conjPerm j hj σ hσ hσ0 x ↔ (compEquiv j hj x : Fin (n + 2)) < σ (compEquiv j hj x) := by
  have h := compEquiv_lt_iff (j := j) (hj := hj) x (conjPerm j hj σ hσ hσ0 x)
  have h2 : (compEquiv j hj (conjPerm j hj σ hσ hσ0 x) : Fin (n + 2)) =
      σ (compEquiv j hj x : Fin (n + 2)) := conjPerm_apply j hj σ hσ hσ0 x
  have h3 : ((compEquiv j hj x : Fin (n + 2)) < (compEquiv j hj (conjPerm j hj σ hσ hσ0 x) : Fin (n + 2))) ↔
      ((compEquiv j hj x : Fin (n + 2)) < σ (compEquiv j hj x : Fin (n + 2))) := by
    rw [h2]
  exact h.symm.trans h3

/-- The number of crossings of a fixed-point-free involution: pairs of arcs
`(a, σ a)`, `(c, σ c)` with `a < c < σ a < σ c`. -/
private def crossNum (σ : Equiv.Perm (Fin n)) : ℕ :=
  (((Finset.univ.filter (fun i => i < σ i)) ×ˢ (Finset.univ.filter (fun i => i < σ i))).filter
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.1 < σ p.2)).card

/-- The crossing pairs of `σ`, as a finset of ordered pairs. -/
private def crossPairs (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  ((Finset.univ.filter (fun i => i < σ i)) ×ˢ (Finset.univ.filter (fun i => i < σ i))).filter
    (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.1 < σ p.2)

private lemma crossNum_eq_card (σ : Equiv.Perm (Fin n)) : crossNum σ = (crossPairs σ).card := rfl

private lemma mem_crossPairs_iff {N : ℕ} {σ : Equiv.Perm (Fin N)} {p : Fin N × Fin N} :
    p ∈ crossPairs σ ↔
      p.1 < σ p.1 ∧ p.2 < σ p.2 ∧ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.1 < σ p.2 := by
  rw [crossPairs, Finset.mem_filter, Finset.mem_product]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- The points in `(0, j)` that are paired outside `(0, j)`. -/
private def Kset (σ : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2)) : Finset (Fin (n + 2)) :=
  Finset.univ.filter (fun c => 0 < c ∧ c < j ∧ j < σ c)

private lemma mem_Kset {σ : Equiv.Perm (Fin (n + 2))} {j c : Fin (n + 2)} :
    c ∈ Kset σ j ↔ 0 < c ∧ c < j ∧ j < σ c := by
  simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Crossing pairs whose entries avoid `{0, j}`. -/
private def crossAvoid (σ : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2)) :
    Finset (Fin (n + 2) × Fin (n + 2)) :=
  (crossPairs σ).filter (fun p => p.1 ∈ complFinset j ∧ p.2 ∈ complFinset j)

/-- Crossing pairs with an entry in `{0, j}`. -/
private def crossZero (σ : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2)) :
    Finset (Fin (n + 2) × Fin (n + 2)) :=
  (crossPairs σ).filter (fun p => ¬ (p.1 ∈ complFinset j ∧ p.2 ∈ complFinset j))

private lemma crossPairs_split (σ : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2)) :
    crossPairs σ = crossAvoid σ j ∪ crossZero σ j := by
  rw [crossAvoid, crossZero, Finset.filter_union_filter_neg_eq]

/-- The complement enumeration as an embedding of pairs. -/
private noncomputable def pairEmb (j : Fin (n + 2)) (hj : 0 < (j : ℕ)) :
    (Fin (n + 2 - 2) × Fin (n + 2 - 2)) ↪ (Fin (n + 2) × Fin (n + 2)) where
  toFun p := ((compEquiv j hj p.1 : Fin (n + 2)), (compEquiv j hj p.2 : Fin (n + 2)))
  inj' := by
    intro p q h
    have h1 : (compEquiv j hj p.1 : Fin (n + 2)) = (compEquiv j hj q.1 : Fin (n + 2)) :=
      congrArg Prod.fst h
    have h2 : (compEquiv j hj p.2 : Fin (n + 2)) = (compEquiv j hj q.2 : Fin (n + 2)) :=
      congrArg Prod.snd h
    exact Prod.ext ((compEquiv j hj).injective (Subtype.ext h1))
      ((compEquiv j hj).injective (Subtype.ext h2))

private lemma conjPerm_symm {j : Fin (n + 2)} {hj : 0 < (j : ℕ)}
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j)
    (a : Fin (n + 2)) (ha : a ∈ complFinset j) :
    conjPerm j hj σ hσ hσ0 ((compEquiv j hj).symm ⟨a, ha⟩) =
      (compEquiv j hj).symm ⟨σ a, (compl_iff j hj σ hσ hσ0 a).mp ha⟩ := by
  apply (compEquiv j hj).injective
  apply Subtype.ext
  show (compEquiv j hj (conjPerm j hj σ hσ hσ0 ((compEquiv j hj).symm ⟨a, ha⟩)) : Fin (n + 2)) =
    (compEquiv j hj ((compEquiv j hj).symm ⟨σ a, (compl_iff j hj σ hσ hσ0 a).mp ha⟩) : Fin (n + 2))
  rw [conjPerm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma conjPerm_symm_lt_symm {j : Fin (n + 2)} {hj : 0 < (j : ℕ)}
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j)
    (a c : Fin (n + 2)) (ha : a ∈ complFinset j) (hc : c ∈ complFinset j) :
    ((compEquiv j hj).symm ⟨c, hc⟩ : Fin (n + 2 - 2)) <
        conjPerm j hj σ hσ hσ0 ((compEquiv j hj).symm ⟨a, ha⟩) ↔ c < σ a := by
  rw [conjPerm_symm]
  have h := compEquiv_symm_lt_iff (j := j) (hj := hj) c (σ a) hc ((compl_iff j hj σ hσ hσ0 a).mp ha)
  exact h

private lemma conjPerm_symm_lt_conjPerm_symm {j : Fin (n + 2)} {hj : 0 < (j : ℕ)}
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j)
    (a c : Fin (n + 2)) (ha : a ∈ complFinset j) (hc : c ∈ complFinset j) :
    conjPerm j hj σ hσ hσ0 ((compEquiv j hj).symm ⟨a, ha⟩) <
        conjPerm j hj σ hσ hσ0 ((compEquiv j hj).symm ⟨c, hc⟩) ↔ σ a < σ c := by
  rw [conjPerm_symm, conjPerm_symm]
  exact compEquiv_symm_lt_iff _ _ _ _
/-- The fixed-point-free involutions of `Fin n`, as a subtype. -/
private abbrev FpfInvol (n : ℕ) :=
  {σ : Equiv.Perm (Fin n) // (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i)}
private abbrev FpfInvolJ (m : ℕ) (j : Fin m) :=
  {σ : Equiv.Perm (Fin m) // (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧ σ ⟨0, j.pos⟩ = j}
 
/-- `conjPerm` is an involution. -/
private lemma conjPerm_invol {n : ℕ} (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j)
    (x : Fin (n + 2 - 2)) :
    conjPerm j hj σ hσ hσ0 (conjPerm j hj σ hσ hσ0 x) = x := by
  have h1 : (compEquiv j hj (conjPerm j hj σ hσ hσ0 x) : Fin (n + 2)) =
      σ (compEquiv j hj x : Fin (n + 2)) := conjPerm_apply j hj σ hσ hσ0 x
  have h2 : (compEquiv j hj (conjPerm j hj σ hσ hσ0 (conjPerm j hj σ hσ hσ0 x)) : Fin (n + 2)) =
      σ (compEquiv j hj (conjPerm j hj σ hσ hσ0 x) : Fin (n + 2)) :=
    conjPerm_apply j hj σ hσ hσ0 (conjPerm j hj σ hσ hσ0 x)
  apply (compEquiv j hj).injective
  apply Subtype.ext
  exact h2.trans ((congrArg σ h1).trans (hσ _))

/-- `conjPerm` has no fixed points. -/
private lemma conjPerm_ne {n : ℕ} (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j)
    (hfp : ∀ i, σ i ≠ i) (x : Fin (n + 2 - 2)) :
    conjPerm j hj σ hσ hσ0 x ≠ x := by
  intro h
  apply hfp (compEquiv j hj x : Fin (n + 2))
  exact (conjPerm_apply j hj σ hσ hσ0 x).symm.trans
    (congrArg (fun y => (compEquiv j hj y : Fin (n + 2))) h)

/-- The swap exchanges `0` and `j` with the complement. -/
private lemma swap_mem_compl_iff (j : Fin (n + 2)) (hj : 0 < (j : ℕ)) (y : Fin (n + 2)) :
    (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) j) y ∈ complFinset j ↔ y ∈ complFinset j := by
  have hz : (⟨0, by omega⟩ : Fin (n + 2)) ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_mk] at this
    omega
  have hmem : ∀ z : Fin (n + 2),
      z ∈ complFinset j ↔ ¬ z ∈ ({⟨0, by omega⟩, j} : Finset (Fin (n + 2))) := by
    intro z
    rw [mem_complFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
  have hpair : ∀ z : Fin (n + 2), z ∈ ({⟨0, by omega⟩, j} : Finset (Fin (n + 2))) ↔
      (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) j) z ∈
        ({⟨0, by omega⟩, j} : Finset (Fin (n + 2))) := by
    intro z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · right; exact Equiv.swap_apply_left _ _
      · left; exact Equiv.swap_apply_right _ _
    · rintro (h | h)
      · right
        have h' := congrArg (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) j) h
        simpa [Equiv.swap_apply_self] using h'
      · left
        have h' := congrArg (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) j) h
        simpa [Equiv.swap_apply_self] using h'
  rw [hmem, hmem]
  exact (hpair y).not.symm

/-- The inverse reindexing of `conjPerm`: `σ = s ∘ e ∘ τ ∘ e⁻¹`, where `s` is
the swap of `0` and `j` on the complement of `{0, j}`. -/
private noncomputable def invConjPerm (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (τ : Equiv.Perm (Fin (n + 2 - 2))) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.Perm.subtypeCongr ((compEquiv j hj).permCongr τ)
    (@Equiv.Perm.subtypePerm (Fin (n + 2)) (fun y => ¬ y ∈ complFinset j)
      (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) j)
      (fun y => not_congr (swap_mem_compl_iff j hj y)))

/-- Value of the inverse reindexing on the complement. -/
private lemma invConjPerm_apply_compl (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (τ : Equiv.Perm (Fin (n + 2 - 2))) (a : Fin (n + 2)) (ha : a ∈ complFinset j) :
    invConjPerm j hj τ a = compEquiv j hj (τ ((compEquiv j hj).symm ⟨a, ha⟩)) := by
  rw [invConjPerm, Equiv.Perm.subtypeCongr.left_apply _ _ ha]
  rfl

/-- The inverse reindexing sends `0` to `j`. -/
private lemma invConjPerm_zero (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (τ : Equiv.Perm (Fin (n + 2 - 2))) :
    invConjPerm j hj τ ⟨0, by omega⟩ = j := by
  have h0 : ¬ (⟨0, by omega⟩ : Fin (n + 2)) ∈ complFinset j := by
    rw [mem_complFinset]
    exact fun h => h.1 rfl
  rw [invConjPerm, Equiv.Perm.subtypeCongr.right_apply _ _ h0]
  exact Equiv.swap_apply_left _ _

/-- The inverse reindexing is a fixed-point-free involution when `τ` is. -/
private lemma invConjPerm_invol (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (τ : Equiv.Perm (Fin (n + 2 - 2))) (hτ : ∀ i, τ (τ i) = i) :
    ∀ i, invConjPerm j hj τ (invConjPerm j hj τ i) = i := by
  intro i
  by_cases hi : i ∈ complFinset j
  · have hi' : invConjPerm j hj τ i ∈ complFinset j := by
      rw [invConjPerm_apply_compl j hj τ i hi]
      exact (compEquiv j hj _).2
    have hval : invConjPerm j hj τ i = compEquiv j hj (τ ((compEquiv j hj).symm ⟨i, hi⟩)) :=
      invConjPerm_apply_compl j hj τ i hi
    have hval2 : invConjPerm j hj τ (invConjPerm j hj τ i) =
        compEquiv j hj (τ ((compEquiv j hj).symm ⟨invConjPerm j hj τ i, hi'⟩)) :=
      invConjPerm_apply_compl j hj τ _ hi'
    have e1 : ((compEquiv j hj).symm ⟨invConjPerm j hj τ i, hi'⟩ : Fin (n + 2 - 2)) =
        τ ((compEquiv j hj).symm ⟨i, hi⟩) := by
      apply (compEquiv j hj).injective
      apply Subtype.ext
      have hL : (compEquiv j hj ((compEquiv j hj).symm ⟨invConjPerm j hj τ i, hi'⟩) : Fin (n + 2)) =
          invConjPerm j hj τ i :=
        congrArg Subtype.val ((compEquiv j hj).apply_symm_apply ⟨invConjPerm j hj τ i, hi'⟩)
      have hR : (compEquiv j hj (τ ((compEquiv j hj).symm ⟨i, hi⟩)) : Fin (n + 2)) =
          invConjPerm j hj τ i := hval.symm
      rw [hL, hR]
    rw [hval2, e1]
    simp only [hτ]
    show (compEquiv j hj ((compEquiv j hj).symm ⟨i, hi⟩) : Fin (n + 2)) = i
    exact congrArg Subtype.val ((compEquiv j hj).apply_symm_apply ⟨i, hi⟩)
  · have hval : invConjPerm j hj τ i = (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) j) i := by
      rw [invConjPerm, Equiv.Perm.subtypeCongr.right_apply _ _ hi]
      rfl
    have hi' : ¬ invConjPerm j hj τ i ∈ complFinset j := by
      rw [hval]
      exact swap_mem_compl_iff j hj i |>.not |>.mpr hi
    have hval2 : invConjPerm j hj τ (invConjPerm j hj τ i) =
        (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) j) (invConjPerm j hj τ i) := by
      show ((Equiv.Perm.subtypeCongr ((compEquiv j hj).permCongr τ)
        (@Equiv.Perm.subtypePerm (Fin (n + 2)) (fun y => ¬ y ∈ complFinset j)
          (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) j)
          (fun y => not_congr (swap_mem_compl_iff j hj y)))) (invConjPerm j hj τ i)) = _
      rw [Equiv.Perm.subtypeCongr.right_apply _ _ hi']
      rfl
    rw [hval2, hval, Equiv.swap_apply_self]
/-- The inverse reindexing has no fixed points when `τ` has none. -/
private lemma invConjPerm_ne (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (τ : Equiv.Perm (Fin (n + 2 - 2))) (hτ : ∀ i, τ i ≠ i) :
    ∀ i, invConjPerm j hj τ i ≠ i := by
  intro i
  by_cases hi : i ∈ complFinset j
  · rw [invConjPerm_apply_compl j hj τ i hi]
    intro h
    apply hτ ((compEquiv j hj).symm ⟨i, hi⟩)
    apply (compEquiv j hj).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    exact h
  · have hval : invConjPerm j hj τ i = (Equiv.swap (⟨0, by omega⟩ : Fin (n + 2)) j) i := by
      rw [invConjPerm, Equiv.Perm.subtypeCongr.right_apply _ _ hi]
      rfl
    rw [hval]
    rw [Equiv.swap_apply_ne_self_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have := congrArg Fin.val h0
      simp only [Fin.val_zero, Fin.val_mk] at this
      omega
    · by_contra hc
      push_neg at hc
      exact hi (by rw [mem_complFinset]; exact ⟨hc.1, hc.2⟩)

/-- Conjugating the inverse reindexing gives back `τ`. -/
private lemma conjPerm_invConjPerm (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (τ : Equiv.Perm (Fin (n + 2 - 2))) (hτ : ∀ i, τ (τ i) = i) :
    conjPerm j hj (invConjPerm j hj τ) (invConjPerm_invol j hj τ hτ)
      (invConjPerm_zero j hj τ) = τ := by
  apply Equiv.ext
  intro x
  have hx : ((compEquiv j hj x : Fin (n + 2)) ∈ complFinset j) := (compEquiv j hj x).2
  have h1 : (compEquiv j hj (conjPerm j hj (invConjPerm j hj τ) (invConjPerm_invol j hj τ hτ)
      (invConjPerm_zero j hj τ) x) : Fin (n + 2)) =
      invConjPerm j hj τ (compEquiv j hj x) :=
    conjPerm_apply j hj _ _ _ x
  have h2 : invConjPerm j hj τ (compEquiv j hj x) =
      compEquiv j hj (τ ((compEquiv j hj).symm ⟨compEquiv j hj x, hx⟩)) :=
    invConjPerm_apply_compl j hj τ _ hx
  have h3 : ((compEquiv j hj).symm ⟨compEquiv j hj x, hx⟩ : Fin (n + 2 - 2)) = x :=
    (compEquiv j hj).symm_apply_apply x
  have hkey : (compEquiv j hj (conjPerm j hj (invConjPerm j hj τ) (invConjPerm_invol j hj τ hτ)
      (invConjPerm_zero j hj τ) x) : Fin (n + 2)) = compEquiv j hj (τ x) := by
    rw [h1, h2, h3]
  exact (compEquiv j hj).injective (Subtype.ext hkey)

end

/-! ## The involution bijection -/

noncomputable def pairComplementEquiv {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0) :
    {i : Fin n // i ≠ ⟨0, by omega⟩ ∧ i ≠ j} ≃ Fin (n - 2) := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ j := by
    intro h
    exact hj (by rw [← h])
  have hc : (Finset.univ \ {⟨0, by omega⟩, j}).card = n - 2 := by
    have h2 : ({⟨0, by omega⟩, j} : Finset (Fin n)).card = 2 := Finset.card_pair hne
    have h := Finset.card_sdiff (s := ({⟨0, by omega⟩, j} : Finset (Fin n))) (t := Finset.univ) (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin, h2] at h
    exact h.trans (by omega)
  have hmem : ∀ i : Fin n, i ∈ (Finset.univ \ {⟨0, by omega⟩, j}) ↔ i ≠ ⟨0, by omega⟩ ∧ i ≠ j := by
    intro i
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, not_or]
  exact (Equiv.subtypeEquivRight hmem).symm.trans
    ((Finset.orderIsoOfFin (Finset.univ \ {⟨0, by omega⟩, j}) hc).toEquiv.symm.trans
      (finCongr (by simp [Fintype.card_fin])))

/-- `σ` with `σ z = j` (an involution) maps the complement of `{z, j}` into
itself. -/
private lemma maps_complement {n : ℕ} (j z : Fin n)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i)
    (h0 : σ z = j) (i : Fin n) (hi : i ≠ z ∧ i ≠ j) :
    σ i ≠ z ∧ σ i ≠ j := by
  constructor
  · intro h
    apply hi.1
    have h1 : i = j := by rw [← hinv i, h, h0]
    exact absurd h1 hi.2
  · intro h
    apply hi.1
    have h2 : σ (σ i) = σ j := congrArg σ h
    rw [hinv i] at h2
    have h3 : σ j = z := by rw [← h0, hinv]
    exact h2.trans h3

/-- Applying an involution to a point outside the fixed set `{z, j}` stays
outside it, in the exact form needed by `subtypePerm`. -/
private lemma subtype_iff {n : ℕ} (j z : Fin n)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i)
    (h0 : σ z = j) (x : Fin n) :
    (fun x => x ≠ z ∧ x ≠ j) (σ x) ↔ x ≠ z ∧ x ≠ j := by
  constructor
  · intro h
    have h' : σ x ≠ z ∧ σ x ≠ j := h
    have h2 := maps_complement j z σ hinv h0 (σ x) h'
    rwa [hinv x] at h2
  · intro h
    exact maps_complement j z σ hinv h0 x h

/-- Conjugating by the complement equivalence gives the involution bijection. -/
noncomputable def involPerm {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i) (h0 : σ ⟨0, by omega⟩ = j) :
    Equiv.Perm (Fin (n - 2)) :=
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero (by rintro rfl; exact hj (Fin.elim0 j))⟩
  have hz : z = ⟨0, by omega⟩ := Fin.ext rfl
  have h0' : σ z = j := by rw [hz]; exact h0
  (pairComplementEquiv j hj).permCongr
    (@Equiv.Perm.subtypePerm (Fin n) (fun x => x ≠ z ∧ x ≠ j) σ (subtype_iff j z σ hinv h0'))

private noncomputable def mySymmPerm {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0)
    (τ : Equiv.Perm (Fin (n - 2))) : Equiv.Perm {i : Fin n // i ≠ ⟨0, by have := j.isLt; omega⟩ ∧ i ≠ j} :=
  (pairComplementEquiv j hj).symm.permCongr τ

private lemma permCongr_invol {α β : Type} (e : α ≃ β) (f : Equiv.Perm α) (hf : ∀ x, f (f x) = x) :
    ∀ x, (e.permCongr f) ((e.permCongr f) x) = x := by
  intro x
  simp only [Equiv.permCongr_apply]
  rw [show e.symm (e (f (e.symm x))) = f (e.symm x) from e.symm_apply_apply _]
  rw [hf, e.apply_symm_apply]

private def mySub {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i) (h0 : σ ⟨0, by omega⟩ = j) :
    Equiv.Perm {x : Fin n // x ≠ ⟨0, by have := j.isLt; omega⟩ ∧ x ≠ j} :=
  Equiv.Perm.subtypePerm σ (p := fun x => x ≠ ⟨0, by have := j.isLt; omega⟩ ∧ x ≠ j)
    (fun x => subtype_iff j ⟨0, by have := j.isLt; omega⟩ σ hinv h0 x)

private lemma mySub_invol {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i) (h0 : σ ⟨0, by omega⟩ = j) :
    ∀ x, mySub j hj σ hinv h0 (mySub j hj σ hinv h0 x) = x := by
  intro x
  have hx := hinv (x : Fin n)
  exact Subtype.ext hx

private lemma involPerm_invol {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i) (h0 : σ ⟨0, by omega⟩ = j) :
    ∀ i, involPerm j hj σ hinv h0 (involPerm j hj σ hinv h0 i) = i := by
  have h := permCongr_invol (pairComplementEquiv j hj) (mySub j hj σ hinv h0)
    (mySub_invol j hj σ hinv h0)
  exact h

/-- The involution `σ` with `σ z = j` restricted to the complement, as a
permutation of the complement subtype. -/
private noncomputable def compPerm {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i) (h0 : σ ⟨0, by omega⟩ = j) :
    Equiv.Perm {x : Fin n // x ≠ ⟨0, by have := j.isLt; omega⟩ ∧ x ≠ j} :=
  @Equiv.Perm.subtypePerm (Fin n) (fun x => x ≠ ⟨0, by have := j.isLt; omega⟩ ∧ x ≠ j) σ
    (subtype_iff j ⟨0, by have := j.isLt; omega⟩ σ hinv h0)

private lemma compPerm_invol {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i) (h0 : σ ⟨0, by omega⟩ = j) :
    ∀ x, compPerm j hj σ hinv h0 (compPerm j hj σ hinv h0 x) = x := by
  intro x
  have hx := hinv (x : Fin n)
  exact Subtype.ext hx

private noncomputable def involPerm2 {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i) (h0 : σ ⟨0, by omega⟩ = j) :
    Equiv.Perm (Fin (n - 2)) :=
  (pairComplementEquiv j hj).permCongr (compPerm j hj σ hinv h0)

private lemma involPerm2_invol {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hinv : ∀ i, σ (σ i) = i) (h0 : σ ⟨0, by omega⟩ = j) :
    ∀ i, involPerm2 j hj σ hinv h0 (involPerm2 j hj σ hinv h0 i) = i :=
  permCongr_invol _ _ (compPerm_invol j hj σ hinv h0)

private lemma permCongr_symm_apply' {α β : Type} (e : α ≃ β) (p : Equiv.Perm β) (x : α) :
    e ((e.permCongr.symm p) x) = p (e x) := by
  rw [Equiv.permCongr_symm_apply, e.apply_symm_apply]

private lemma permCongr_symm_invol' {α β : Type} (e : α ≃ β) (p : Equiv.Perm β)
    (h : ∀ y, p (p y) = y) : ∀ y, (e.permCongr.symm p) ((e.permCongr.symm p) y) = y := by
  intro y
  apply e.injective
  rw [permCongr_symm_apply', permCongr_symm_apply', h]

private lemma subtypeCongr_invol {α : Type} {p : α → Prop} [DecidablePred p]
    {ep : Equiv.Perm {a // p a}} {en : Equiv.Perm {a // ¬p a}}
    (hep : ∀ x, ep (ep x) = x) (hen : ∀ x, en (en x) = x) :
    ∀ x, (ep.subtypeCongr en) ((ep.subtypeCongr en) x) = x := by
  intro x
  by_cases hx : p x
  · have hx' : p ((ep ⟨x, hx⟩ : {a // p a}) : α) := (ep ⟨x, hx⟩).2
    rw [show (ep.subtypeCongr en) x = (↑(ep ⟨x, hx⟩) : α) from Equiv.Perm.subtypeCongr.left_apply _ _ hx]
    rw [show (ep.subtypeCongr en) (↑(ep ⟨x, hx⟩) : α) =
        (↑(ep ⟨(↑(ep ⟨x, hx⟩) : α), hx'⟩) : α) from Equiv.Perm.subtypeCongr.left_apply _ _ hx']
    exact congrArg Subtype.val (hep ⟨x, hx⟩)
  · have hx' : ¬p ((en ⟨x, hx⟩ : {a // ¬p a}) : α) := (en ⟨x, hx⟩).2
    rw [show (ep.subtypeCongr en) x = (↑(en ⟨x, hx⟩) : α) from Equiv.Perm.subtypeCongr.right_apply _ _ hx]
    rw [show (ep.subtypeCongr en) (↑(en ⟨x, hx⟩) : α) =
        (↑(en ⟨(↑(en ⟨x, hx⟩) : α), hx'⟩) : α) from Equiv.Perm.subtypeCongr.right_apply _ _ hx']
    exact congrArg Subtype.val (hen ⟨x, hx⟩)

private lemma subtypeCongr_zero {α : Type} {p : α → Prop} [DecidablePred p]
    {ep : Equiv.Perm {a // p a}} {en : Equiv.Perm {a // ¬p a}} {z j : α}
    (hz : ¬p z) (hen : (en ⟨z, hz⟩ : α) = j) : (ep.subtypeCongr en) z = j := by
  rw [Equiv.Perm.subtypeCongr.right_apply _ _ hz]
  exact hen

private lemma subtypeCongr_left_val {α : Type} {p : α → Prop} [DecidablePred p]
    (ep : Equiv.Perm {a // p a}) (en : Equiv.Perm {a // ¬p a}) (x : {a // p a}) :
    ((ep.subtypeCongr en) x : α) = (ep x : α) :=
  Equiv.Perm.subtypeCongr.left_apply ep en x.2

private lemma permCongr_cancel {α β : Type} (e : α ≃ β) (f : Equiv.Perm α) (x : α) :
    e.symm ((e.permCongr f) (e x)) = f x := by
  rw [Equiv.permCongr_apply, e.symm_apply_apply, e.symm_apply_apply]

set_option maxHeartbeats 2000000 in
/-- The involution bijection: involutions without fixed points with
`σ 0 = j` correspond to involutions without fixed points of `Fin (n-2)`. -/
noncomputable def involBij {n : ℕ} (j : Fin n) (hj : (j : ℕ) ≠ 0) :
    {σ : Equiv.Perm (Fin n) // (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) ∧ σ ⟨0, by omega⟩ = j} ≃
      {τ : Equiv.Perm (Fin (n - 2)) // (∀ i, τ (τ i) = i) ∧ (∀ i, τ i ≠ i)} :=
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero (by rintro rfl; exact hj (Fin.elim0 j))⟩
  have hzj : z ≠ j := by
    intro h
    have h' : (z : ℕ) = (j : ℕ) := congrArg Fin.val h
    simp only [Fin.val_mk] at h'
    exact hj h'.symm
  let p : Fin n → Prop := fun x => x ≠ z ∧ x ≠ j
  have hdec : DecidablePred p := fun x => by
    dsimp only [p]
    infer_instance
  letI := hdec
  have hswap : ∀ x, p ((Equiv.swap z j) x) ↔ p x := by
    intro x
    by_cases h1 : x = z
    · subst h1
      rw [Equiv.swap_apply_left]
      simp only [p, hzj, ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false,
        true_and, not_and, not_not]
    · by_cases h2 : x = j
      · subst h2
        rw [Equiv.swap_apply_right]
        simp only [p, hzj, ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false,
          true_and, not_and, not_not]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  { toFun := fun σ => ⟨involPerm2 j hj σ.1 σ.2.1 σ.2.2.2,
      involPerm2_invol j hj σ.1 σ.2.1 σ.2.2.2,
      fun i => by
        intro h
        have h1 : compPerm j hj σ.1 σ.2.1 σ.2.2.2 ((pairComplementEquiv j hj).symm i) =
            (pairComplementEquiv j hj).symm i := by
          have h' : (pairComplementEquiv j hj).symm ((involPerm2 j hj σ.1 σ.2.1 σ.2.2.2) i) =
              (pairComplementEquiv j hj).symm i := by rw [h]
          rw [involPerm2] at h'
          simpa [Equiv.permCongr_apply] using h'
        exact σ.2.2.1 _ (Subtype.ext_iff.mp h1)⟩
    invFun := fun τ =>
      let G : Equiv.Perm (Fin n) := Equiv.Perm.subtypeCongr
        ((pairComplementEquiv j hj).permCongr.symm τ.1)
        (@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j) (fun x => not_congr (hswap x)))
      have ep_invol : ∀ y : {x // p x}, ((pairComplementEquiv j hj).permCongr.symm τ.1)
          (((pairComplementEquiv j hj).permCongr.symm τ.1) y) = y :=
        permCongr_symm_invol' _ _ τ.2.1
      have ep_fixed : ∀ y : {x // p x}, ((pairComplementEquiv j hj).permCongr.symm τ.1) y ≠ y := by
        intro y h
        apply τ.2.2 ((pairComplementEquiv j hj) y)
        have h2 := congrArg (pairComplementEquiv j hj) h
        rw [permCongr_symm_apply'] at h2
        exact h2
      have en_invol : ∀ y : {x // ¬p x},
          (@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j) (fun x => not_congr (hswap x)))
            ((@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j) (fun x => not_congr (hswap x))) y) = y := by
        intro y
        apply Subtype.ext
        show (Equiv.swap z j) ((Equiv.swap z j) y.1) = y.1
        rw [Equiv.swap_apply_self]
      have en_fixed : ∀ y : {x // ¬p x},
          (@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j) (fun x => not_congr (hswap x))) y ≠ y := by
        intro y h
        have hy : y.1 = z ∨ y.1 = j := by
          by_cases h1 : y.1 = z
          · exact Or.inl h1
          · by_cases h2 : y.1 = j
            · exact Or.inr h2
            · exact absurd ⟨h1, h2⟩ y.2
        have hval : (Equiv.swap z j) y.1 = y.1 := by
          have := congrArg Subtype.val h
          simpa only [Equiv.Perm.subtypePerm_apply] using this
        rcases hy with h1 | h1
        · rw [h1, Equiv.swap_apply_left] at hval
          exact hzj hval.symm
        · rw [h1, Equiv.swap_apply_right] at hval
          exact hzj hval
      have G_invol : ∀ x, G (G x) = x := by
        intro x
        by_cases hx : p x
        · have hGx : G x = (↑(((pairComplementEquiv j hj).permCongr.symm τ.1) ⟨x, hx⟩) : Fin n) :=
            Equiv.Perm.subtypeCongr.left_apply _ _ hx
          have hx' : p (↑(((pairComplementEquiv j hj).permCongr.symm τ.1) ⟨x, hx⟩) : Fin n) :=
            Subtype.property _
          have hGG : G (G x) = (↑(((pairComplementEquiv j hj).permCongr.symm τ.1) ⟨
              (↑(((pairComplementEquiv j hj).permCongr.symm τ.1) ⟨x, hx⟩) : Fin n), hx'⟩) : Fin n) := by
            rw [hGx]
            exact Equiv.Perm.subtypeCongr.left_apply _ _ hx'
          rw [hGG]
          exact congrArg Subtype.val (ep_invol ⟨x, hx⟩)
        · have hGx : G x = (↑((@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j)
              (fun x => not_congr (hswap x))) ⟨x, hx⟩) : Fin n) :=
            Equiv.Perm.subtypeCongr.right_apply _ _ hx
          have hx' : ¬p ((Equiv.swap z j) (x : Fin n)) :=
            (Subtype.property ((@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j)
              (fun x => not_congr (hswap x))) ⟨x, hx⟩))
          have hGG : G (G x) = (↑((@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x)
              (Equiv.swap z j) (fun x => not_congr (hswap x))) ⟨
              (↑((@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j)
                (fun x => not_congr (hswap x))) ⟨x, hx⟩) : Fin n), hx'⟩) : Fin n) := by
            rw [hGx]
            exact Equiv.Perm.subtypeCongr.right_apply _ _ hx'
          rw [hGG]
          exact congrArg Subtype.val (en_invol ⟨x, hx⟩)
      have G_fixed : ∀ x, G x ≠ x := by
        intro x
        by_cases hx : p x
        · rw [show G x = (↑(((pairComplementEquiv j hj).permCongr.symm τ.1) ⟨x, hx⟩) : Fin n) from
            Equiv.Perm.subtypeCongr.left_apply _ _ hx]
          intro h
          exact ep_fixed ⟨x, hx⟩ (Subtype.ext h)
        · rw [show G x = (↑((@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j)
            (fun x => not_congr (hswap x))) ⟨x, hx⟩) : Fin n) from
            Equiv.Perm.subtypeCongr.right_apply _ _ hx]
          intro h
          exact en_fixed ⟨x, hx⟩ (Subtype.ext h)
      ⟨G, G_invol, G_fixed, by
        have hz0 : ¬p z := by
          simp only [p, ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false]
        rw [show G z = (↑((@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x)
          (Equiv.swap z j) (fun x => not_congr (hswap x))) ⟨z, hz0⟩) : Fin n) from
          Equiv.Perm.subtypeCongr.right_apply _ _ hz0]
        have hval : ((@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j)
            (fun x => not_congr (hswap x))) ⟨z, hz0⟩ : Fin n) = (Equiv.swap z j) z := rfl
        rw [hval, Equiv.swap_apply_left]⟩
    left_inv := by
      intro σ
      apply Subtype.ext
      show (Equiv.Perm.subtypeCongr
        ((pairComplementEquiv j hj).permCongr.symm (involPerm2 j hj σ.1 σ.2.1 σ.2.2.2))
        (@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j)
          (fun x => not_congr (hswap x)))) = σ.1
      have hcomp : (pairComplementEquiv j hj).permCongr.symm (involPerm2 j hj σ.1 σ.2.1 σ.2.2.2) =
          compPerm j hj σ.1 σ.2.1 σ.2.2.2 := by
        rw [show involPerm2 j hj σ.1 σ.2.1 σ.2.2.2 =
            (pairComplementEquiv j hj).permCongr (compPerm j hj σ.1 σ.2.1 σ.2.2.2) from rfl]
        apply Equiv.Perm.ext
        intro x
        exact permCongr_cancel (pairComplementEquiv j hj) (compPerm j hj σ.1 σ.2.1 σ.2.2.2) x
      rw [hcomp]
      apply Equiv.Perm.ext
      intro x
      by_cases hx : p x
      · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hx]
        exact congrArg Subtype.val rfl
      · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hx]
        have hxz : x = z ∨ x = j := by
          by_cases h1 : x = z
          · exact Or.inl h1
          · by_cases h2 : x = j
            · exact Or.inr h2
            · exact absurd ⟨h1, h2⟩ hx
        have hswap_x : (Equiv.swap z j) x = σ.1 x := by
          rcases hxz with h1 | h1
          · rw [h1, Equiv.swap_apply_left]
            exact σ.2.2.2.symm
          · rw [h1, Equiv.swap_apply_right]
            have h2 := congrArg σ.1 σ.2.2.2
            rw [σ.2.1] at h2
            exact h2
        show ((@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j)
          (fun x => not_congr (hswap x))) ⟨x, hx⟩ : Fin n) = σ.1 x
        rw [show ↑((@Equiv.Perm.subtypePerm (Fin n) (fun x => ¬p x) (Equiv.swap z j)
          (fun x => not_congr (hswap x))) ⟨x, hx⟩) = (Equiv.swap z j) x from rfl]
        rw [hswap_x]
    right_inv := fun τ => Subtype.ext (by
      let ep : Equiv.Perm {x : Fin n // p x} := (pairComplementEquiv j hj).permCongr.symm τ.1
      let en : Equiv.Perm {x : Fin n // ¬p x} := Equiv.Perm.subtypePerm (Equiv.swap z j)
        (p := fun x => ¬p x) (fun x => not_congr (hswap x))
      let GG : Equiv.Perm (Fin n) := Equiv.Perm.subtypeCongr ep en
      have hep : ∀ y, ep (ep y) = y := permCongr_symm_invol' _ _ τ.2.1
      have hen : ∀ y, en (en y) = y := by
        intro y
        apply Subtype.ext
        show (Equiv.swap z j) ((Equiv.swap z j) y.1) = y.1
        rw [Equiv.swap_apply_self]
      have hinvG : ∀ i, GG (GG i) = i := subtypeCongr_invol hep hen
      have h0G : GG z = j := by
        have hz0 : ¬p z := by
          simp only [p, ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false]
        exact subtypeCongr_zero hz0 (by
          show (Equiv.swap z j) z = j
          rw [Equiv.swap_apply_left])
      have hcomp : compPerm j hj GG hinvG h0G = ep := by
        apply Equiv.Perm.ext
        intro x
        apply Subtype.ext
        exact subtypeCongr_left_val ep en x
      show (involPerm2 j hj GG hinvG h0G) = τ.1
      have h1 : involPerm2 j hj GG hinvG h0G =
          (pairComplementEquiv j hj).permCongr (compPerm j hj GG hinvG h0G) := rfl
      rw [h1, hcomp]
      exact (Equiv.apply_symm_apply (pairComplementEquiv j hj).permCongr τ.1)) }

/-- With `σ 0 = j ≠ 0`, the index `0` is in the set `{i | i < σ i}` and the
product splits off the factor `A 0 j`. -/
private lemma prod_split_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) (hj : 0 < (j : ℕ))
    (h0 : σ ⟨0, by omega⟩ = j) :
    ∏ i ∈ (Finset.univ.filter (fun i => i < σ i)), A i (σ i) =
      A ⟨0, by omega⟩ j * ∏ i ∈ (Finset.univ.filter (fun i => i < σ i)).erase ⟨0, by omega⟩,
        A i (σ i) := by
  have hmem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun i => i < σ i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    simp only [Fin.val_zero, h0]
    exact hj
  rw [← Finset.mul_prod_erase _ _ hmem]
  rw [h0]

variable {n : ℕ} in
/-- The complement-avoiding crossing pairs of `σ` are the crossing pairs of `τ`. -/
lemma card_crossAvoid (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j) :
    (crossAvoid σ j).card = crossNum (conjPerm j hj σ hσ hσ0) := by
  rw [crossNum_eq_card]
  -- the value of the enumeration on an inverse image
  have key2 : ∀ s : {y : Fin (n + 2) // y ∈ complFinset j},
      (compEquiv j hj ((compEquiv j hj).symm s) : Fin (n + 2)) = s.val :=
    fun s => congrArg Subtype.val ((compEquiv j hj).apply_symm_apply s)
  -- the enumeration reverses nothing: it preserves order both ways
  have key3 : ∀ (a b : Fin (n + 2)) (ha : a ∈ complFinset j) (hb : b ∈ complFinset j),
      ((compEquiv j hj).symm ⟨a, ha⟩ : Fin (n + 2 - 2)) < (compEquiv j hj).symm ⟨b, hb⟩ ↔ a < b := by
    intro a b ha hb
    rw [← compEquiv_lt_iff]
    show (compEquiv j hj ((compEquiv j hj).symm ⟨a, ha⟩) : Fin (n + 2)) <
        (compEquiv j hj ((compEquiv j hj).symm ⟨b, hb⟩) : Fin (n + 2)) ↔ a < b
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have himg : crossAvoid σ j = (crossPairs (conjPerm j hj σ hσ hσ0)).image (pairEmb j hj) := by
    ext p
    rw [crossAvoid, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hpair, h1, h2⟩
      obtain ⟨hlt1, hlt2, hltac, hltc, hltσ⟩ := mem_crossPairs_iff.mp hpair
      refine ⟨((compEquiv j hj).symm ⟨p.1, h1⟩, (compEquiv j hj).symm ⟨p.2, h2⟩), ?_, ?_⟩
      · rw [mem_crossPairs_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [conjPerm_lt_iff, key2]
          exact hlt1
        · rw [conjPerm_lt_iff, key2]
          exact hlt2
        · rw [key3 p.1 p.2 h1 h2]
          exact hltac
        · rw [conjPerm_symm_lt_symm]
          exact hltc
        · rw [conjPerm_symm_lt_conjPerm_symm]
          exact hltσ
      · exact Prod.ext (key2 _) (key2 _)
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hx, hy, hxy, hylt, hσlt⟩ := mem_crossPairs_iff.mp hq
      have e := conjPerm_lt_iff j hj σ hσ hσ0
      have h1 : (compEquiv j hj q.1 : Fin (n + 2)) < σ (compEquiv j hj q.1) := (e q.1).mp hx
      have h2 : (compEquiv j hj q.2 : Fin (n + 2)) < σ (compEquiv j hj q.2) := (e q.2).mp hy
      have h3 : (compEquiv j hj q.2 : Fin (n + 2)) < σ (compEquiv j hj q.1) := by
        rw [← conjPerm_apply j hj σ hσ hσ0 q.1]
        exact (compEquiv_lt_iff _ _).mpr hylt
      have h5 : σ (compEquiv j hj q.1) < σ (compEquiv j hj q.2) := by
        rw [← conjPerm_apply j hj σ hσ hσ0 q.1, ← conjPerm_apply j hj σ hσ hσ0 q.2]
        exact (compEquiv_lt_iff _ _).mpr hσlt
      refine ⟨mem_crossPairs_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩,
        (compEquiv j hj q.1).2, (compEquiv j hj q.2).2⟩
      · exact h1
      · exact h2
      · exact (compEquiv_lt_iff (j := j) (hj := hj) q.1 q.2).mpr hxy
      · exact h3
      · exact h5
  rw [himg, Finset.card_image_of_injective _ (pairEmb j hj).injective]

variable {n : ℕ} in
/-- The complement-avoiding part is the `Kset`-indexed family of pairs `(0, c)`. -/
lemma crossZero_eq (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j) :
    crossZero σ j = (Kset σ j).image (fun c => ((⟨0, by omega⟩ : Fin (n + 2)), c)) := by
  have hz : σ j = (⟨0, by omega⟩ : Fin (n + 2)) := by rw [← hσ0, hσ]
  have hj' : (⟨0, by omega⟩ : Fin (n + 2)) < j := hj
  have h0σ : (⟨0, by omega⟩ : Fin (n + 2)) < σ ⟨0, by omega⟩ := by rw [hσ0]; exact hj
  ext p
  rw [crossZero, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hpair, hnc⟩
    obtain ⟨hlt1, hlt2, hlt12, hlt2σ, hltσ⟩ := mem_crossPairs_iff.mp hpair
    have h1j : p.1 ≠ j := by
      intro h
      rw [h, hz] at hlt2σ
      exact absurd hlt2σ (not_lt.mpr (Fin.zero_le' p.2))
    have h2j : p.2 ≠ j := by
      intro h
      rw [h, hz] at hltσ
      exact absurd hltσ (not_lt.mpr (Fin.zero_le' (σ p.1)))
    have h2_0 : p.2 ≠ ⟨0, by omega⟩ := ne_of_gt (lt_of_le_of_lt (Fin.zero_le' p.1) hlt12)
    have h1_0 : p.1 = ⟨0, by omega⟩ := by
      by_contra h
      exact hnc ⟨(mem_complFinset.mpr ⟨h, h1j⟩), (mem_complFinset.mpr ⟨h2_0, h2j⟩)⟩
    refine ⟨p.2, ?_, ?_⟩
    · rw [mem_Kset]
      refine ⟨?_, ?_, ?_⟩
      · rw [h1_0] at hlt12
        exact lt_of_le_of_lt (Fin.zero_le' _) hlt12
      · rw [h1_0] at hlt2σ
        rw [hσ0] at hlt2σ
        exact hlt2σ
      · rw [h1_0] at hltσ
        rwa [hσ0] at hltσ
    · exact Prod.ext h1_0.symm rfl
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h0c, hcj, hjc⟩ := mem_Kset.mp hc
    refine ⟨mem_crossPairs_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show (⟨0, by omega⟩ : Fin (n + 2)) < σ ⟨0, by omega⟩
      rw [hσ0]; exact hj' 
    · show c < σ c
      exact hcj.trans hjc
    · show (⟨0, by omega⟩ : Fin (n + 2)) < c
      exact h0c
    · show c < σ (⟨0, by omega⟩ : Fin (n + 2))
      rw [hσ0]; exact hcj
    · show σ (⟨0, by omega⟩ : Fin (n + 2)) < σ c
      rw [hσ0]; exact hjc
    · intro h1
      have hne : ((⟨0, by omega⟩ : Fin (n + 2)), c).1 ≠ ⟨0, by omega⟩ := (mem_complFinset.mp h1.1).1
      exact hne rfl

variable {n : ℕ} in
/-- The crossings of `σ` split into those of `τ` and the `#Kset` crossings of the
arc through `0`. -/
lemma crossNum_split (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j) :
    crossNum σ = crossNum (conjPerm j hj σ hσ hσ0) + (Kset σ j).card := by
  rw [crossNum_eq_card, crossPairs_split]
  have hdisj : Disjoint (crossAvoid σ j) (crossZero σ j) :=
    Finset.disjoint_filter_filter_neg _ _ _
  rw [Finset.card_union_of_disjoint hdisj, card_crossAvoid j hj σ hσ hσ0, crossZero_eq j hj σ hσ hσ0,
    Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]

/-- A `σ`-invariant finset for a fixed-point-free involution splits into pairs. -/
lemma pair_even {N : ℕ} (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, σ (σ i) = i)
    (hfp : ∀ i, σ i ≠ i) (S : Finset (Fin N)) (hSinv : ∀ x, x ∈ S ↔ σ x ∈ S) :
    S.card = 2 * (S.filter (fun c => c < σ c)).card := by
  have hinj : ∀ x y, σ x = σ y → x = y := fun x y h => by
    have := congrArg σ h; rwa [hσ, hσ] at this
  have hbij : S = (S.filter (fun c => c < σ c)) ∪ (S.filter (fun c => σ c < c)) := by
    ext c; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hc
      rcases lt_trichotomy c (σ c) with h | h | h
      · exact Or.inl ⟨hc, h⟩
      · exact absurd h.symm (hfp c)
      · exact Or.inr ⟨hc, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (S.filter (fun c => c < σ c)) (S.filter (fun c => σ c < c)) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    rw [Finset.mem_filter] at h1 h2; exact absurd h1.2 (not_lt.mpr h2.2.le)
  have hmap : (S.filter (fun c => σ c < c)) =
      (S.filter (fun c => c < σ c)).image (⟨σ, fun a b h => hinj a b h⟩ : Fin N ↪ Fin N) := by
    ext c; simp only [Finset.mem_image, Finset.mem_filter, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hc, hlt⟩
      exact ⟨σ c, ⟨(hSinv c).mp hc, by rw [hσ]; exact hlt⟩, hσ c⟩
    · rintro ⟨d, ⟨hd, hlt⟩, rfl⟩
      exact ⟨(hSinv d).mp hd, by rw [hσ]; exact hlt⟩
  have hcard2 : ((S.filter (fun c => c < σ c)) ∪ (S.filter (fun c => σ c < c))).card =
      2 * (S.filter (fun c => c < σ c)).card := by
    rw [Finset.card_union_of_disjoint hdisj, hmap, Finset.card_image_of_injective _ (by
      intro a b h; exact hinj a b h)]
    ring
  have hfix : ((S.filter (fun c => c < σ c) ∪ S.filter (fun c => σ c < c)).filter
      (fun c => c < σ c)) = S.filter (fun c => c < σ c) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(⟨h, _⟩ | ⟨h, _⟩), hlt⟩ <;> exact ⟨h, hlt⟩
    · intro hc; exact ⟨Or.inl hc, hc.2⟩
  rw [hbij, hcard2, hfix]

/-- Fixed-point-free involutions of `Fin n` have `n/2` arcs. -/
lemma card_upper_fpf {N : ℕ} (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, σ (σ i) = i)
    (hfp : ∀ i, σ i ≠ i) :
    (Finset.univ.filter (fun i => i < σ i)).card = N / 2 := by
  have h := pair_even σ hσ hfp Finset.univ (fun x => by simp)
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The product formula for the sign of a permutation, for `n ≥ 2`. -/
lemma signAux_eq_sign_of_two_le {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    σ.signAux = σ.sign := by
  have h : (MonoidHom.mk' Equiv.Perm.signAux (@Equiv.Perm.signAux_mul n)) = Equiv.Perm.sign := by
    refine Equiv.Perm.eq_sign_of_surjective_hom ?_
    intro u
    rcases Int.units_eq_one_or u with hu | hu
    · refine ⟨1, ?_⟩
      rw [hu]
      exact Equiv.Perm.signAux_one n
    · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
      simp only [MonoidHom.mk'_apply]
      rw [Equiv.Perm.signAux_swap (by simp), hu]
  exact DFunLike.congr_fun h σ

variable {n : ℕ} in
/-- The points of `(0, j)` are partitioned into pairs of `σ` and the `Kset`
points, so `j - 1 ≡ #Kset (mod 2)`. -/
lemma card_Kset_mod (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i)
    (hfp : ∀ i, σ i ≠ i)
    (j : Fin (n + 2)) (hj : 0 < (j : ℕ)) (hσ0 : σ ⟨0, by omega⟩ = j) :
    (Kset σ j).card % 2 = ((j : ℕ) + 1) % 2 := by
  have hz : σ j = (⟨0, by omega⟩ : Fin (n + 2)) := by rw [← hσ0, hσ]
  have h0j : (⟨0, by omega⟩ : Fin (n + 2)) < j := hj
  set S : Finset (Fin (n + 2)) := (Finset.Iio j).erase ⟨0, by omega⟩ with hSdef
  have hScard : S.card = (j : ℕ) - 1 := by
    rw [hSdef, Finset.card_erase_of_mem (Finset.mem_Iio.mpr h0j), Fin.card_Iio]
  have hK : S.filter (fun c => j < σ c) = Kset σ j := by
    ext c
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_Iio, mem_Kset]
    constructor
    · rintro ⟨⟨hne, hcj⟩, hjc⟩
      exact ⟨(Fin.pos_iff_ne_zero' c |>.mpr hne), hcj, hjc⟩
    · rintro ⟨h0c, hcj, hjc⟩
      exact ⟨⟨(Fin.pos_iff_ne_zero' c |>.mp h0c), hcj⟩, hjc⟩
  have hclosed : ∀ c ∈ S.filter (fun c => ¬ j < σ c), σ c ∈ S.filter (fun c => ¬ j < σ c) := by
    rintro c hc
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_Iio] at hc
    obtain ⟨⟨hne, hcj⟩, hnc⟩ := hc
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_Iio]
    have hσc_ne0 : σ c ≠ ⟨0, by omega⟩ := by
      intro h
      have hcj' : c = j := by rw [← hσ c, h, hσ0]
      exact absurd hcj (hcj' ▸ lt_irrefl _)
    have hσc_lt : σ c < j := by
      rcases lt_trichotomy (σ c) j with h | h | h
      · exact h
      · exact absurd (by rw [← hσ c, h, hz] : c = ⟨0, by omega⟩) hne
      · exact absurd h hnc
    refine ⟨⟨hσc_ne0, hσc_lt⟩, ?_⟩
    rw [hσ]
    omega
  have hTinv : ∀ x, x ∈ S.filter (fun c => ¬ j < σ c) ↔
      σ x ∈ S.filter (fun c => ¬ j < σ c) := by
    intro x
    constructor
    · exact hclosed x
    · intro hx
      have h2 := hclosed (σ x) hx
      rwa [hσ] at h2
  have hTcard : (S.filter (fun c => ¬ j < σ c)).card =
      2 * ((S.filter (fun c => ¬ j < σ c)).filter (fun c => c < σ c)).card :=
    pair_even σ hσ hfp _ hTinv
  have hSsplit : S.card = (Kset σ j).card + (S.filter (fun c => ¬ j < σ c)).card := by
    rw [← hK, ← Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun c => j < σ c)]
  omega

variable {n : ℕ} in
/-- The crossing-parity recursion: `τ = e⁻¹ σ e` satisfies
`(-1)^{cross τ} = (-1)^{j+1} (-1)^{cross σ}`, given the parity of `#Kset`. -/
lemma crossNum_conjPerm_parity (j : Fin (n + 2)) (hj : 0 < (j : ℕ))
    (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i) (hσ0 : σ ⟨0, by omega⟩ = j)
    (hfp : ∀ i, σ i ≠ i) :
    (-1 : ℤ) ^ crossNum (conjPerm j hj σ hσ hσ0) =
      (-1) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ crossNum σ := by
  have hK := card_Kset_mod σ hσ hfp j hj hσ0
  have hsplit := crossNum_split j hj σ hσ hσ0
  have hK' : (-1 : ℤ) ^ (Kset σ j).card = (-1 : ℤ) ^ ((j : ℕ) + 1) := by
    rw [neg_one_pow_eq_pow_mod_two ((Kset σ j).card),
      neg_one_pow_eq_pow_mod_two ((j : ℕ) + 1), hK]
  have hsq : (-1 : ℤ) ^ (Kset σ j).card * (-1 : ℤ) ^ (Kset σ j).card = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨(Kset σ j).card, by ring⟩
  have h1 : (-1 : ℤ) ^ crossNum σ =
      (-1 : ℤ) ^ crossNum (conjPerm j hj σ hσ hσ0) * (-1 : ℤ) ^ (Kset σ j).card := by
    rw [← pow_add, ← hsplit]
  calc (-1 : ℤ) ^ crossNum (conjPerm j hj σ hσ hσ0)
      = (-1 : ℤ) ^ crossNum (conjPerm j hj σ hσ hσ0) *
          ((-1 : ℤ) ^ (Kset σ j).card * (-1 : ℤ) ^ (Kset σ j).card) := by
        rw [hsq, mul_one]
    _ = ((-1 : ℤ) ^ crossNum (conjPerm j hj σ hσ hσ0) * (-1 : ℤ) ^ (Kset σ j).card) *
          (-1 : ℤ) ^ (Kset σ j).card := by ring
    _ = (-1 : ℤ) ^ crossNum σ * (-1 : ℤ) ^ (Kset σ j).card := by rw [← h1]
    _ = (-1 : ℤ) ^ crossNum σ * (-1 : ℤ) ^ ((j : ℕ) + 1) := by rw [hK']
    _ = (-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ crossNum σ := by ring

/-- With `σ 0 = j ≠ 0` and `σ` an involution, the product over `{i | i < σ i}`
reindexes along the complement enumeration `e` of `{0, j}` against the deleted
matrix and the conjugate involution `τ = e⁻¹ ∘ σ ∘ e` on `Fin (n - 2)`.  This
is the reindexing step needed for `pfaffian = pfPerm`. -/
private lemma prod_reindex {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (j : Fin (n + 2))
    (hj : 0 < (j : ℕ)) (σ : Equiv.Perm (Fin (n + 2))) (hσ : ∀ i, σ (σ i) = i)
    (hσ0 : σ ⟨0, by omega⟩ = j) :
    ∏ i ∈ Finset.univ.filter (fun i => i < σ i), A i (σ i) =
      A ⟨0, by omega⟩ j *
        ∏ x ∈ Finset.univ.filter (fun x => x < conjPerm j hj σ hσ hσ0 x),
          deleteIJ A ⟨0, by omega⟩ j (by
            intro h
            have := congrArg Fin.val h
            simp only [Fin.val_zero] at this
            omega) x (conjPerm j hj σ hσ hσ0 x) := by
  have hdel : ∀ a b : Fin (n + 2 - 2),
      deleteIJ A ⟨0, by omega⟩ j (by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_zero] at this
        omega) a b = A (compEquiv j hj a : Fin (n + 2)) (compEquiv j hj b : Fin (n + 2)) := by
    intro a b
    rw [deleteIJ_eq_submatrix A j hj]
    rfl
  have hmem : (⟨0, by omega⟩ : Fin (n + 2)) ∈ Finset.univ.filter (fun i => i < σ i) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hσ0]; exact Fin.pos_iff_ne_zero.mpr (by simpa using hj.ne')⟩
  rw [← Finset.mul_prod_erase _ _ hmem, hσ0]
  rw [show (Finset.univ.filter (fun i : Fin (n + 2) => i < σ i)).erase ⟨0, by omega⟩ =
      Finset.univ.filter (fun i : Fin (n + 2) => i ≠ ⟨0, by omega⟩ ∧ i < σ i) from by
    rw [← Finset.filter_ne', Finset.filter_filter]
    exact Finset.filter_congr (fun a _ => and_comm) ]
  have hmain : ∏ x ∈ Finset.univ.filter (fun x : Fin (n + 2 - 2) => x < conjPerm j hj σ hσ hσ0 x),
        A (compEquiv j hj x : Fin (n + 2)) (σ (compEquiv j hj x : Fin (n + 2))) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 2) => i ≠ ⟨0, by omega⟩ ∧ i < σ i),
        A i (σ i) := by
    refine Finset.prod_bij (fun x _ => (compEquiv j hj x : Fin (n + 2))) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro h
        have h0 := (compEquiv j hj x).2
        rw [mem_complFinset] at h0
        exact h0.1 h
      · have hlt : (compEquiv j hj x : Fin (n + 2)) < σ (compEquiv j hj x : Fin (n + 2)) := by
          rw [← conjPerm_apply j hj σ hσ hσ0]
          exact (compEquiv_lt_iff (j := j) (hj := hj) x (conjPerm j hj σ hσ hσ0 x)).mpr
            ((Finset.mem_filter.mp hx).2)
        exact hlt
    · intro a1 _ a2 _ heq
      exact (compEquiv j hj).injective (Subtype.val_injective heq)
    · intro b hb
      obtain ⟨_, hbne, hblt⟩ := Finset.mem_filter.mp hb
      have hz : σ j = ⟨0, by omega⟩ := by rw [← hσ0, hσ]
      have hbj : b ≠ j := by
        intro h
        rw [h, hz] at hblt
        exact absurd hblt (not_lt.mpr (Fin.zero_le _))
      have hb' : b ∈ Finset.univ \ {(⟨0, by omega⟩ : Fin (n + 2)), j} := by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨Finset.mem_univ _, not_or.mpr ⟨hbne, hbj⟩⟩
      refine ⟨(compEquiv j hj).symm ⟨b, hb'⟩, ?_,
        congrArg Subtype.val ((compEquiv j hj).apply_symm_apply ⟨b, hb'⟩)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hx1 : (compEquiv j hj ((compEquiv j hj).symm ⟨b, hb'⟩) : Fin (n + 2)) = b :=
        congrArg Subtype.val ((compEquiv j hj).apply_symm_apply ⟨b, hb'⟩)
      have hlt2 : compEquiv j hj ((compEquiv j hj).symm ⟨b, hb'⟩) <
          compEquiv j hj (conjPerm j hj σ hσ hσ0 ((compEquiv j hj).symm ⟨b, hb'⟩)) := by
        show ((compEquiv j hj ((compEquiv j hj).symm ⟨b, hb'⟩)) : Fin (n + 2)) <
          (compEquiv j hj (conjPerm j hj σ hσ hσ0 ((compEquiv j hj).symm ⟨b, hb'⟩)) : Fin (n + 2))
        simp only [conjPerm_apply, hx1]
        exact hblt
      exact (compEquiv_lt_iff (j := j) (hj := hj) _ _).mp hlt2
    · intro x _
      rfl
  rw [← hmain]
  congr 1
  apply Finset.prod_congr rfl
  intro x _
  rw [hdel, conjPerm_apply]

/-- Deleting rows and columns `i`, `j` of an antisymmetric matrix leaves an
antisymmetric matrix. -/
theorem IsAntisymmetric.submatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (f : Fin m → Fin n) : IsAntisymmetric m (A.submatrix f f) := by
  constructor
  · intro i
    exact hA.1 (f i)
  · intro i j
    exact hA.2 (f i) (f j)

theorem IsAntisymmetric.deleteIJ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (i j : Fin n) (hij : i ≠ j) :
    IsAntisymmetric (n - 2) (deleteIJ A i j hij) := by
  match n with
  | 0 => exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | 1 => exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | k + 2 =>
    have h1 : IsAntisymmetric (k + 1) (A.submatrix (Fin.succAbove i) (Fin.succAbove i)) :=
      IsAntisymmetric.submatrix A hA _
    exact IsAntisymmetric.submatrix _ h1 _

/-- The signed sum over fixed-point-free involutions, each weighted by the
parity of its number of crossings. -/
private def pfPerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ σ : FpfInvol n,
    (-1 : ℤ) ^ crossNum σ.1 * ∏ i ∈ Finset.univ.filter (fun i => i < σ.1 i), A i (σ.1 i)

/-- Grouping the `pfPerm` sum by `σ 0` and reindexing each fibre by conjugation
reproduces the recursive expansion of the pfaffian. -/
private lemma pfPerm_eq_sum {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) :
    pfPerm A = ∑ j : Fin (n + 2),
      if h : (j : ℕ) = 0 then 0
      else (-1 : ℤ) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j * pfPerm (deleteIJ A ⟨0, by omega⟩ j
        (fun h0 => h (congrArg Fin.val h0).symm)) := by
  rw [pfPerm]
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : FpfInvol (n + 2) => σ.1 ⟨0, by omega⟩)
    (fun σ => (-1 : ℤ) ^ crossNum σ.1 * ∏ i ∈ Finset.univ.filter (fun i => i < σ.1 i), A i (σ.1 i))]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases hj : (j : ℕ) = 0
  · rw [dif_pos hj]
    have hempty : Finset.univ.filter (fun σ : FpfInvol (n + 2) => σ.1 ⟨0, by omega⟩ = j) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      rintro σ - hσ0
      have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
      exact σ.2.2 ⟨0, by omega⟩ (by rw [hσ0, hj'])
    rw [hempty, Finset.sum_empty]
  · rw [dif_neg hj]
    have hpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj
    have hne : (⟨0, by omega⟩ : Fin (n + 2)) ≠ j := fun h0 => hj (congrArg Fin.val h0).symm
    -- the bijection `σ ↦ e⁻¹ ∘ σ ∘ e` from the fibre to the involutions on `Fin (n + 2 - 2)`
    have hbij2 : ∑ σ ∈ Finset.univ.filter (fun σ : FpfInvol (n + 2) => σ.1 ⟨0, by omega⟩ = j),
        (-1 : ℤ) ^ crossNum σ.1 * ∏ i ∈ Finset.univ.filter (fun i => i < σ.1 i), A i (σ.1 i) =
        (-1) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
          ∑ τ : FpfInvol (n + 2 - 2),
            (-1 : ℤ) ^ crossNum τ.1 *
              ∏ i ∈ Finset.univ.filter (fun i => i < τ.1 i),
                deleteIJ A ⟨0, by omega⟩ j hne i (τ.1 i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun σ hσ =>
        (⟨conjPerm j hpos σ.1 σ.2.1 (by rw [(Finset.mem_filter.mp hσ).2]),
          conjPerm_invol j hpos σ.1 σ.2.1 _,
          conjPerm_ne j hpos σ.1 σ.2.1 _ σ.2.2⟩ : FpfInvol (n + 2 - 2))) ?_ ?_ ?_ ?_
      · intro σ hσ
        exact Finset.mem_univ _
      · -- injectivity
        intro a ha b hb heq
        have ha0 : a.1 ⟨0, by omega⟩ = j := (Finset.mem_filter.mp ha).2
        have hb0 : b.1 ⟨0, by omega⟩ = j := (Finset.mem_filter.mp hb).2
        have hja : a.1 j = ⟨0, by omega⟩ := by rw [← ha0]; exact a.2.1 _
        have hjb : b.1 j = ⟨0, by omega⟩ := by rw [← hb0]; exact b.2.1 _
        apply Subtype.ext
        apply Equiv.ext
        intro c
        by_cases hc : c ∈ complFinset j
        · have heq1 : conjPerm j hpos a.1 a.2.1 ha0 = conjPerm j hpos b.1 b.2.1 hb0 :=
            congrArg Subtype.val heq
          have heq2 : ∀ z : Fin (n + 2 - 2),
              (compEquiv j hpos (conjPerm j hpos a.1 a.2.1 ha0 z) : Fin (n + 2)) =
              (compEquiv j hpos (conjPerm j hpos b.1 b.2.1 hb0 z) : Fin (n + 2)) := by
            intro z
            rw [heq1]
          have e := heq2 ((compEquiv j hpos).symm ⟨c, hc⟩)
          have h1 : (compEquiv j hpos (conjPerm j hpos a.1 a.2.1 ha0 ((compEquiv j hpos).symm ⟨c, hc⟩))
              : Fin (n + 2)) = a.1 c := by
            rw [conjPerm_apply]
            simpa using congrArg Subtype.val ((compEquiv j hpos).apply_symm_apply ⟨c, hc⟩)
          have h2 : (compEquiv j hpos (conjPerm j hpos b.1 b.2.1 hb0 ((compEquiv j hpos).symm ⟨c, hc⟩))
              : Fin (n + 2)) = b.1 c := by
            rw [conjPerm_apply]
            simpa using congrArg Subtype.val ((compEquiv j hpos).apply_symm_apply ⟨c, hc⟩)
          rw [h1, h2] at e
          exact e
        · have hc0 : c = ⟨0, by omega⟩ ∨ c = j := by
            rcases em (c = ⟨0, by omega⟩ ∨ c = j) with h | h
            · exact h
            · exact absurd (mem_complFinset.mpr ⟨fun h0 => h (Or.inl h0), fun h0 => h (Or.inr h0)⟩) hc
          rcases hc0 with h0 | h0
          · rw [h0, ha0, hb0]
          · rw [h0, hja, hjb]
      · -- surjectivity
        intro τ _
        let s : FpfInvol (n + 2) := ⟨invConjPerm j hpos τ.1,
          invConjPerm_invol j hpos τ.1 τ.2.1, invConjPerm_ne j hpos τ.1 τ.2.2⟩
        have hs0 : s.1 ⟨0, by omega⟩ = j := invConjPerm_zero j hpos τ.1
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩, Subtype.ext
          (conjPerm_invConjPerm j hpos τ.1 τ.2.1)⟩
      · -- term equality
        intro σ hσ
        have hσ0 : σ.1 ⟨0, by omega⟩ = j := (Finset.mem_filter.mp hσ).2
        rw [prod_reindex A j hpos σ.1 σ.2.1 hσ0]
        rw [crossNum_conjPerm_parity j hpos σ.1 σ.2.1 hσ0 σ.2.2]
        have hsq : ((-1 : ℤ) ^ ((j : ℕ) + 1)) * ((-1 : ℤ) ^ ((j : ℕ) + 1)) = 1 := by
          rw [← pow_add]
          exact Even.neg_one_pow ⟨(j : ℕ) + 1, by ring⟩
        rw [show (-1 : ℤ) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
              (((-1 : ℤ) ^ ((j : ℕ) + 1) * (-1 : ℤ) ^ crossNum σ.1) *
                ∏ i ∈ Finset.univ.filter (fun i => i < conjPerm j hpos σ.1 σ.2.1 hσ0 i),
                  deleteIJ A ⟨0, by omega⟩ j hne i (conjPerm j hpos σ.1 σ.2.1 hσ0 i)) =
            (((-1 : ℤ) ^ ((j : ℕ) + 1)) * ((-1 : ℤ) ^ ((j : ℕ) + 1))) *
              (A ⟨0, by omega⟩ j * ((-1 : ℤ) ^ crossNum σ.1 *
                ∏ i ∈ Finset.univ.filter (fun i => i < conjPerm j hpos σ.1 σ.2.1 hσ0 i),
                  deleteIJ A ⟨0, by omega⟩ j hne i (conjPerm j hpos σ.1 σ.2.1 hσ0 i))) from by ring]
        rw [hsq, one_mul]
        ring
    rw [hbij2, pfPerm]

/-- 19. Definition: the pfaffian of an `n`-square antisymmetric matrix:
`0` for `n = 1`, `[A]_{1,2}` for `n = 2`, and
`∑_{j=2}^{n} (-1)^j [A]_{1,j} pf A({1,j}|{1,j})` for `n ≥ 3`. -/
def pfaffian : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | 1, _ => 0
  | 2, A => A 0 1
  | n + 3, A =>
    ∑ j : Fin (n + 3),
      if h : (j : ℕ) = 0 then 0
      else (-1 : ℤ) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
        pfaffian (n + 1) (deleteIJ A ⟨0, by omega⟩ j
          (fun h0 => h (congrArg Fin.val h0).symm))
termination_by n _ => n
decreasing_by omega

/-! ## Small examples -/

/-- 20. Example: a `1`-square antisymmetric `A` has `pf(A) = 0` (as does `det(A)`). -/
theorem pfaffian_one (A : Matrix (Fin 1) (Fin 1) ℤ) (hA : IsAntisymmetric 1 A) :
    pfaffian 1 A = 0 ∧ det 1 A = 0 := by
  have hpf : pfaffian 1 A = 0 := by
    show pfaffian (0 + 1) A = 0
    rw [pfaffian]
  exact ⟨hpf, by rw [example_det_one]; exact hA.1 0⟩

/-- 21. Example: a `2`-square antisymmetric `A` has `pf(A) = [A]_{1,2}` and
`det(A) = [A]_{1,2}^2 = (pf(A))^2`. -/
theorem pfaffian_two (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : IsAntisymmetric 2 A) :
    pfaffian 2 A = A 0 1 ∧ det 2 A = (pfaffian 2 A) ^ 2 := by
  have hpf : pfaffian 2 A = A 0 1 := by
    show pfaffian (0 + 2) A = A 0 1
    rw [pfaffian]
  refine ⟨hpf, ?_⟩
  rw [hpf, example_det_two]
  have h10 : A 1 0 = -A 0 1 := by linarith [hA.2 1 0]
  have h00 : A 0 0 = 0 := hA.1 0
  have h11 : A 1 1 = 0 := hA.1 1
  rw [h10, h00, h11]
  ring

/-- 22. Example: a `3`-square antisymmetric `A` has `pf(A) = 0` (as does
`det(A)`). -/
theorem pfaffian_three (A : Matrix (Fin 3) (Fin 3) ℤ) (hA : IsAntisymmetric 3 A) :
    pfaffian 3 A = 0 ∧ det 3 A = 0 := by
  have hpf : pfaffian 3 A = 0 := by
    show pfaffian (0 + 3) A = 0
    rw [pfaffian]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : (j : ℕ) = 0
    · rw [dif_pos hj]
    · rw [dif_neg hj]
      have h1 : ∀ (M : Matrix (Fin 1) (Fin 1) ℤ), pfaffian 1 M = 0 := by
        intro M
        show pfaffian (0 + 1) M = 0
        rw [pfaffian]
      rw [h1]
      ring
  refine ⟨hpf, ?_⟩
  have h : Aᵀ = -A := isAntisymmetric_iff A |>.mp hA
  have h1 : det 3 A = det 3 (-A) := by rw [← det_transpose_eq 3 A, h]
  rw [show det 3 (-A) = (-A).det from det_eq_mathlib 3 (-A), Matrix.det_neg,
    Fintype.card_fin] at h1
  norm_num at h1
  have h2 : det 3 A = A.det := det_eq_mathlib 3 A
  linarith

/-- 23. Example: a `4`-square antisymmetric `A` has
`pf(A) = [A]_{1,2}[A]_{3,4} - [A]_{1,3}[A]_{2,4} + [A]_{1,4}[A]_{2,3}`, and
`det(A) = (pf(A))^2`. -/
theorem pfaffian_four (A : Matrix (Fin 4) (Fin 4) ℤ) (hA : IsAntisymmetric 4 A) :
    pfaffian 4 A = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 ∧
      det 4 A = (pfaffian 4 A) ^ 2 := by
  have hpf : pfaffian 4 A = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
    change pfaffian (1 + 3) A = _
    rw [pfaffian]
    rw [Fin.sum_univ_four]
    rw [dif_pos (by decide : ((0 : Fin 4) : ℕ) = 0),
      dif_neg (by decide : ¬((1 : Fin 4) : ℕ) = 0),
      dif_neg (by decide : ¬((2 : Fin 4) : ℕ) = 0),
      dif_neg (by decide : ¬((3 : Fin 4) : ℕ) = 0)]
    norm_num
    have e1 : pfaffian (1 + 1)
        (deleteIJ A ⟨0, by omega⟩ 1 (fun h0 => (by decide : ¬((1 : Fin 4) : ℕ) = 0)
          (congrArg Fin.val h0).symm))
        = (deleteIJ A ⟨0, by omega⟩ 1 (fun h0 => (by decide : ¬((1 : Fin 4) : ℕ) = 0)
          (congrArg Fin.val h0).symm)) 0 1 := by
      change pfaffian 2 _ = _
      rw [pfaffian]
    have e2 : pfaffian (1 + 1)
        (deleteIJ A ⟨0, by omega⟩ 2 (fun h0 => (by decide : ¬((2 : Fin 4) : ℕ) = 0)
          (congrArg Fin.val h0).symm))
        = (deleteIJ A ⟨0, by omega⟩ 2 (fun h0 => (by decide : ¬((2 : Fin 4) : ℕ) = 0)
          (congrArg Fin.val h0).symm)) 0 1 := by
      change pfaffian 2 _ = _
      rw [pfaffian]
    have e3 : pfaffian (1 + 1)
        (deleteIJ A ⟨0, by omega⟩ 3 (fun h0 => (by decide : ¬((3 : Fin 4) : ℕ) = 0)
          (congrArg Fin.val h0).symm))
        = (deleteIJ A ⟨0, by omega⟩ 3 (fun h0 => (by decide : ¬((3 : Fin 4) : ℕ) = 0)
          (congrArg Fin.val h0).symm)) 0 1 := by
      change pfaffian 2 _ = _
      rw [pfaffian]
    rw [e1, e2, e3]
    have h1 : deleteIJ A ⟨0, by omega⟩ 1 (fun h0 => (by decide : ¬((1 : Fin 4) : ℕ) = 0)
        (congrArg Fin.val h0).symm) 0 1 = A 2 3 := by
      simp only [deleteIJ, Matrix.submatrix_apply]
      congr 1
    have h2 : deleteIJ A ⟨0, by omega⟩ 2 (fun h0 => (by decide : ¬((2 : Fin 4) : ℕ) = 0)
        (congrArg Fin.val h0).symm) 0 1 = A 1 3 := by
      simp only [deleteIJ, Matrix.submatrix_apply]
      congr 1
    have h3 : deleteIJ A ⟨0, by omega⟩ 3 (fun h0 => (by decide : ¬((3 : Fin 4) : ℕ) = 0)
        (congrArg Fin.val h0).symm) 0 1 = A 1 2 := by
      simp only [deleteIJ, Matrix.submatrix_apply]
      congr 1
    rw [h1, h2, h3]
    have hp3 : (-1 : ℤ) ^ (((3 : Fin 4) : ℕ) + 1) = 1 := by
      rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]
      norm_num
    rw [hp3]
    ring
  refine ⟨hpf, ?_⟩
  rw [hpf, det_antisymmetric_four A hA]

namespace PfCanon2

variable {n : ℕ}

/-- The interleaving map `inl k ↦ 2k`, `inr k ↦ 2k+1` from a sum of two copies of
`Fin m` to `Fin (m + m)`. -/
def interleaveFun (m : ℕ) : Fin m ⊕ Fin m → Fin (m + m)
  | Sum.inl a => ⟨2 * (a : ℕ), by omega⟩
  | Sum.inr a => ⟨2 * (a : ℕ) + 1, by omega⟩

lemma interleaveFun_injective (m : ℕ) : Function.Injective (interleaveFun m) := by
  intro x y h
  rcases x with a | a <;> rcases y with c | c
  · have : 2 * (a : ℕ) = 2 * (c : ℕ) := congrArg Fin.val h
    rw [show a = c from Fin.ext (by omega)]
  · have : 2 * (a : ℕ) = 2 * (c : ℕ) + 1 := congrArg Fin.val h
    omega
  · have : 2 * (a : ℕ) + 1 = 2 * (c : ℕ) := congrArg Fin.val h
    omega
  · have : 2 * (a : ℕ) + 1 = 2 * (c : ℕ) + 1 := congrArg Fin.val h
    rw [show a = c from Fin.ext (by omega)]

/-- The interleaving equivalence. -/
noncomputable def interleave (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (m + m) :=
  Equiv.ofBijective (interleaveFun m)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨interleaveFun_injective m, by simp⟩)

lemma interleave_apply (m : ℕ) (x : Fin m ⊕ Fin m) : interleave m x = interleaveFun m x := rfl

end PfCanon2
/-! ## Block matrices -/

/-- The `2m`-square antisymmetric block matrix `[[0, diag b], [-diag b, 0]]`,
with off-diagonal `m × m` blocks `0`, `diag b` and `-diag b`, `0` (equal to
`symplecticEmbedding (Matrix.diagonal b)`).  This is not a matrix of interleaved
`2 × 2` diagonal blocks; the interleaved `2 × 2`-block matrix used for item 27(3)
is `Det.Det.interleavedBlock`. -/
def blockAntisymmetric (m : ℕ) (b : Fin m → ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ)
      (Matrix.diagonal b) (-Matrix.diagonal b) 0)

/-- `S(A) = [[0, A], [-Aᵀ, 0]]`. -/
def symplecticEmbedding {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) A (-Aᵀ) 0)

/-- The block diagonal matrix `[[A, 0], [0, D]]`. -/
def blockDiagonalSum {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin t) (Fin t) ℤ) : Matrix (Fin (n + t)) (Fin (n + t)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks A 0 0 D)

theorem pfaffian_eq_pfPerm : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
    pfaffian n A = pfPerm A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A
    match n with
    | 0 =>
      rw [pfaffian]
      rw [pfPerm, Fintype.sum_eq_single ⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0⟩]
      · have hc : crossNum (Equiv.refl (Fin 0)) = 0 := by decide
        rw [hc]; simp
      · intro x hx
        have hxe : x = ⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0⟩ :=
          Subtype.ext (Equiv.ext (fun i => i.elim0))
        exact absurd hxe hx
    | 1 =>
      rw [pfaffian, pfPerm]
      symm
      apply Finset.sum_eq_zero
      rintro ⟨σ, hσ, hfp⟩ -
      exact (hfp ⟨0, by omega⟩ (Subsingleton.elim _ _)).elim
    | 2 =>
      rw [pfaffian]
      have hval : pfPerm A = (-1 : ℤ) ^ crossNum (Equiv.swap (0 : Fin 2) 1) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin 2 => i < (Equiv.swap 0 1) i),
            A i ((Equiv.swap 0 1) i) := by
        rw [pfPerm, Fintype.sum_eq_single ⟨Equiv.swap 0 1, by intro i; fin_cases i <;> simp,
          by intro i; fin_cases i <;> simp⟩]
        · intro x hx
          have hxe : x = ⟨Equiv.swap 0 1, by intro i; fin_cases i <;> simp,
              by intro i; fin_cases i <;> simp⟩ := by
            refine Subtype.ext (Equiv.ext (fun i => ?_))
            fin_cases i
            · show x.1 0 = Equiv.swap 0 1 0
              have h1 : x.1 0 = 1 := by
                have hne : x.1 0 ≠ 0 := x.2.2 0
                have := (x.1 0).isLt; omega
              exact h1.trans (Equiv.swap_apply_left (0 : Fin 2) 1).symm
            · show x.1 1 = Equiv.swap 0 1 1
              have h0 : x.1 1 = 0 := by
                have hne : x.1 1 ≠ 1 := x.2.2 1
                have := (x.1 1).isLt; omega
              exact h0.trans (Equiv.swap_apply_right (0 : Fin 2) 1).symm
          exact absurd hxe hx
      rw [hval]
      have hc : crossNum (Equiv.swap (0 : Fin 2) 1) = 0 := by decide
      have hprod : ∏ i ∈ Finset.univ.filter (fun i : Fin 2 => i < (Equiv.swap 0 1) i),
          A i ((Equiv.swap 0 1) i) = A 0 1 := by
        rw [show (Finset.univ.filter (fun i : Fin 2 => i < (Equiv.swap 0 1) i)) = {0} from by decide]
        simp [Equiv.swap_apply_left]
      rw [hc, hprod]
      norm_num
    | k + 3 =>
      rw [pfaffian]
      have hstep : ∑ j : Fin (k + 3),
          (if h : (j : ℕ) = 0 then (0 : ℤ)
          else (-1 : ℤ) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
            pfaffian (k + 1) (deleteIJ A ⟨0, by omega⟩ j (fun h0 => h (congrArg Fin.val h0).symm))) =
          ∑ j : Fin (k + 3),
          (if h : (j : ℕ) = 0 then (0 : ℤ)
          else (-1 : ℤ) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
            pfPerm (deleteIJ A ⟨0, by omega⟩ j (fun h0 => h (congrArg Fin.val h0).symm))) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : (j : ℕ) = 0
        · rw [dif_pos hj, dif_pos hj]
        · rw [dif_neg hj, dif_neg hj, ih (k + 1) (by omega)]
      rw [hstep, ← pfPerm_eq_sum A]

private lemma multilinear_pfPerm (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℤ) (q : Fin n) (s t : ℤ)
    (hoff : ∀ i j : Fin n, i ≠ q → j ≠ q → C i j = A i j ∧ A i j = B i j)
    (hq : ∀ i : Fin n, C i q = s * A i q + t * B i q ∧ C q i = s * A q i + t * B q i) :
    pfPerm C = s * pfPerm A + t * pfPerm B := by
  rw [pfPerm, pfPerm, pfPerm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have hσq : σ.1 q ≠ q := σ.2.2 q
  set P := Finset.univ.filter (fun i => i < σ.1 i) with hP
  have hmem : ∀ i, i ∈ P ↔ i < σ.1 i := by
    intro i; rw [hP, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hprod : ∀ M : Matrix (Fin n) (Fin n) ℤ,
      ∏ i ∈ P, M i (σ.1 i) =
        (if q < σ.1 q then M q (σ.1 q) else M (σ.1 q) q) * ∏ i ∈ P \ {q, σ.1 q}, M i (σ.1 i) := by
    intro M
    rcases lt_or_gt_of_ne hσq.symm with hlt | hgt
    · have hqP : q ∈ P := (hmem q).mpr hlt
      have hsqP : σ.1 q ∉ P := by
        rw [hmem, σ.2.1 q]; exact not_lt.mpr (le_of_lt hlt)
      rw [if_pos hlt, ← Finset.mul_prod_erase P _ hqP]
      congr 1
      apply Finset.prod_congr
      · ext i
        rw [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, hi⟩
          refine ⟨hi, ?_⟩
          intro h2
          rcases h2 with h2 | h2
          · exact hne h2
          · exact hsqP (h2 ▸ hi)
        · rintro ⟨hi, h2⟩
          exact ⟨h2 ∘ Or.inl, hi⟩
      · intro i _
        rfl
    · have hsqP : σ.1 q ∈ P := (hmem _).mpr (by rw [σ.2.1 q]; exact hgt)
      have hqP : q ∉ P := by
        rw [hmem]; exact not_lt.mpr (le_of_lt hgt)
      rw [if_neg (not_lt.mpr (le_of_lt hgt)), ← Finset.mul_prod_erase P _ hsqP]
      rw [show M (σ.1 q) (σ.1 (σ.1 q)) = M (σ.1 q) q from by rw [σ.2.1 q]]
      congr 1
      apply Finset.prod_congr
      · ext i
        rw [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, hi⟩
          refine ⟨hi, ?_⟩
          intro h2
          rcases h2 with h2 | h2
          · exact hqP (h2 ▸ hi)
          · exact hne h2
        · rintro ⟨hi, h2⟩
          exact ⟨h2 ∘ Or.inr, hi⟩
      · intro i _
        rfl
  have hS : ∀ i ∈ P \ {q, σ.1 q}, C i (σ.1 i) = A i (σ.1 i) ∧ A i (σ.1 i) = B i (σ.1 i) := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
    obtain ⟨-, h2⟩ := hi
    apply hoff i (σ.1 i)
    · intro h1
      exact h2 (Or.inl h1)
    · intro h1
      exact h2 (Or.inr (by rw [← h1, σ.2.1 i]))
  have hSC : ∏ i ∈ P \ {q, σ.1 q}, C i (σ.1 i) = ∏ i ∈ P \ {q, σ.1 q}, A i (σ.1 i) :=
    Finset.prod_congr rfl fun i hi => (hS i hi).1
  have hSA : ∏ i ∈ P \ {q, σ.1 q}, A i (σ.1 i) = ∏ i ∈ P \ {q, σ.1 q}, B i (σ.1 i) :=
    Finset.prod_congr rfl fun i hi => (hS i hi).2
  have hcq : C q (σ.1 q) = s * A q (σ.1 q) + t * B q (σ.1 q) := (hq (σ.1 q)).2
  have hcq' : C (σ.1 q) q = s * A (σ.1 q) q + t * B (σ.1 q) q := (hq (σ.1 q)).1
  rw [hprod C, hprod A, hprod B, hSC, hSA]
  by_cases hlt : q < σ.1 q
  · rw [if_pos hlt, if_pos hlt, if_pos hlt, hcq]
    ring
  · rw [if_neg hlt, if_neg hlt, if_neg hlt, hcq']
    ring



/-! ## Basic properties -/

/-- 28. Theorem: the pfaffian of an antisymmetric matrix of odd order is `0`. -/
theorem pfaffian_odd (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (hn : Odd n) : pfaffian n A = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact absurd hn (by decide)
    | 1 =>
      have h : pfaffian 1 A = 0 := by
        change pfaffian (0 + 1) A = 0
        rw [pfaffian]
      exact h
    | 2 => exact absurd hn (by decide)
    | k + 3 =>
      change pfaffian (k + 3) A = 0
      rw [pfaffian]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : (j : ℕ) = 0
      · rw [dif_pos hj]
      · rw [dif_neg hj]
        have hodd : Odd (k + 1) := by
          rw [show k + 3 = (k + 1) + 2 from by ring] at hn
          obtain ⟨t, ht⟩ := hn
          exact ⟨t - 1, by omega⟩
        have hda : IsAntisymmetric (k + 3 - 2) (deleteIJ A ⟨0, by omega⟩ j
            (fun h0 => hj (congrArg Fin.val h0).symm)) :=
          IsAntisymmetric.deleteIJ A hA ⟨0, by omega⟩ j (fun h0 => hj (congrArg Fin.val h0).symm)
        have h1 := ih (k + 1) (by omega) _ hda hodd
        rw [h1]
        ring

/-- Scaling by `x` multiplies the pfaffian of an even-order matrix by
`x ^ (n / 2)`. -/
private theorem pfaffian_smul_of_even (n : ℕ) (hn : Even n) (A : Matrix (Fin n) (Fin n) ℤ)
    (x : ℤ) : pfaffian n (x • A) = x ^ (n / 2) * pfaffian n A := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    match n with
    | 0 => rw [pfaffian, pfaffian]; simp
    | 1 => exact absurd hn (by decide)
    | 2 => rw [pfaffian, pfaffian]; simp
    | k + 3 =>
      change pfaffian (k + 3) (x • A) = x ^ ((k + 3) / 2) * pfaffian (k + 3) A
      rw [pfaffian, pfaffian]
      obtain ⟨t, ht⟩ := hn
      have hk : Even (k + 1) := ⟨t - 1, by omega⟩
      have hdel : ∀ (j : Fin (k + 3)) (hj : (j : ℕ) ≠ 0),
          pfaffian (k + 1) (deleteIJ (x • A) ⟨0, by omega⟩ j (fun h0 => hj (congrArg Fin.val h0).symm))
          = x ^ ((k + 1) / 2) *
            pfaffian (k + 1) (deleteIJ A ⟨0, by omega⟩ j (fun h0 => hj (congrArg Fin.val h0).symm)) := by
        intro j hj
        have hsub : deleteIJ (x • A) ⟨0, by omega⟩ j (fun h0 => hj (congrArg Fin.val h0).symm)
            = x • deleteIJ A ⟨0, by omega⟩ j (fun h0 => hj (congrArg Fin.val h0).symm) := by
          simp only [deleteIJ]
          ext a b
          rfl
        rw [hsub]
        exact ih (k + 1) (by omega) hk _ x
      rw [show x ^ ((k + 3) / 2) = x ^ ((k + 1) / 2 + 1) by congr 1; omega, pow_succ]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : (j : ℕ) = 0
      · rw [dif_pos hj, dif_pos hj, mul_zero]
      · rw [dif_neg hj, dif_neg hj, hdel j hj]
        have hsm : (x • A) ⟨0, by omega⟩ j = x * A ⟨0, by omega⟩ j := rfl
        rw [hsm]
        ring
/-- 29. Theorem: for a `2m`-square antisymmetric `A` and a number `x`,
`pf(xA) = x^m pf(A)`; in particular `pf(Aᵀ) = pf((-1)A) = (-1)^m pf(A)`. -/
theorem pfaffian_smul (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : IsAntisymmetric (m + m) A) (x : ℤ) :
    pfaffian (m + m) (x • A) = x ^ m * pfaffian (m + m) A ∧
      pfaffian (m + m) Aᵀ = pfaffian (m + m) ((-1 : ℤ) • A) ∧
      pfaffian (m + m) ((-1 : ℤ) • A) = (-1 : ℤ) ^ m * pfaffian (m + m) A := by
  have hm : (m + m) / 2 = m := by omega
  have h1 : pfaffian (m + m) (x • A) = x ^ m * pfaffian (m + m) A := by
    have h := pfaffian_smul_of_even (m + m) ⟨m, by omega⟩ A x
    rw [hm] at h
    exact h
  have h2 : Aᵀ = -A := isAntisymmetric_iff A |>.mp hA
  have h3 : ((-1 : ℤ) • A) = -A := neg_one_smul ℤ A
  have h4 : pfaffian (m + m) ((-1 : ℤ) • A) = (-1 : ℤ) ^ m * pfaffian (m + m) A := by
    have h := pfaffian_smul_of_even (m + m) ⟨m, by omega⟩ A (-1)
    rw [hm] at h
    exact h
  refine ⟨h1, ?_, h4⟩
  rw [h2, h3]

/-- 30. Theorem: for `n`-square antisymmetric `A`, `B`, `C` that agree off
row/column `q` and satisfy `[C]_{i,j} = s[A]_{i,j} + t[B]_{i,j}` when `i = q` or
`j = q`: `pf(C) = s pf(A) + t pf(B)`. -/
theorem pfaffian_multilinear_row_column (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (hB : IsAntisymmetric n B)
    (hC : IsAntisymmetric n C) (q : Fin n) (s t : ℤ)
    (hoff : ∀ i j : Fin n, i ≠ q → j ≠ q → C i j = A i j ∧ A i j = B i j)
    (hq : ∀ i : Fin n, C i q = s * A i q + t * B i q ∧ C q i = s * A q i + t * B q i) :
    pfaffian n C = s * pfaffian n A + t * pfaffian n B := by
  rw [pfaffian_eq_pfPerm, pfaffian_eq_pfPerm, pfaffian_eq_pfPerm]
  exact multilinear_pfPerm n A B C q s t hoff hq

section PfSwapClean

-- Self-contained private helpers for the pfaffian swap identity.
private def lInv {α : Type} [LinearOrder α] : List α → ℕ
  | [] => 0
  | a :: l => (l.filter (fun b => b < a)).length + lInv l

private lemma lInv_cons {α : Type} [LinearOrder α] (a : α) (l : List α) :
    lInv (a :: l) = (l.filter (fun b => b < a)).length + lInv l := rfl

private lemma listInv_one {α : Type} [LinearOrder α] (a : α) : lInv [a] = 0 := rfl

private lemma lInv_pair {α : Type} [LinearOrder α] (a b : α) :
    lInv [a, b] = if b < a then 1 else 0 := by
  rw [lInv_cons, listInv_one, List.filter_cons, List.filter_nil, add_zero]
  by_cases h : b < a <;> simp [h]

private def lCrossInv {α : Type} [LinearOrder α] (l₁ l₂ : List α) : ℕ :=
  (l₁.map fun x => (l₂.filter fun y => y < x).length).sum

private lemma lCrossInv_nil_left {α : Type} [LinearOrder α] (l : List α) : lCrossInv [] l = 0 := rfl

private lemma lCrossInv_cons {α : Type} [LinearOrder α] (a : α) (l₁ l₂ : List α) :
    lCrossInv (a :: l₁) l₂ = (l₂.filter fun y => y < a).length + lCrossInv l₁ l₂ := by
  simp [lCrossInv]

/-- The inversion count of a concatenation splits into the inversions of the two
parts and the cross inversions between them. -/
private lemma lListInv_append {α : Type} [LinearOrder α] (l₁ l₂ : List α) :
    lInv (l₁ ++ l₂) = lInv l₁ + lInv l₂ + lCrossInv l₁ l₂ := by
  induction l₁ with
  | nil => simp [lInv, lCrossInv]
  | cons a t ih =>
    rw [List.cons_append, lInv_cons, ih, lInv_cons, lCrossInv_cons, List.filter_append,
      List.length_append]
    omega


/-- Inversions contributed by a single adjacent pair `[a, b]` against the tail. -/
private lemma lPairAppendInv {α : Type} [LinearOrder α] (a b : α) (t : List α) :
    lInv ((a :: b :: []) ++ t) = (t.filter (fun x => x < a)).length +
      (t.filter (fun x => x < b)).length + (if b < a then 1 else 0) + lInv t := by
  rw [lListInv_append]
  simp only [lInv_cons, lInv, List.filter_cons, List.filter_nil, List.length_nil,
    Nat.add_zero]
  rw [lCrossInv_cons, lCrossInv_cons]
  simp only [lCrossInv_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  have h : ([b].filter (fun x => x < a)).length = if b < a then 1 else 0 := by
    rw [List.filter_cons, List.filter_nil]
    by_cases hb : b < a <;> simp [hb]
  simp only [List.filter_cons, List.filter_nil, List.length_nil, Nat.add_zero] at *
  rw [h]
  omega

private def pfFlipNum {n : ℕ} (e : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => i < σ i ∧ e (σ i) < e i)).card

/-- The inversion number of `e`, as a set of pairs. -/
private def pfInvNum {n : ℕ} (e : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ e p.2 < e p.1)).card
private lemma pfSignInvNum {n : ℕ} (_hn : 2 ≤ n) (e : Equiv.Perm (Fin n)) :
    (e.sign : ℤ) = (-1) ^ pfInvNum e := by
  set f : Fin n × Fin n → ℤ := fun p => if e p.1 < e p.2 then (1 : ℤ) else -1 with hf
  have h1 : (e.sign : ℤ) = ∏ j, ∏ i ∈ Finset.Iio j, f ⟨i, j⟩ := by
    have h := congrArg (fun u : ℤˣ => (u : ℤ)) e.sign_eq_prod_prod_Iio
    push_cast at h
    rw [h]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => by
      simp only [hf]
      by_cases h : e i < e j
      · rw [if_pos h, if_pos h]; norm_num
      · rw [if_neg h, if_neg h]; norm_num
  have h2 : ∏ j, ∏ i ∈ Finset.Iio j, f ⟨i, j⟩ =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), f p := by
    have hi : ∀ j : Fin n, Finset.Iio j = Finset.univ.filter (fun i : Fin n => i < j) :=
      fun j => by ext i; simp
    simp_rw [hi, Finset.prod_filter]
    rw [show ∏ p : Fin n × Fin n, (if p.1 < p.2 then f p else 1) =
        ∏ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (if p.1 < p.2 then f p else 1) from by simp]
    rw [Finset.prod_product_right]
  have h3 : ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), f p =
      (-1) ^ pfInvNum e := by
    set S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hS
    have h4 : ∏ p ∈ S, f p = ∏ p ∈ S.filter (fun p => ¬ e p.1 < e p.2), (-1 : ℤ) := by
      rw [show ∏ p ∈ S, f p = ∏ p ∈ S, (if ¬ e p.1 < e p.2 then (-1 : ℤ) else 1) from
        Finset.prod_congr rfl fun p _ => by
          simp only [hf]
          by_cases h : e p.1 < e p.2
          · rw [if_pos h, if_neg (not_not.mpr h)]
          · rw [if_neg h, if_pos h]]
      rw [← Finset.prod_filter (s := S) (p := fun p => ¬ e p.1 < e p.2) (f := fun _ => (-1 : ℤ))]
    have h5a : S.filter (fun p => ¬ e p.1 < e p.2) = S.filter (fun p => e p.2 < e p.1) := by
      apply Finset.filter_congr
      intro p hp
      have hlt : p.1 < p.2 := by
        have := hp
        rw [hS] at this
        simpa using this
      constructor
      · intro hnot
        have hne : e p.1 ≠ e p.2 := fun he => (ne_of_lt hlt) (e.injective he)
        exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)
      · intro hflip
        exact not_lt.mpr (le_of_lt hflip)
    have h5b : S.filter (fun p => e p.2 < e p.1) =
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ e p.2 < e p.1) := by
      rw [hS, Finset.filter_filter]
    rw [h4, h5a, h5b, Finset.prod_const, pfInvNum]
  rw [h1, h2, h3]

private lemma pfProdConj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (e : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i)
    (hfp : ∀ i, σ i ≠ i) :
    ∏ i ∈ Finset.univ.filter (fun i => i < σ i), A (e i) (e (σ i)) =
      (-1 : ℤ) ^ pfFlipNum e σ *
        ∏ x ∈ Finset.univ.filter (fun x => x < (e * σ * e⁻¹) x), A x ((e * σ * e⁻¹) x) := by
  set τ := e * σ * e⁻¹ with hτ
  have hτapply : ∀ y, τ (e y) = e (σ y) := by
    intro y
    rw [hτ]
    show e (σ (e⁻¹ (e y))) = e (σ y)
    rw [show e⁻¹ (e y) = y from Equiv.symm_apply_apply e y]
  have hτinv : ∀ i, τ (τ i) = i := by
    intro i
    show (e * σ * e⁻¹) ((e * σ * e⁻¹) i) = i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [show e⁻¹ (e (σ (e⁻¹ i))) = σ (e⁻¹ i) from Equiv.symm_apply_apply e _]
    rw [hσ]
    exact Equiv.apply_symm_apply e i
  have hτfp : ∀ i, τ i ≠ i := by
    intro i hi
    rw [hτ] at hi
    apply hfp (e⁻¹ i)
    have h4 : (e * σ * e⁻¹) i = e (σ (e⁻¹ i)) := rfl
    rw [h4] at hi
    exact e.injective (hi.trans (Equiv.apply_symm_apply e i).symm)
  set S1 : Finset (Fin n) := Finset.univ.filter (fun x => e⁻¹ x < σ (e⁻¹ x)) with hS1
  set P : Finset (Fin n) := Finset.univ.filter (fun x => x < τ x) with hP
  set N : Finset (Fin n) := S1.filter (fun x => τ x < x) with hN
  -- step 1: reindex the source arcs by `e`
  have hbij : ∏ i ∈ Finset.univ.filter (fun i => i < σ i), A (e i) (e (σ i)) =
      ∏ x ∈ S1, A x (τ x) := by
    refine Finset.prod_bij' (fun i _ => e i) (fun x _ => e⁻¹ x) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [hS1, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [show e⁻¹ (e i) = i from Equiv.symm_apply_apply e i]
      exact hi.2
    · intro x hx
      rw [hS1, Finset.mem_filter] at hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hx.2⟩
    · intro i hi
      exact Equiv.symm_apply_apply e i
    · intro x hx
      exact Equiv.apply_symm_apply e x
    · intro i hi
      rw [hτapply]
  -- the two pieces of `S1`
  have hS1P : S1.filter (fun x => x < τ x) = P.filter (fun x => x ∈ S1) := by
    ext x
    simp only [Finset.mem_filter, hP, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint (S1.filter (fun x => x < τ x)) N := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact absurd h1.2 (not_lt.mpr h2.2.le)
  have hunion : S1.filter (fun x => x < τ x) ∪ N = S1 := by
    rw [hN]
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy x (τ x) with h' | h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact absurd h'.symm (hτfp x)
      · exact Or.inr ⟨h, h'⟩
  set Nτ : Finset (Fin n) := N.image τ with hNτ
  have hinjN : ∀ a ∈ N, ∀ b ∈ N, τ a = τ b → a = b := by
    intro a _ b _ h
    rw [← hτinv a, ← hτinv b, h]
  have hNinv : Nτ = P.filter (fun x => x ∉ S1) := by
    rw [hNτ]
    ext y
    constructor
    · intro hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hN, Finset.mem_filter] at hx
      obtain ⟨hxS, hxlt⟩ := hx
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hP, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hτinv]; exact hxlt⟩
      · intro h
        rw [hS1, Finset.mem_filter] at h hxS
        obtain ⟨-, hlt⟩ := h
        obtain ⟨-, hltS⟩ := hxS
        have h1 : e⁻¹ (τ x) = σ (e⁻¹ x) := by rw [hτ]; simp
        rw [h1, hσ] at hlt
        exact absurd hlt (not_lt.mpr (le_of_lt hltS))
    · intro hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hyP, hyS⟩ := hy
      have hy1 : y < τ y := by
        have h := hyP
        rw [hP, Finset.mem_filter] at h
        exact h.2
      rw [Finset.mem_image]
      refine ⟨τ y, ?_, hτinv y⟩
      rw [hN, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · -- τ y ∈ S1
        rw [hS1, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : e⁻¹ (τ y) = σ (e⁻¹ y) := by
          rw [hτ]
          simp
        rw [h1, hσ]
        have hnot : ¬ (e⁻¹ y < σ (e⁻¹ y)) := by
          intro h
          exact hyS (by rw [hS1, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)
        have hne : σ (e⁻¹ y) ≠ e⁻¹ y := fun h => hfp (e⁻¹ y) h
        exact lt_of_le_of_ne (not_lt.mp hnot) hne
      · rw [hτinv]
        exact hy1
  have hunionP : S1.filter (fun x => x < τ x) ∪ Nτ = P := by
    rw [hNinv, hS1P]
    exact Finset.filter_union_filter_neg_eq (fun x => x ∈ S1) P
  have hdisjP : Disjoint (S1.filter (fun x => x < τ x)) Nτ := by
    rw [hNinv, Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact h2.2 h1.1
  -- the sign flip on `N`
  have hNprod : ∏ x ∈ N, A x (τ x) = (-1 : ℤ) ^ N.card * ∏ y ∈ Nτ, A y (τ y) := by
    rw [hNτ, Finset.prod_image hinjN]
    have hterm : ∀ x ∈ N, A x (τ x) = (-1 : ℤ) * A (τ x) (τ (τ x)) := by
      intro x hx
      rw [hτinv]
      have h := hA.2 x (τ x)
      linarith
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
  -- the two pieces of the conjugated product
  have hprodP : ∏ y ∈ P, A y (τ y) =
      (∏ x ∈ S1.filter (fun x => x < τ x), A x (τ x)) * ∏ y ∈ Nτ, A y (τ y) := by
    rw [← hunionP, Finset.prod_union hdisjP]
  have hunionProd : ∏ x ∈ S1, A x (τ x) =
      (∏ x ∈ S1.filter (fun x => x < τ x), A x (τ x)) * ∏ x ∈ N, A x (τ x) := by
    have h := Finset.prod_union (f := fun x => A x (τ x)) hdisj
    rw [hunion] at h
    exact h
  -- `N` is the flipped set of arcs, so it has `pfFlipNum` elements
  have hNFe : N = (Finset.univ.filter (fun i => i < σ i ∧ e (σ i) < e i)).image e := by
    ext x
    constructor
    · intro hx
      rw [hN, Finset.mem_filter] at hx
      obtain ⟨hxS, hxlt⟩ := hx
      rw [hS1, Finset.mem_filter] at hxS
      obtain ⟨-, hxS⟩ := hxS
      rw [Finset.mem_image]
      refine ⟨e⁻¹ x, ?_, Equiv.apply_symm_apply e x⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact hxS
      · have h1 : τ x = e (σ (e⁻¹ x)) := by rw [hτ]; simp
        rw [← h1]
        rw [show e (e⁻¹ x) = x from Equiv.apply_symm_apply e x]
        exact hxlt
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_filter] at hi
      obtain ⟨-, hi1, hi2⟩ := hi
      rw [hN, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hS1, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa using hi1⟩
      · rw [hτapply]
        exact hi2
  have hflip : pfFlipNum e σ = N.card := by
    rw [pfFlipNum, hNFe, Finset.card_image_of_injective _ e.injective]
  show ∏ i ∈ Finset.univ.filter (fun i => i < σ i), A (e i) (e (σ i)) =
      (-1 : ℤ) ^ pfFlipNum e σ *
        ∏ x ∈ Finset.univ.filter (fun x => x < (e * σ * e⁻¹) x), A x ((e * σ * e⁻¹) x)
  calc ∏ i ∈ Finset.univ.filter (fun i => i < σ i), A (e i) (e (σ i))
      = ∏ x ∈ S1, A x (τ x) := hbij
    _ = (∏ x ∈ S1.filter (fun x => x < τ x), A x (τ x)) * ∏ x ∈ N, A x (τ x) :=
        hunionProd
    _ = (∏ x ∈ S1.filter (fun x => x < τ x), A x (τ x)) *
          ((-1 : ℤ) ^ N.card * ∏ y ∈ Nτ, A y (τ y)) := by rw [hNprod]
    _ = (-1 : ℤ) ^ N.card * ((∏ x ∈ S1.filter (fun x => x < τ x), A x (τ x)) *
          ∏ y ∈ Nτ, A y (τ y)) := by ring
    _ = (-1 : ℤ) ^ N.card * ∏ y ∈ P, A y (τ y) := by rw [hprodP]
    _ = (-1 : ℤ) ^ pfFlipNum e σ * ∏ x ∈ P, A x (τ x) := by rw [hflip]
    _ = (-1 : ℤ) ^ pfFlipNum e σ *
          ∏ x ∈ Finset.univ.filter (fun x => x < (e * σ * e⁻¹) x), A x ((e * σ * e⁻¹) x) := by
        rw [hτ, hP]

private lemma pf_length_filter_eq_sum {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases h : p a <;> simp [h, Nat.add_comm]

private lemma pf_even_sum_map {β : Type} (l : List β) (f : β → ℕ) (h : ∀ x ∈ l, Even (f x)) :
    Even (l.map f).sum := by
  induction l with
  | nil => exact Even.zero
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact Even.add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private lemma pf_key_even {n : ℕ} (e : Equiv.Perm (Fin n)) (a x : Fin n) :
    Even ((if e x < e a then 1 else 0) + (if x < a then 1 else 0) +
      (if x < a ∧ e a < e x then 1 else 0) + (if a < x ∧ e x < e a then 1 else 0)) := by
  rcases lt_trichotomy x a with h | h | h
  · have h1 : ¬ a < x := by omega
    by_cases hex : e x < e a
    · have h2 : ¬ e a < e x := by omega
      rw [if_pos hex, if_pos h, if_neg (by omega : ¬ (x < a ∧ e a < e x)),
        if_neg (by omega : ¬ (a < x ∧ e x < e a))]
      norm_num
    · by_cases hea : e a < e x
      · rw [if_neg hex, if_pos h, if_pos (by omega : x < a ∧ e a < e x),
          if_neg (by omega : ¬ (a < x ∧ e x < e a))]
        norm_num
      · exfalso
        have heq : e x = e a := le_antisymm (le_of_not_gt hea) (le_of_not_gt hex)
        exact absurd (e.injective heq) (ne_of_lt h)
  · subst h
    simp
  · have h1 : ¬ x < a := by omega
    by_cases hex : e x < e a
    · have h2 : ¬ e a < e x := by omega
      rw [if_pos hex, if_neg h1, if_neg (by omega : ¬ (x < a ∧ e a < e x)),
        if_pos (by omega : a < x ∧ e x < e a)]
      norm_num
    · by_cases hea : e a < e x
      · rw [if_neg hex, if_neg h1, if_neg (by omega : ¬ (x < a ∧ e a < e x)),
          if_neg (by omega : ¬ (a < x ∧ e x < e a))]
        norm_num
      · exfalso
        have heq : e x = e a := le_antisymm (le_of_not_gt hea) (le_of_not_gt hex)
        exact absurd (e.injective heq) (ne_of_gt h)

private lemma pf_step_parity {n : ℕ} (e : Equiv.Perm (Fin n)) (a : Fin n) (l : List (Fin n)) :
    Even (((l.map e).filter (fun b => b < e a)).length + (l.filter (fun b => b < a)).length +
      (l.filter (fun x => x < a ∧ e a < e x)).length +
      (l.filter (fun x => a < x ∧ e x < e a)).length) := by
  rw [pf_length_filter_eq_sum (l.map e) (fun b => b < e a),
    pf_length_filter_eq_sum l (fun b => b < a),
    pf_length_filter_eq_sum l (fun x => x < a ∧ e a < e x),
    pf_length_filter_eq_sum l (fun x => a < x ∧ e x < e a)]
  simp only [List.map_map, Function.comp_apply]
  rw [← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
  apply pf_even_sum_map
  intro x _
  exact pf_key_even e a x

private def pf_crossInv {n : ℕ} (e : Equiv.Perm (Fin n)) (w : List (Fin n)) : ℕ :=
  (w.map fun x => (w.filter (fun y => y < x ∧ e x < e y)).length).sum

private lemma pf_crossInv_nil {n : ℕ} (e : Equiv.Perm (Fin n)) : pf_crossInv e [] = 0 := rfl

private lemma pf_filter_cons_length {α : Type} (a : α) (l : List α) (p : α → Bool) :
    ((a :: l).filter p).length = (if p a then 1 else 0) + (l.filter p).length := by
  rw [List.filter_cons]
  by_cases h : p a <;> simp [h, Nat.add_comm]

private lemma pf_crossInv_cons {n : ℕ} (e : Equiv.Perm (Fin n)) (a : Fin n) (l : List (Fin n)) :
    pf_crossInv e (a :: l) = (l.filter (fun y => y < a ∧ e a < e y)).length +
      ((l.map (fun x => if a < x ∧ e x < e a then 1 else 0)).sum + pf_crossInv e l) := by
  unfold pf_crossInv
  rw [List.map_cons, List.sum_cons]
  have h0 : ((a :: l).filter (fun y => y < a ∧ e a < e y)).length =
      (l.filter (fun y => y < a ∧ e a < e y)).length := by
    rw [List.filter_cons]; simp
  rw [h0, show (l.map (fun x => ((a :: l).filter (fun y => y < x ∧ e x < e y)).length)).sum =
      (l.map (fun x => (if a < x ∧ e x < e a then 1 else 0) +
        (l.filter (fun y => y < x ∧ e x < e y)).length)).sum from by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [pf_filter_cons_length]
    simp only [decide_eq_true_eq]]
  rw [List.sum_map_add]

private lemma pf_sum_filter_toFinset {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ l.toFinset, if p x then 1 else 0) = (l.filter p).length := by
  rw [List.sum_toFinset _ hl, pf_length_filter_eq_sum]

private lemma pf_crossInv_eq_sum_finset {n : ℕ} (e : Equiv.Perm (Fin n)) (w : List (Fin n))
    (hw : w.Nodup) :
    pf_crossInv e w = ∑ x ∈ w.toFinset, ∑ y ∈ w.toFinset, if y < x ∧ e x < e y then 1 else 0 := by
  unfold pf_crossInv
  rw [← List.sum_toFinset _ hw]
  apply Finset.sum_congr rfl
  intro x _
  exact (pf_sum_filter_toFinset w hw (fun y => y < x ∧ e x < e y)).symm

private lemma pf_invNum_eq_sum {n : ℕ} (e : Equiv.Perm (Fin n)) :
    pfInvNum e = ∑ p : Fin n × Fin n, if p.1 < p.2 ∧ e p.2 < e p.1 then 1 else 0 := by
  rw [pfInvNum, Finset.card_filter]

private lemma pf_crossInv_eq_invNum {n : ℕ} (e : Equiv.Perm (Fin n)) (w : List (Fin n)) (hw : w.Nodup)
    (hfull : ∀ x, x ∈ w) : pf_crossInv e w = pfInvNum e := by
  rw [pf_crossInv_eq_sum_finset e w hw]
  have hwuniv : w.toFinset = Finset.univ := by
    ext x
    simp [hfull x]
  rw [hwuniv]
  have h1 : (∑ x : Fin n, ∑ y : Fin n, if y < x ∧ e x < e y then (1:ℕ) else 0) =
      ∑ p : Fin n × Fin n, (if p.2 < p.1 ∧ e p.1 < e p.2 then (1:ℕ) else 0) := by
    rw [← Finset.sum_product (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (fun p : Fin n × Fin n => if p.2 < p.1 ∧ e p.1 < e p.2 then (1:ℕ) else 0)]
    rfl
  rw [h1, pf_invNum_eq_sum]
  exact Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))
    (fun p : Fin n × Fin n => if p.1 < p.2 ∧ e p.2 < e p.1 then (1:ℕ) else 0)

private lemma pf_even_listInv_map {n : ℕ} (e : Equiv.Perm (Fin n)) (w : List (Fin n)) :
    Even (lInv (w.map e) + lInv w + pf_crossInv e w) := by
  induction w with
  | nil => rw [List.map_nil, pf_crossInv_nil]; exact Even.zero
  | cons a l ih =>
    rw [List.map_cons, lInv_cons, lInv_cons, pf_crossInv_cons]
    have h4 : (l.map (fun x => if a < x ∧ e x < e a then 1 else 0)).sum =
        (l.filter (fun x => a < x ∧ e x < e a)).length :=
      (pf_length_filter_eq_sum l (fun x => a < x ∧ e x < e a)).symm
    rw [h4]
    have hstep := pf_step_parity e a l
    have hsum : Even ((((l.map e).filter (fun b => b < e a)).length +
        (l.filter (fun b => b < a)).length +
        (l.filter (fun x => x < a ∧ e a < e x)).length +
        (l.filter (fun x => a < x ∧ e x < e a)).length) +
        (lInv (l.map e) + lInv l + pf_crossInv e l)) := Even.add hstep ih
    convert hsum using 1
    omega

private lemma pf_mod_two_eq_of_even_add {A B C : ℕ} (h : Even (A + B + C)) : A % 2 = (B + C) % 2 := by
  have h' : Even (A + (B + C)) := by rwa [Nat.add_assoc] at h
  have hiff : Even A ↔ Even (B + C) := Nat.even_add.mp h'
  rcases Nat.mod_two_eq_zero_or_one A with hA | hA
  · rcases Nat.mod_two_eq_zero_or_one (B + C) with hBC | hBC
    · rw [hA, hBC]
    · exfalso
      have h2 : Even (B + C) := hiff.mp (by rw [Nat.even_iff]; exact hA)
      rw [Nat.even_iff, hBC] at h2
      exact absurd h2 (by norm_num)
  · rcases Nat.mod_two_eq_zero_or_one (B + C) with hBC | hBC
    · exfalso
      have h2 : Even A := hiff.mpr (by rw [Nat.even_iff]; exact hBC)
      rw [Nat.even_iff, hA] at h2
      exact absurd h2 (by norm_num)
    · rw [hA, hBC]

private lemma pf_listInv_map_mod {n : ℕ} (e : Equiv.Perm (Fin n)) :
    ∀ (w : List (Fin n)), w.Nodup → (∀ x, x ∈ w) →
      lInv (w.map e) % 2 = (lInv w + pfInvNum e) % 2 := by
  intro w hw hfull
  have h := pf_even_listInv_map e w
  rw [pf_crossInv_eq_invNum e w hw hfull] at h
  exact pf_mod_two_eq_of_even_add h

private lemma pf_neg_one_pow_invNum_eq_sign {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (-1 : ℤ) ^ pfInvNum e = (e.sign : ℤ) := by
  rcases n with _ | _ | m
  · have he : e = 1 := Equiv.ext (fun i => i.elim0)
    subst he
    decide
  · haveI : Subsingleton (Fin (0 + 1)) := ⟨fun a b => Fin.ext (by omega)⟩
    have he : e = 1 := Subsingleton.elim e 1
    subst he
    decide
  · exact (pfSignInvNum (by omega) e).symm

private noncomputable def pfArcSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ p.2 = σ p.1)

private lemma pfArcSet_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ pfArcSet σ ↔ p.1 < p.2 ∧ p.2 = σ p.1 := by
  simp [pfArcSet]

private noncomputable def pfArcList {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (Fin n × Fin n) :=
  (pfArcSet σ).toList.mergeSort (fun p q => decide (p.1 ≤ q.1))

private lemma pfArcList_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (pfArcList σ).Perm (pfArcSet σ).toList :=
  List.mergeSort_perm _ _

private lemma pfArcList_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) : (pfArcList σ).Nodup :=
  (pfArcList_perm σ).nodup_iff.mpr (Finset.nodup_toList _)

private lemma pfArcList_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ pfArcList σ ↔ p.1 < p.2 ∧ p.2 = σ p.1 := by
  rw [(pfArcList_perm σ).mem_iff, Finset.mem_toList, pfArcSet_mem]

private lemma pfArcList_sorted {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    List.Pairwise (fun p q => p.1 ≤ q.1) (pfArcList σ) := by
  have h := List.sorted_mergeSort
    (le := fun p q : Fin n × Fin n => decide (p.1 ≤ q.1))
    (fun a b c (hab : decide (a.1 ≤ b.1) = true) (hbc : decide (b.1 ≤ c.1) = true) => by
      simp only [decide_eq_true_eq] at *
      exact le_trans hab hbc)
    (fun a b => by
      by_cases hab : a.1 ≤ b.1
      · simp [hab]
      · have hba : b.1 ≤ a.1 := by omega
        simp [hba])
    (pfArcSet σ).toList
  exact h.imp (fun {a b} hab => by simpa using hab)

private noncomputable def pfArcWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  (pfArcList σ).flatMap (fun p => [p.1, p.2])

private lemma pfArcWord_mem {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ (σ i) = i) (hfp : ∀ i, σ i ≠ i) (x : Fin n) : x ∈ pfArcWord σ := by
  rw [pfArcWord, List.mem_flatMap]
  rcases lt_or_gt_of_ne (hfp x) with h | h
  · exact ⟨(σ x, x), (pfArcList_mem σ _).mpr ⟨h, (hσ x).symm⟩, by simp⟩
  · exact ⟨(x, σ x), (pfArcList_mem σ _).mpr ⟨h, rfl⟩, by simp⟩

private lemma pfPairwise_lt_of_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Fin n × Fin n)) (hLN : L.Nodup)
    (hmem : ∀ p ∈ L, p.1 < p.2 ∧ p.2 = σ p.1) (hle : List.Pairwise (fun p q => p.1 ≤ q.1) L) :
    List.Pairwise (fun p q => p.1 < q.1) L := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons p l ih =>
      rw [List.nodup_cons] at hLN
      rw [List.pairwise_cons] at hle ⊢
      refine ⟨?_, ih hLN.2 (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) hle.2⟩
      intro q hq
      have hle' := hle.1 q hq
      have hp' := hmem p (List.mem_cons_self ..)
      have hq' := hmem q (List.mem_cons_of_mem _ hq)
      have hne : p.1 ≠ q.1 := by
        intro h
        have h2 : p.2 = q.2 := by rw [hp'.2, hq'.2, h]
        have hpq : p = q := Prod.ext h h2
        exact hLN.1 (by rw [hpq]; exact hq)
      omega

private lemma pfArcWord_nodup {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ (σ i) = i) (_hfp : ∀ i, σ i ≠ i) : (pfArcWord σ).Nodup := by
  have hmem : ∀ p ∈ pfArcList σ, p.1 < p.2 ∧ p.2 = σ p.1 := fun p hp => (pfArcList_mem σ p).mp hp
  have hlt : List.Pairwise (fun p q => p.1 < q.1) (pfArcList σ) :=
    pfPairwise_lt_of_le σ _ (pfArcList_nodup σ) hmem (pfArcList_sorted σ)
  have hdisj : ∀ p ∈ pfArcList σ, ∀ q ∈ pfArcList σ, p.1 < q.1 →
      List.Disjoint [p.1, p.2] [q.1, q.2] := by
    intro p hp q hq hpq
    have hp' := hmem p hp
    have hq' := hmem q hq
    have hne21 : p.2 ≠ q.1 := by
      intro heq
      have hsp : σ p.2 = p.1 := by rw [hp'.2]; exact hσ p.1
      rw [heq] at hsp
      have hq1 : q.1 < q.2 := hq'.1
      have hq2 := hq'.2
      omega
    have hne22 : p.2 ≠ q.2 := fun h => (ne_of_lt hpq) (σ.injective (by rw [← hp'.2, ← hq'.2, h]))
    rw [List.disjoint_left]
    intro x hx hx'
    have hp1 := hp'.1
    have hq1 := hq'.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    omega
  rw [pfArcWord, List.nodup_flatMap]
  constructor
  · intro p hp
    have hp' := hmem p hp
    simp [List.nodup_cons, ne_of_lt hp'.1]
  · refine List.Pairwise.imp_of_mem (p := hlt) (S := fun p q => List.Disjoint [p.1, p.2] [q.1, q.2]) (fun {a b} ha hb hab => ?_)
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact hdisj a ha b hb h
    · exact absurd h (ne_of_lt hab)
    · exact (hdisj b hb a ha h).symm

private lemma pfFilterWordLt {n : ℕ} (b : Fin n) (l : List (Fin n × Fin n))
    (hcd : ∀ q ∈ l, q.1 < q.2) (hne : ∀ q ∈ l, b ≠ q.2) :
    ((l.flatMap (fun q => [q.1, q.2])).filter (fun x => decide (x < b))).length % 2 =
      (l.map (fun q => if q.1 < b ∧ b < q.2 then (1:ℕ) else 0)).sum % 2 := by
  have hpair : ∀ c d : Fin n, ([c, d].filter (fun x => decide (x < b))).length =
      (if c < b then (1:ℕ) else 0) + (if d < b then 1 else 0) := by
    intro c d
    by_cases h1 : c < b <;> by_cases h2 : d < b <;> simp [List.filter_cons, h1, h2]
  induction l with
  | nil => rfl
  | cons q l ih =>
      have hql := hcd q (List.mem_cons_self ..)
      have hqb := hne q (List.mem_cons_self ..)
      have ih' := ih (fun r hr => hcd r (List.mem_cons_of_mem _ hr))
        (fun r hr => hne r (List.mem_cons_of_mem _ hr))
      have hc : (q :: l).flatMap (fun q : Fin n × Fin n => [q.1, q.2]) =
          [q.1, q.2] ++ (l.flatMap (fun q : Fin n × Fin n => [q.1, q.2])) := by
        simp [List.flatMap_cons]
      rw [hc, List.filter_append, List.length_append, hpair, List.map_cons, List.sum_cons]
      split_ifs at ih' ⊢ <;> omega

private lemma pfFlatListInvMod {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Fin n × Fin n))
    (hmem : ∀ p ∈ L, p.1 < p.2 ∧ p.2 = σ p.1)
    (hLN : L.Nodup) (hnd : (L.flatMap (fun p => [p.1, p.2])).Nodup)
    (hle : List.Pairwise (fun p q => p.1 ≤ q.1) L) :
    lInv (L.flatMap (fun p => [p.1, p.2])) % 2 =
      (L.map (fun p => (L.map (fun q => if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then 1 else 0)).sum)).sum % 2 := by
  induction L with
  | nil => rfl
  | cons p l ih =>
      rw [List.nodup_cons] at hLN
      rw [List.pairwise_cons] at hle
      have hnd0 : ([p.1, p.2] ++ l.flatMap (fun q : Fin n × Fin n => [q.1, q.2])).Nodup := hnd
      have hnd' := List.nodup_append.mp hnd0
      have hlt : ∀ q ∈ l, p.1 < q.1 := by
        intro q hq
        have hle' := hle.1 q hq
        have hp' := hmem p (List.mem_cons_self ..)
        have hq' := hmem q (List.mem_cons_of_mem _ hq)
        have hne : p.1 ≠ q.1 := by
          intro h
          have h2 : p.2 = q.2 := by rw [hp'.2, hq'.2, h]
          have hpq : p = q := Prod.ext h h2
          exact hLN.1 (by rw [hpq]; exact hq)
        omega
      have hltne : ∀ q ∈ l, p.2 ≠ q.2 := by
        intro q hq h
        have hm : p.2 ∈ (l.flatMap (fun q : Fin n × Fin n => [q.1, q.2])) := by
          rw [List.mem_flatMap]
          exact ⟨q, hq, by simp [h]⟩
        exact (List.disjoint_left.mp hnd'.2.2) (show p.2 ∈ [p.1, p.2] by simp) hm
      have hmem' : ∀ q ∈ l, q.1 < q.2 ∧ q.2 = σ q.1 := fun q hq => hmem q (List.mem_cons_of_mem _ hq)
      have ih' := ih hmem' hLN.2 hnd'.2.1 hle.2
      have hW1 : ((l.flatMap (fun q => [q.1, q.2])).filter (fun x => decide (x < p.1))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_flatMap] at hx
        obtain ⟨q, hq, hxq⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxq
        have hlt' := hlt q hq
        have hq1 := (hmem' q hq).1
        simp only [decide_eq_true_eq]
        rcases hxq with rfl | rfl <;> omega
      have hW2 := pfFilterWordLt p.2 l (fun q hq => (hmem' q hq).1) hltne
      have hflat_cons : (p :: l).flatMap (fun q : Fin n × Fin n => [q.1, q.2]) =
          [p.1, p.2] ++ (l.flatMap (fun q => [q.1, q.2])) := by
        simp [List.flatMap_cons]
      rw [hflat_cons, lPairAppendInv, hW1]
      have hp' := hmem p (List.mem_cons_self ..)
      have hm1 : ((p :: l).map (fun q => if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then (1:ℕ) else 0)).sum =
          (l.map (fun q => if q.1 < p.2 ∧ p.2 < q.2 then (1:ℕ) else 0)).sum := by
        rw [List.map_cons, List.sum_cons, if_neg (by simp : ¬ (p.1 < p.1 ∧ p.1 < p.2 ∧ p.2 < p.2)), zero_add]
        congr 1
        apply List.map_congr_left
        intro q hq
        simp [hlt q hq]
      have hm2 : (l.map (fun p' => ((p :: l).map
          (fun q => if p'.1 < q.1 ∧ q.1 < p'.2 ∧ p'.2 < q.2 then (1:ℕ) else 0)).sum)) =
          (l.map (fun p' => (l.map (fun q => if p'.1 < q.1 ∧ q.1 < p'.2 ∧ p'.2 < q.2 then 1 else 0)).sum)) := by
        apply List.map_congr_left
        intro p' hp'
        rw [List.map_cons, List.sum_cons]
        have hp'1 := hlt p' hp'
        rw [if_neg (by omega : ¬ (p'.1 < p.1 ∧ p.1 < p'.2 ∧ p'.2 < p.2)), zero_add]
      have hRHS : (((p :: l).map (fun p' => ((p :: l).map
          (fun q => if p'.1 < q.1 ∧ q.1 < p'.2 ∧ p'.2 < q.2 then (1:ℕ) else 0)).sum)).sum) =
          (l.map (fun q => if q.1 < p.2 ∧ p.2 < q.2 then 1 else 0)).sum +
            (l.map (fun p' => (l.map (fun q => if p'.1 < q.1 ∧ q.1 < p'.2 ∧ p'.2 < q.2 then 1 else 0)).sum)).sum := by
        rw [List.map_cons, List.sum_cons, hm1, hm2]
      rw [hRHS]
      rw [if_neg (not_lt.mpr (le_of_lt hp'.1))]
      omega

private lemma pfCrossNumModArcWord {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ (σ i) = i) (hfp : ∀ i, σ i ≠ i) :
    crossNum σ % 2 = lInv (pfArcWord σ) % 2 := by
  have hLN : (pfArcList σ).Nodup := pfArcList_nodup σ
  have hmem : ∀ p ∈ pfArcList σ, p.1 < p.2 ∧ p.2 = σ p.1 := fun p hp => (pfArcList_mem σ p).mp hp
  have hnd : ((pfArcList σ).flatMap (fun p : Fin n × Fin n => [p.1, p.2])).Nodup :=
    pfArcWord_nodup σ hσ hfp
  have hle := pfArcList_sorted σ
  have hpar := pfFlatListInvMod σ (pfArcList σ) hmem hLN hnd hle
  have hsum_eq : crossNum σ =
      ((pfArcList σ).map (fun p => ((pfArcList σ).map
        (fun q => if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then (1:ℕ) else 0)).sum)).sum := by
    have hc_def : crossNum σ =
        (((Finset.univ.filter (fun i : Fin n => i < σ i)) ×ˢ
          (Finset.univ.filter (fun i : Fin n => i < σ i))).filter
            (fun p : Fin n × Fin n => p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.1 < σ p.2)).card := rfl
    have hcard_eq : (((pfArcList σ).toFinset ×ˢ (pfArcList σ).toFinset).filter
        (fun pq => pq.1.1 < pq.2.1 ∧ pq.2.1 < pq.1.2 ∧ pq.1.2 < pq.2.2)).card =
        ((pfArcList σ).map (fun p => ((pfArcList σ).map
          (fun q => if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then (1:ℕ) else 0)).sum)).sum := by
      rw [Finset.card_filter, Finset.sum_product, ← List.sum_toFinset _ hLN]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← List.sum_toFinset _ hLN]
    rw [hc_def, ← hcard_eq]
    apply Finset.card_bij (fun r _ => ((r.1, σ r.1), (r.2, σ r.2)))
    · intro r hr
      obtain ⟨hrp, hrc⟩ := Finset.mem_filter.mp hr
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hrp
      have hri := (Finset.mem_filter.mp hs1).2
      have hrj := (Finset.mem_filter.mp hs2).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hrc⟩
      · exact List.mem_toFinset.mpr ((pfArcList_mem σ _).mpr ⟨hri, rfl⟩)
      · exact List.mem_toFinset.mpr ((pfArcList_mem σ _).mpr ⟨hrj, rfl⟩)
    · intro a ha b hb hab
      have hab' : ((a.1, σ a.1), (a.2, σ a.2)) = ((b.1, σ b.1), (b.2, σ b.2)) := hab
      exact Prod.ext (Prod.mk.inj (Prod.mk.inj hab').1).1 (Prod.mk.inj (Prod.mk.inj hab').2).1
    · intro pq hpq
      have hpS := Finset.mem_product.mp (Finset.mem_filter.mp hpq).1
      have hp1 := (pfArcList_mem σ pq.1).mp (List.mem_toFinset.mp hpS.1)
      have hp2 := (pfArcList_mem σ pq.2).mp (List.mem_toFinset.mp hpS.2)
      have hcond := (Finset.mem_filter.mp hpq).2
      refine ⟨(pq.1.1, pq.2.1), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, by change pq.1.1 < σ pq.1.1; rw [← hp1.2]; exact hp1.1⟩
        · apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, by change pq.2.1 < σ pq.2.1; rw [← hp2.2]; exact hp2.1⟩
        · change pq.1.1 < pq.2.1 ∧ pq.2.1 < σ pq.1.1 ∧ σ pq.1.1 < σ pq.2.1
          have h1 := hp1.2
          have h2 := hp2.2
          omega
      · have e1 : (pq.1.1, σ pq.1.1) = pq.1 := by rw [← hp1.2]
        have e2 : (pq.2.1, σ pq.2.1) = pq.2 := by rw [← hp2.2]
        rw [e1, e2]
  rw [pfArcWord]
  rw [← hsum_eq] at hpar
  omega
end PfSwapClean

/-- 31. Theorem: swapping columns `p`, `q` and then rows `p`, `q` of an
antisymmetric `A` gives an antisymmetric `C` with `pf(C) = -pf(A)`. -/
theorem pfaffian_swap (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (p q : Fin n) (hpq : p ≠ q) :
    IsAntisymmetric n (A.submatrix (Equiv.swap p q) (Equiv.swap p q)) ∧
      pfaffian n (A.submatrix (Equiv.swap p q) (Equiv.swap p q)) = -pfaffian n A := by
  have hlen2 : ∀ (a c d : Fin n), ([c, d].filter (fun y => decide (y < a))).length =
      (if c < a then (1:ℕ) else 0) + (if d < a then 1 else 0) := by
    intro a c d
    by_cases h1 : c < a <;> by_cases h2 : d < a <;> simp [List.filter_cons, h1, h2]
  have hcross4 : ∀ (a b c d : Fin n), a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      ((([c, d].filter (fun y => decide (y < a))).length +
        ([c, d].filter (fun y => decide (y < b))).length) +
      (([a, b].filter (fun y => decide (y < c))).length +
        ([a, b].filter (fun y => decide (y < d))).length)) = 4 := by
    intro a b c d hac had hbc hbd
    simp only [hlen2]
    have h1 : (if c < a then (1:ℕ) else 0) + (if a < c then 1 else 0) = 1 := by
      by_cases h : c < a <;> simp [h] <;> omega
    have h2 : (if d < a then (1:ℕ) else 0) + (if a < d then 1 else 0) = 1 := by
      by_cases h : d < a <;> simp [h] <;> omega
    have h3 : (if c < b then (1:ℕ) else 0) + (if b < c then 1 else 0) = 1 := by
      by_cases h : c < b <;> simp [h] <;> omega
    have h4 : (if d < b then (1:ℕ) else 0) + (if b < d then 1 else 0) = 1 := by
      by_cases h : d < b <;> simp [h] <;> omega
    omega
  have hflat_perm : ∀ (L₁ L₂ : List (Fin n × Fin n)), L₁.Perm L₂ →
      (List.flatMap (fun p : Fin n × Fin n => [p.1, p.2]) L₁).Nodup →
      lInv (List.flatMap (fun p : Fin n × Fin n => [p.1, p.2]) L₁) % 2 =
        lInv (List.flatMap (fun p : Fin n × Fin n => [p.1, p.2]) L₂) % 2 := by
    intro L₁ L₂ h
    induction h with
    | nil => intro _; rfl
    | cons p hperm ih =>
        intro hnd
        simp only [List.flatMap_cons] at hnd ⊢
        rw [lPairAppendInv, lPairAppendInv]
        have hnd' := (List.nodup_append.mp hnd).2.1
        have hih := ih hnd'
        have hpW := hperm.flatMap (f := fun p : Fin n × Fin n => [p.1, p.2])
          (g := fun p : Fin n × Fin n => [p.1, p.2]) (fun a _ => List.Perm.refl _)
        have hfa := List.Perm.length_eq (hpW.filter (fun y => decide (y < p.1)))
        have hfb := List.Perm.length_eq (hpW.filter (fun y => decide (y < p.2)))
        omega
    | swap x y l =>
        intro hnd
        simp only [List.flatMap_cons] at hnd ⊢
        simp only [lPairAppendInv, List.filter_append, List.length_append]
        have hnd4 : (y.1 :: y.2 :: x.1 :: x.2 ::
            List.flatMap (fun p : Fin n × Fin n => [p.1, p.2]) l).Nodup := hnd
        simp [List.nodup_cons] at hnd4
        have hX := hcross4 x.1 x.2 y.1 y.2 (by tauto) (by tauto) (by tauto) (by tauto)
        have e1 := hlen2 x.1 y.1 y.2
        have e2 := hlen2 x.2 y.1 y.2
        have e3 := hlen2 y.1 x.1 x.2
        have e4 := hlen2 y.2 x.1 x.2
        omega
    | trans h₁ h₂ ih₁ ih₂ =>
        intro hnd
        have hpW := h₁.flatMap (f := fun p : Fin n × Fin n => [p.1, p.2])
          (g := fun p : Fin n × Fin n => [p.1, p.2]) (fun a _ => List.Perm.refl _)
        have h1 := ih₁ hnd
        have h2 := ih₂ (hpW.nodup_iff.mp hnd)
        omega
  have hmap_perm : ∀ (L : List (Fin n × Fin n)) (g : Fin n × Fin n → Fin n × Fin n),
      (∀ p ∈ L, g p = p ∨ g p = (p.2, p.1)) →
      (List.flatMap (fun q : Fin n × Fin n => [q.1, q.2]) (L.map g)).Perm
        (List.flatMap (fun q : Fin n × Fin n => [q.1, q.2]) L) := by
    intro L
    induction L with
    | nil => intro g _; exact List.Perm.nil
    | cons p L ihL =>
        intro g hg
        have hp : g p = p ∨ g p = (p.2, p.1) := hg p (List.mem_cons_self ..)
        have hih := ihL g (fun q hq => hg q (List.mem_cons_of_mem _ hq))
        rcases hp with h | h
        · simp only [List.map_cons, List.flatMap_cons, h]
          exact List.Perm.cons p.1 (List.Perm.cons p.2 hih)
        · simp only [List.map_cons, List.flatMap_cons, h]
          have step1 : (p.2 :: p.1 ::
              List.flatMap (fun q : Fin n × Fin n => [q.1, q.2]) (L.map g)).Perm
              (p.2 :: p.1 :: List.flatMap (fun q : Fin n × Fin n => [q.1, q.2]) L) :=
            List.Perm.cons p.2 (List.Perm.cons p.1 hih)
          exact step1.trans (List.Perm.swap p.1 p.2 _)
  have hflip_par : ∀ (L : List (Fin n × Fin n)) (g : Fin n × Fin n → Fin n × Fin n),
      (∀ p ∈ L, p.1 ≠ p.2) →
      (∀ p ∈ L, g p = p ∨ g p = (p.2, p.1)) →
      lInv (List.flatMap (fun q : Fin n × Fin n => [q.1, q.2]) (L.map g)) % 2 =
        (lInv (List.flatMap (fun q : Fin n × Fin n => [q.1, q.2]) L) +
          (L.filter (fun p => decide (g p ≠ p))).length) % 2 := by
    intro L
    induction L with
    | nil => intro g _ _; rfl
    | cons p L ih =>
        intro g hne hg
        have hp : p.1 ≠ p.2 := hne p (List.mem_cons_self ..)
        have hne' : ∀ q ∈ L, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
        have hg' : ∀ q ∈ L, g q = q ∨ g q = (q.2, q.1) := fun q hq => hg q (List.mem_cons_of_mem _ hq)
        have hih := ih g hne' hg'
        have hWP := hmap_perm L g hg'
        have hfa := List.Perm.length_eq (hWP.filter (fun x => decide (x < p.1)))
        have hfb := List.Perm.length_eq (hWP.filter (fun x => decide (x < p.2)))
        have hfl : ((p :: L).filter (fun q => decide (g q ≠ q))).length =
            (if g p ≠ p then (1:ℕ) else 0) +
              (L.filter (fun q => decide (g q ≠ q))).length := by
          by_cases h : g p ≠ p
          · simp [List.filter_cons, h, Nat.add_comm]
          · simp [List.filter_cons, h]
        have hL1 : List.flatMap (fun q : Fin n × Fin n => [q.1, q.2]) ((p :: L).map g) =
            [(g p).1, (g p).2] ++ List.flatMap (fun q : Fin n × Fin n => [q.1, q.2]) (L.map g) := by
          simp [List.flatMap_cons]
        have hL2 : List.flatMap (fun q : Fin n × Fin n => [q.1, q.2]) (p :: L) =
            [p.1, p.2] ++ List.flatMap (fun q : Fin n × Fin n => [q.1, q.2]) L := by
          simp [List.flatMap_cons]
        rw [hL1, hL2, lPairAppendInv (g p).1 (g p).2,
          lPairAppendInv p.1 p.2]
        rcases hg p (List.mem_cons_self ..) with hgp | hgp
        · have hif : (if g p ≠ p then (1:ℕ) else 0) = 0 := by simp [hgp]
          rw [hif] at hfl
          simp only [hgp] at hfl ⊢
          split_ifs at hfl ⊢ <;> omega
        · have hflip_ne : (p.2, p.1) ≠ p := fun h => hp (Prod.mk.inj h).2
          have hif : (if g p ≠ p then (1:ℕ) else 0) = 1 := by simp [hgp, hflip_ne]
          rw [hif] at hfl
          simp only [hgp] at hfl ⊢
          split_ifs at hfl ⊢ <;> omega
  have hgen : ∀ (e : Equiv.Perm (Fin n)),
      pfaffian n (A.submatrix e e) = (e.sign : ℤ) * pfaffian n A := by
    intro e
    have hconj_invol : ∀ (f : Equiv.Perm (Fin n)) (σ : FpfInvol n) (i : Fin n),
        (f * σ.1 * f⁻¹) ((f * σ.1 * f⁻¹) i) = i := by
      intro f σ i
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      rw [show f⁻¹ (f (σ.1 (f⁻¹ i))) = σ.1 (f⁻¹ i) from Equiv.symm_apply_apply f _]
      rw [σ.2.1]
      exact Equiv.apply_symm_apply f i
    have hconj_fpf : ∀ (f : Equiv.Perm (Fin n)) (σ : FpfInvol n) (i : Fin n),
        (f * σ.1 * f⁻¹) i ≠ i := by
      intro f σ i hi
      apply σ.2.2 (f⁻¹ i)
      have h4 : (f * σ.1 * f⁻¹) i = f (σ.1 (f⁻¹ i)) := rfl
      rw [h4] at hi
      exact f.injective (hi.trans (Equiv.apply_symm_apply f i).symm)
    let Φ : FpfInvol n ≃ FpfInvol n :=
      { toFun := fun σ => ⟨e * σ.1 * e⁻¹, hconj_invol e σ, hconj_fpf e σ⟩
        invFun := fun τ => ⟨e⁻¹ * τ.1 * (e⁻¹)⁻¹, hconj_invol e⁻¹ τ, hconj_fpf e⁻¹ τ⟩
        left_inv := fun σ => by
          apply Subtype.ext
          apply Equiv.ext
          intro i
          simp [Equiv.Perm.mul_apply]
        right_inv := fun τ => by
          apply Subtype.ext
          apply Equiv.ext
          intro i
          simp [Equiv.Perm.mul_apply] }
    have hpow : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℤ) ^ a = (-1) ^ b := by
      intro a b hab
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · exact (Nat.even_iff.mpr ha).neg_one_pow.trans (Nat.even_iff.mpr hb).neg_one_pow.symm
      · omega
      · omega
      · exact (Nat.odd_iff.mpr ha).neg_one_pow.trans (Nat.odd_iff.mpr hb).neg_one_pow.symm
    rw [pfaffian_eq_pfPerm, pfaffian_eq_pfPerm]
    show pfPerm (A.submatrix e e) = (e.sign : ℤ) * pfPerm A
    rw [pfPerm, pfPerm, Finset.mul_sum]
    rw [← Equiv.sum_comp Φ (fun τ : FpfInvol n =>
      (e.sign : ℤ) * ((-1 : ℤ) ^ crossNum τ.1 *
        ∏ i ∈ Finset.univ.filter (fun i => i < τ.1 i), A i (τ.1 i)))]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hσinv : ∀ i, σ.1 (σ.1 i) = i := σ.2.1
    have hσfp : ∀ i, σ.1 i ≠ i := σ.2.2
    let τ' : Equiv.Perm (Fin n) := e * σ.1 * e⁻¹
    have hΦσ : (Φ σ).1 = τ' := rfl
    rw [hΦσ]
    have hτinv : ∀ i, τ' (τ' i) = i := hconj_invol e σ
    have hτfp : ∀ i, τ' i ≠ i := hconj_fpf e σ
    have hτe : ∀ y, τ' (e y) = e (σ.1 y) := by
      intro y
      show e (σ.1 (e⁻¹ (e y))) = e (σ.1 y)
      simp
    have hprod : (∏ i ∈ Finset.univ.filter (fun i => i < σ.1 i), (A.submatrix e e) i (σ.1 i)) =
        (-1 : ℤ) ^ pfFlipNum e σ.1 *
          ∏ x ∈ Finset.univ.filter (fun x => x < τ' x), A x (τ' x) := by
      exact pfProdConj A hA e σ.1 hσinv hσfp
    rw [hprod]
    -- Parity computation for the sign factor.
    have hLnod : (pfArcList σ.1).Nodup := pfArcList_nodup σ.1
    have hLmem : ∀ p, p ∈ pfArcList σ.1 ↔ p.1 < p.2 ∧ p.2 = σ.1 p.1 :=
      fun p => pfArcList_mem σ.1 p

    let normPair : Fin n × Fin n → Fin n × Fin n :=
      fun r => if r.1 < r.2 then r else (r.2, r.1)
    let q : Fin n × Fin n → Fin n × Fin n := fun p => normPair (e p.1, e p.2)
    have hq_val : ∀ p, q p = (if e p.1 < e p.2 then (e p.1, e p.2) else (e p.2, e p.1)) := fun p => rfl
    have hmem_iff : ∀ x, x ∈ (pfArcList σ.1).map q ↔ x ∈ pfArcList τ' := by
      intro x
      constructor
      · intro hx
        rw [List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have hp' := (hLmem p).mp hp
        rw [pfArcList_mem]
        have hτep : τ' (e p.1) = e p.2 := by rw [hτe, ← hp'.2]
        have hτep2 : τ' (e p.2) = e p.1 := by
          have hp2' : σ.1 p.2 = p.1 := by rw [hp'.2, hσinv]
          rw [hτe, hp2']
        by_cases hlt : e p.1 < e p.2
        · rw [hq_val, if_pos hlt]
          exact ⟨hlt, hτep.symm⟩
        · have hgt : e p.2 < e p.1 := by
            have hne : e p.1 ≠ e p.2 := fun h => (ne_of_lt hp'.1) (e.injective h)
            omega
          rw [hq_val, if_neg hlt]
          exact ⟨hgt, hτep2.symm⟩
      · intro hx
        have hx' := (pfArcList_mem τ' x).mp hx
        have hx1 : x.1 = e (e⁻¹ x.1) := (Equiv.apply_symm_apply e x.1).symm
        have hx2 : x.2 = e (σ.1 (e⁻¹ x.1)) := by
          rw [hx'.2]
          conv_lhs => rw [hx1]
          exact hτe _
        have hlt_x : x.1 < x.2 := hx'.1
        rw [List.mem_map]
        rcases lt_or_gt_of_ne (hσfp (e⁻¹ x.1)).symm with hlt | hgt
        · refine ⟨(e⁻¹ x.1, σ.1 (e⁻¹ x.1)), (hLmem _).mpr ⟨hlt, rfl⟩, ?_⟩
          simp only [hq_val]
          rw [if_pos (by omega)]
          exact Prod.ext hx1.symm hx2.symm
        · refine ⟨(σ.1 (e⁻¹ x.1), e⁻¹ x.1), (hLmem _).mpr ⟨hgt, (hσinv _).symm⟩, ?_⟩
          simp only [hq_val]
          rw [if_neg (by omega)]
          exact Prod.ext hx1.symm hx2.symm
    have hinj_q : ∀ a ∈ pfArcList σ.1, ∀ b ∈ pfArcList σ.1, q a = q b → a = b := by
      intro a ha b hb hab
      have ha' := (hLmem a).mp ha
      have hb' := (hLmem b).mp hb
      rw [hq_val, hq_val] at hab
      by_cases hal : e a.1 < e a.2 <;> by_cases hbl : e b.1 < e b.2
      · rw [if_pos hal, if_pos hbl] at hab
        have h1 : a.1 = b.1 := e.injective (Prod.mk.inj hab).1
        have h2 : a.2 = b.2 := by rw [ha'.2, hb'.2, h1]
        exact Prod.ext h1 h2
      · rw [if_pos hal, if_neg hbl] at hab
        have h1 : a.1 = b.2 := e.injective (Prod.mk.inj hab).1
        have h2 : a.2 = b.1 := e.injective (Prod.mk.inj hab).2
        have hlt := ha'.1
        have hltb := hb'.1
        exfalso; omega
      · rw [if_neg hal, if_pos hbl] at hab
        have h1 : a.2 = b.1 := e.injective (Prod.mk.inj hab).1
        have h2 : a.1 = b.2 := e.injective (Prod.mk.inj hab).2
        have hlt := ha'.1
        have hltb := hb'.1
        exfalso; omega
      · rw [if_neg hal, if_neg hbl] at hab
        have h1 : a.1 = b.1 := e.injective (Prod.mk.inj hab).2
        have h2 : a.2 = b.2 := by rw [ha'.2, hb'.2, h1]
        exact Prod.ext h1 h2
    have hL₂nod : ((pfArcList σ.1).map q).Nodup :=
      List.Nodup.map_on hinj_q hLnod
    have hpermL : (pfArcList τ').Perm ((pfArcList σ.1).map q) := by
      apply List.perm_of_nodup_nodup_toFinset_eq (pfArcList_nodup τ') hL₂nod
      ext x
      rw [List.mem_toFinset, List.mem_toFinset]
      exact (hmem_iff x).symm
    have hndτ : (List.flatMap (fun p : Fin n × Fin n => [p.1, p.2]) (pfArcList τ')).Nodup :=
      pfArcWord_nodup τ' hτinv hτfp
    have h4' : lInv (pfArcWord τ') % 2 =
        lInv (List.flatMap (fun p : Fin n × Fin n => [p.1, p.2]) ((pfArcList σ.1).map q)) % 2 :=
      hflat_perm _ _ hpermL hndτ
    have hne₁ : ∀ p ∈ (pfArcList σ.1).map (fun p => (e p.1, e p.2)), p.1 ≠ p.2 := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨r, hr, rfl⟩ := hp
      have hr' := (hLmem r).mp hr
      exact fun h => (ne_of_lt hr'.1) (e.injective h)
    have hg₁ : ∀ p ∈ (pfArcList σ.1).map (fun p => (e p.1, e p.2)),
        normPair p = p ∨ normPair p = (p.2, p.1) := by
      intro p _
      by_cases h : p.1 < p.2
      · exact Or.inl (by show (if p.1 < p.2 then p else (p.2, p.1)) = p; rw [if_pos h])
      · exact Or.inr (by show (if p.1 < p.2 then p else (p.2, p.1)) = (p.2, p.1); rw [if_neg h])
    have h5 := hflip_par _ normPair hne₁ hg₁
    have hmapq : ((pfArcList σ.1).map (fun p => (e p.1, e p.2))).map normPair =
        (pfArcList σ.1).map q := by
      rw [List.map_map]
      rfl
    rw [hmapq] at h5
    -- Rewrite the base word and the flip count in `h5`.
    have hw1 : List.flatMap (fun p : Fin n × Fin n => [p.1, p.2])
        ((pfArcList σ.1).map (fun p => (e p.1, e p.2))) =
        (pfArcWord σ.1).map e := by
      change List.flatMap (fun r : Fin n × Fin n => [r.1, r.2])
        ((pfArcList σ.1).map (fun p => (e p.1, e p.2))) =
          (List.flatMap (fun p : Fin n × Fin n => [p.1, p.2]) (pfArcList σ.1)).map e
      rw [List.map_flatMap, List.flatMap_map]
      simp
    have hfc : (((( pfArcList σ.1).map (fun p => (e p.1, e p.2))).filter
        (fun p => decide (normPair p ≠ p))).length) = pfFlipNum e σ.1 := by
      rw [List.filter_map, List.length_map]
      have hfilter_eq : ((pfArcList σ.1).filter
          ((fun p => decide (normPair p ≠ p)) ∘ (fun p => (e p.1, e p.2)))) =
          (pfArcList σ.1).filter (fun p => decide (e p.2 < e p.1)) := by
        apply List.filter_congr
        intro x hx
        have hx' := (hLmem x).mp hx
        have hne : e x.1 ≠ e x.2 := fun h => (ne_of_lt hx'.1) (e.injective h)
        by_cases hlt : e x.1 < e x.2
        · have h2 : ¬ e x.2 < e x.1 := by omega
          simp [Function.comp_apply, normPair, hlt, h2]
        · have hgt : e x.2 < e x.1 := by omega
          have h1 : normPair (e x.1, e x.2) ≠ (e x.1, e x.2) := by
            show (if e x.1 < e x.2 then (e x.1, e x.2) else (e x.2, e x.1)) ≠ (e x.1, e x.2)
            rw [if_neg hlt]
            exact fun h => hne (Prod.mk.inj h).2
          simp [Function.comp_apply, h1, hgt]
      rw [hfilter_eq]
      rw [← List.toFinset_card_of_nodup (hLnod.filter _), List.toFinset_filter]
      simp only [decide_eq_true_eq]
      change _ = (Finset.univ.filter (fun i => i < σ.1 i ∧ e (σ.1 i) < e i)).card
      refine Finset.card_bij (fun (p : Fin n × Fin n) _ => p.1) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        have hpL : p ∈ pfArcList σ.1 := List.mem_toFinset.mp hp.1
        have hp' := (hLmem p).mp hpL
        exact ⟨Finset.mem_univ _, by rw [← hp'.2]; exact ⟨hp'.1, hp.2⟩⟩
      · intro a ha b hb hab
        have haL : a ∈ pfArcList σ.1 :=
          List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
        have hbL : b ∈ pfArcList σ.1 :=
          List.mem_toFinset.mp (Finset.mem_filter.mp hb).1
        have ha' := (hLmem a).mp haL
        have hb' := (hLmem b).mp hbL
        have hab' : a.1 = b.1 := hab
        exact Prod.ext hab' (by rw [ha'.2, hb'.2, hab'])
      · intro i hi
        rw [Finset.mem_filter] at hi
        refine ⟨(i, σ.1 i), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨List.mem_toFinset.mpr ((hLmem _).mpr ⟨hi.2.1, rfl⟩), hi.2.2⟩
    rw [hw1, hfc] at h5
    have hc1 := pfCrossNumModArcWord σ.1 hσinv hσfp
    have hc2 := pfCrossNumModArcWord τ' hτinv hτfp
    have hm := pf_listInv_map_mod e (pfArcWord σ.1)
      (pfArcWord_nodup σ.1 hσinv hσfp) (pfArcWord_mem σ.1 hσinv hσfp)
    have hparity : (crossNum σ.1 + pfFlipNum e σ.1) % 2 =
        (pfInvNum e + crossNum τ') % 2 := by omega
    have hpow_eq := hpow _ _ hparity
    rw [pow_add, pow_add, pf_neg_one_pow_invNum_eq_sign] at hpow_eq
    have hs := congrArg (fun z : ℤ => z * (∏ x ∈ Finset.univ.filter (fun x => x < τ' x), A x (τ' x))) hpow_eq
    simpa only [mul_assoc] using hs
  refine ⟨IsAntisymmetric.submatrix A hA _, ?_⟩
  have h := hgen (Equiv.swap p q)
  rw [Equiv.Perm.sign_swap hpq] at h
  simpa using h

/-- 32. Theorem: if columns `p`, `q` (`p ≠ q`) of an antisymmetric `A` are equal
(hence rows `p`, `q` too), then `pf(A) = 0`. -/
theorem pfaffian_eq_zero_of_equal_columns (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (p q : Fin n) (hpq : p ≠ q)
    (hcol : ∀ i, A i p = A i q) : pfaffian n A = 0 := by
  have hswap := pfaffian_swap n A hA p q hpq
  have hAq : ∀ j, A q j = A p j := by
    intro j
    have h1 := hA.2 q j
    have h2 := hA.2 p j
    have h3 := hcol j
    linarith
  have h0p : A p p = 0 := hA.1 p
  have h0q : A q q = 0 := hA.1 q
  have heq : A.submatrix (Equiv.swap p q) (Equiv.swap p q) = A := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2 h3 h4 <;> simp_all [hAq, hcol]
  rw [heq] at hswap
  have hpf := hswap.2
  linarith



open Matrix Module

namespace PfSignSq

/-! ## The determinant of the standard symplectic matrix -/

/-- `det J = 1` for `J = [[0, -1], [1, 0]]`. -/
theorem det_J {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R] :
    (J l R).det = 1 := by
  have hJ : J l R * fromBlocks (1 : Matrix l l R) (1 : Matrix l l R) (0 : Matrix l l R)
      (1 : Matrix l l R) = fromBlocks (0 : Matrix l l R) (-1) (1 : Matrix l l R)
      (1 : Matrix l l R) := by
    rw [J, fromBlocks_multiply]
    simp
  have h1 : (fromBlocks (1 : Matrix l l R) (1 : Matrix l l R) (0 : Matrix l l R)
      (1 : Matrix l l R)).det = 1 := by
    rw [det_fromBlocks_zero₂₁]
    simp
  have h2 : (fromBlocks (0 : Matrix l l R) (-1) (1 : Matrix l l R)
      (1 : Matrix l l R)).det = 1 := by
    rw [det_fromBlocks_one₂₂]
    simp
  have := congrArg Matrix.det hJ
  rwa [Matrix.det_mul, h1, mul_one, h2] at this

/-! ## The symplectic basis of a nondegenerate alternating form

Inlined from `TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis` (and the helpers it uses from
`TauCeti.LinearAlgebra.BilinearForm.Orthogonal`), over a finite-dimensional space. -/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- In a space spanned by a family of subspaces paired trivially by `B` except along an involution
`σ`, a nonzero vector of `W i` pairs nontrivially with some vector of `W (σ i)`. -/
theorem exists_mem_apply_ne_zero_of_iSup_eq_top {B : LinearMap.BilinForm K V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {ι : Type*} {W : ι → Submodule K V} {σ : ι → ι}
    (hσ : Function.Involutive σ) (hW : ⨆ i, W i = ⊤)
    (horth : ∀ i j, j ≠ σ i → ∀ v ∈ W i, ∀ w ∈ W j, B v w = 0)
    {i : ι} {v : V} (hv : v ∈ W i) (hv0 : v ≠ 0) : ∃ w ∈ W (σ i), B w v ≠ 0 := by
  by_contra! hcon
  refine hv0 (hnd v fun u => ?_)
  have hu : u ∈ ⨆ i, W i := hW ▸ Submodule.mem_top
  refine Submodule.iSup_induction (p := W) hu (motive := fun u => B v u = 0)
    (fun j u hu => ?_) (by simp) (fun x y hx hy => by simp [hx, hy])
  by_cases hj : j = σ i
  · exact hB.isRefl u v (hcon u (hj ▸ hu))
  · exact hB.isRefl u v (horth j i (fun hi => hj (by rw [hi, hσ])) u hu v hv)

section Hyperbolic

variable {B : LinearMap.BilinForm K V} (hB : B.IsAlt) {e f : V} (hfe : B f e = 1)
include hB hfe

omit [FiniteDimensional K V] in
/-- If `B f e = 1` for an alternating form, then `B e f = -1`. -/
theorem apply_eq_neg_one_of_apply_eq_one : B e f = -1 := by
  have h : -(B e) f = 1 := by rw [LinearMap.BilinForm.IsAlt.neg_eq hB, hfe]
  have h3 := congrArg Neg.neg h
  simpa using h3

omit [FiniteDimensional K V] in
/-- Pairing `e` of a hyperbolic pair `e, f` with `a • e + b • f` gives `-b`. -/
theorem apply_smul_add_smul_fst (a b : K) : B e (a • e + b • f) = -b := by
  simp [apply_eq_neg_one_of_apply_eq_one hB hfe, hB.self_eq_zero, smul_eq_mul]

omit [FiniteDimensional K V] in
/-- Pairing `f` of a hyperbolic pair `e, f` with `a • e + b • f` gives `a`. -/
theorem apply_smul_add_smul_snd (a b : K) : B f (a • e + b • f) = a := by
  simp [hfe, hB.self_eq_zero, smul_eq_mul]

omit [FiniteDimensional K V] in
/-- Two vectors pairing to `1` under an alternating form are linearly independent. -/
theorem linearIndependent_pair_of_apply_eq_one : LinearIndependent K ![e, f] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (B f) hst
  have h2 := congrArg (B e) hst
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hfe,
    hB.self_eq_zero, mul_zero, add_zero, map_zero] at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  rw [apply_eq_neg_one_of_apply_eq_one hB hfe] at h2
  have h4 : t * (-1) = 0 := by simpa using h2
  simpa using h4

omit [FiniteDimensional K V] in
/-- The projection `u ↦ u - B f u • e + B e u • f` lands in the orthogonal complement of the span
of the hyperbolic pair `e, f`. -/
theorem sub_smul_add_smul_mem_orthogonal_span_pair (u : V) :
    u - B f u • e + B e u • f ∈ B.orthogonal (Submodule.span K {e, f}) := by
  have hef : B e f = -1 := apply_eq_neg_one_of_apply_eq_one hB hfe
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  rw [LinearMap.BilinForm.isOrtho_def]
  rw [Submodule.mem_span_pair] at hn
  obtain ⟨a, b, rfl⟩ := hn
  have h1 : B e (u - B f u • e + B e u • f) = 0 := by
    simp [map_sub, map_add, map_smul, hB.self_eq_zero, hef, smul_eq_mul]
  have h2 : B f (u - B f u • e + B e u • f) = 0 := by
    simp [map_sub, map_add, map_smul, hB.self_eq_zero, hfe, smul_eq_mul]
  have hleft : B (a • e + b • f) (u - B f u • e + B e u • f) =
      a * B e (u - B f u • e + B e u • f) + b * B f (u - B f u • e + B e u • f) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hleft, h1, h2]
  ring

omit [FiniteDimensional K V] in
/-- The span of a hyperbolic pair `e, f` and its orthogonal complement are complementary. -/
theorem isCompl_span_pair_orthogonal :
    IsCompl (Submodule.span K {e, f}) (B.orthogonal (Submodule.span K {e, f})) := by
  have hef : B e f = -1 := apply_eq_neg_one_of_apply_eq_one hB hfe
  refine ⟨disjoint_iff_inf_le.2 fun v ⟨hv, hv'⟩ => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun u _ => ?_)⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
    have he : B e (a • e + b • f) = 0 := LinearMap.BilinForm.isOrtho_def.mp
      ((LinearMap.BilinForm.mem_orthogonal_iff.1 hv') e (Submodule.subset_span (by simp)))
    have hf : B f (a • e + b • f) = 0 := LinearMap.BilinForm.isOrtho_def.mp
      ((LinearMap.BilinForm.mem_orthogonal_iff.1 hv') f (Submodule.subset_span (by simp)))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB.self_eq_zero, hfe, hef, mul_zero, mul_neg, mul_one, add_zero, zero_add] at he hf
    have hb0 : b = 0 := by simpa using he
    have ha0 : a = 0 := by simpa using hf
    simp [hb0, ha0]
  · refine Submodule.mem_sup.2 ⟨B f u • e - B e u • f,
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))),
      u - B f u • e + B e u • f, sub_smul_add_smul_mem_orthogonal_span_pair hB hfe u,
      by abel⟩

/-- The orthogonal complement of the span of a hyperbolic pair has codimension two. -/
theorem finrank_orthogonal_span_pair_add_two :
    finrank K (B.orthogonal (Submodule.span K {e, f})) + 2 = finrank K V := by
  have h := Submodule.finrank_add_eq_of_isCompl (isCompl_span_pair_orthogonal hB hfe)
  have hU : finrank K (Submodule.span K {e, f}) = 2 := by
    rw [← Matrix.range_cons_cons_empty e f ![], finrank_span_eq_card
      (linearIndependent_pair_of_apply_eq_one hB hfe), Fintype.card_fin]
  omega

end Hyperbolic

omit [FiniteDimensional K V] in
/-- The restriction of a nondegenerate alternating form to the orthogonal complement of the span
of a hyperbolic pair is nondegenerate. -/
theorem restrict_nondegenerate_orthogonal_span_pair {B : LinearMap.BilinForm K V}
    (hB : B.IsAlt) {e f : V} (hfe : B f e = 1) (hnd : B.Nondegenerate) :
    (B.restrict (B.orthogonal (Submodule.span K {e, f}))).Nondegenerate := by
  intro z hz
  have hze : B e (z : V) = 0 := LinearMap.BilinForm.isOrtho_def.mp
    ((LinearMap.BilinForm.mem_orthogonal_iff.1 z.2) e (Submodule.subset_span (by simp)))
  have hzf : B f (z : V) = 0 := LinearMap.BilinForm.isOrtho_def.mp
    ((LinearMap.BilinForm.mem_orthogonal_iff.1 z.2) f (Submodule.subset_span (by simp)))
  have hze' : B (z : V) e = 0 := hB.isRefl e z hze
  have hzf' : B (z : V) f = 0 := hB.isRefl f z hzf
  suffices key : (z : V) = 0 from Subtype.ext key
  refine hnd z fun u => ?_
  have hzu := hz ⟨u - B f u • e + B e u • f, sub_smul_add_smul_mem_orthogonal_span_pair hB hfe u⟩
  rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at hzu
  simpa [map_sub, map_add, map_smul, hze', hzf'] using hzu

omit [FiniteDimensional K V] in
/-- If `e ∈ W i` and `f ∈ W (σ i)` form a hyperbolic pair, the orthogonal complement of their
span is spanned by its intersections with the `W j`. -/
theorem iSup_comap_orthogonal_span_pair_eq_top {B : LinearMap.BilinForm K V}
    (hB : B.IsAlt) {e f : V} (hfe: B f e = 1) {ι : Type*} {W : ι → Submodule K V}
    {σ : ι → ι} (hσ : Function.Involutive σ) (hW : ⨆ i, W i = ⊤)
    (horth : ∀ i j, j ≠ σ i → ∀ v ∈ W i, ∀ w ∈ W j, B v w = 0)
    {i : ι} (he : e ∈ W i) (hf : f ∈ W (σ i)) :
    ⨆ j, (W j).comap (B.orthogonal (Submodule.span K {e, f})).subtype = ⊤ := by
  set Z := B.orthogonal (Submodule.span K {e, f})
  set p : V →ₗ[K] V := LinearMap.id - (B f).smulRight e + (B e).smulRight f with hp_def
  have hpu : ∀ u, p u = u - B f u • e + B e u • f := fun u => by simp [hp_def]
  have hpZ : ∀ u, p u ∈ Z := fun u => by
    rw [hpu]
    exact sub_smul_add_smul_mem_orthogonal_span_pair hB hfe u
  set q : V →ₗ[K] Z := p.codRestrict Z hpZ with hq
  have hqv : ∀ u, (q u : V) = p u := fun u => rfl
  have hp : ∀ u, q u ∈ ⨆ j, (W j).comap Z.subtype := by
    intro u
    have hu : u ∈ ⨆ i, W i := hW ▸ Submodule.mem_top
    refine Submodule.iSup_induction (p := W) hu (motive := fun u => q u ∈ ⨆ j, (W j).comap Z.subtype)
      (fun j u hu => ?_) ?_ (fun x y hx hy => ?_)
    · have h1 : B f u • e ∈ W j := by
        by_cases hj : j = i
        · exact hj ▸ Submodule.smul_mem _ _ he
        · rw [horth (σ i) j (fun h => hj (by rw [h, hσ])) f hf u hu, zero_smul]
          exact Submodule.zero_mem _
      have h2 : B e u • f ∈ W j := by
        by_cases hj : j = σ i
        · exact hj ▸ Submodule.smul_mem _ _ hf
        · rw [horth i j hj e he u hu, zero_smul]
          exact Submodule.zero_mem _
      have hmem : p u ∈ W j := by
        rw [hpu]
        exact Submodule.add_mem _ (Submodule.sub_mem _ hu h1) h2
      exact Submodule.mem_iSup_of_mem j (by
        rw [Submodule.mem_comap]
        exact hmem)
    · show q (0:V) ∈ ⨆ j, (W j).comap Z.subtype
      have h0 : q (0:V) = 0 := map_zero q
      rw [h0]
      exact Submodule.mem_iSup_of_mem i (Submodule.zero_mem _)
    · show q (x + y) ∈ ⨆ j, (W j).comap Z.subtype
      have hxy : q (x + y) = q x + q y := map_add q x y
      rw [hxy]
      exact Submodule.add_mem _ hx hy
  refine eq_top_iff.2 fun z _ => ?_
  have hzval : (q z : V) = z := by
    rw [hqv]
    show p z = z
    rw [hpu]
    have hez : B e (z : V) = 0 := LinearMap.BilinForm.isOrtho_def.mp
      ((LinearMap.BilinForm.mem_orthogonal_iff.1 z.2) e (Submodule.subset_span (by simp)))
    have hfz : B f (z : V) = 0 := LinearMap.BilinForm.isOrtho_def.mp
      ((LinearMap.BilinForm.mem_orthogonal_iff.1 z.2) f (Submodule.subset_span (by simp)))
    simp [hez, hfz]
  have hz : q z = z := Subtype.ext hzval
  exact hz ▸ hp z

omit [FiniteDimensional K V] in
/-- The Gram matrix of the family obtained by adjoining a hyperbolic pair `e, f` to a symplectic
family `c` orthogonal to both is again the standard symplectic matrix. -/
theorem apply_cons_cons_eq_J {B : LinearMap.BilinForm K V} (hB : B.IsAlt) {e f : V}
    (hfe : B f e = 1) {m : ℕ} {c : Fin m ⊕ Fin m → V}
    (hc : ∀ x y, B (c x) (c y) = Matrix.J (Fin m) K x y)
    (hec : ∀ x, B e (c x) = 0) (hfc : ∀ x, B f (c x) = 0)
    (x y : Fin (m + 1) ⊕ Fin (m + 1)) :
    B (Sum.elim (Fin.cons e fun a => c (Sum.inl a)) (Fin.cons f fun a => c (Sum.inr a)) x)
        (Sum.elim (Fin.cons e fun a => c (Sum.inl a)) (Fin.cons f fun a => c (Sum.inr a)) y) =
      Matrix.J (Fin (m + 1)) K x y := by
  have hef : B e f = -1 := apply_eq_neg_one_of_apply_eq_one hB hfe
  have hce : ∀ x, B (c x) e = 0 := fun x => by rw [← hB.neg_eq, hec, neg_zero]
  have hcf : ∀ x, B (c x) f = 0 := fun x => by rw [← hB.neg_eq, hfc, neg_zero]
  rcases x with x | x <;> rcases y with y | y <;>
    induction x using Fin.cases <;> induction y using Fin.cases <;>
    simp [Matrix.J, Matrix.fromBlocks, hfe, hef, hB.self_eq_zero, hc, hec, hfc, hce, hcf,
      Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero,
      fun a : Fin m => (Fin.succ_ne_zero a).symm]

omit [FiniteDimensional K V] in
/-- Adjoining a hyperbolic pair to a symplectic basis of the orthogonal complement of its span
gives a symplectic basis. -/
theorem exists_basis_apply_eq_J_of_basis_orthogonal_span_pair {B : LinearMap.BilinForm K V}
    (hB : B.IsAlt) {e f : V} (hfe : B f e = 1) {m : ℕ}
    (c : Basis (Fin m ⊕ Fin m) K (B.orthogonal (Submodule.span K {e, f})))
    (hc : ∀ x y, B (c x) (c y) = Matrix.J (Fin m) K x y) :
    ∃ b : Basis (Fin (m + 1) ⊕ Fin (m + 1)) K V,
      (∀ x y, B (b x) (b y) = Matrix.J (Fin (m + 1)) K x y) ∧
        ⇑b = Sum.elim (Fin.cons e fun a => c (Sum.inl a)) (Fin.cons f fun a => c (Sum.inr a)) := by
  have : FiniteDimensional K (Submodule.span K {e, f}) :=
    FiniteDimensional.span_of_finite K (Set.toFinite _)
  have : FiniteDimensional K (B.orthogonal (Submodule.span K {e, f})) := Module.Finite.of_basis c
  have : FiniteDimensional K V := Module.Finite.equiv
    (Submodule.prodEquivOfIsCompl _ _ (isCompl_span_pair_orthogonal hB hfe))
  have hecf : ∀ x, B e (c x) = 0 ∧ B f (c x) = 0 := fun x => by
    constructor
    · exact LinearMap.BilinForm.isOrtho_def.mp
        ((LinearMap.BilinForm.mem_orthogonal_iff.1 (c x).2) e (Submodule.subset_span (by simp)))
    · exact LinearMap.BilinForm.isOrtho_def.mp
        ((LinearMap.BilinForm.mem_orthogonal_iff.1 (c x).2) f (Submodule.subset_span (by simp)))
  have hec : ∀ x, B e (c x) = 0 := fun x => (hecf x).1
  have hfc : ∀ x, B f (c x) = 0 := fun x => (hecf x).2
  let d : Fin (m + 1) ⊕ Fin (m + 1) → V :=
    Sum.elim (Fin.cons e fun a => c (Sum.inl a)) (Fin.cons f fun a => c (Sum.inr a))
  have hd : ∀ x y, B (d x) (d y) = Matrix.J (Fin (m + 1)) K x y :=
    apply_cons_cons_eq_J hB hfe hc hec hfc
  have hG : (Matrix.of fun x y => B (d x) (d y)) = Matrix.J (Fin (m + 1)) K := Matrix.ext hd
  have hli : LinearIndependent K d := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hkall : ∀ k, ∑ i, g i * Matrix.J (Fin (m + 1)) K k i = 0 := fun k => by
      have h := congrArg (B (d k)) hg
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        map_zero, hd] using h
    have hvec : (Matrix.J (Fin (m + 1)) K) *ᵥ g = 0 := by
      ext k
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hkall k]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hunit : IsUnit (Matrix.J (Fin (m + 1)) K) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_J]
      exact isUnit_one
    have hinj := Matrix.mulVec_injective_of_isUnit hunit
    have hzero : g = 0 := hinj (by rw [hvec, Matrix.mulVec_zero])
    rw [hzero]
    rfl
  have hcard : Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) = finrank K V := by
    rw [← finrank_orthogonal_span_pair_add_two hB hfe, finrank_eq_card_basis c]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard,
    by simpa [d] using hd,
    coe_basisOfLinearIndependentOfCardEqFinrank hli hcard⟩

/-- The induction behind `exists_basis_toMatrix_eq_J_of_iSup_eq_top`, stated for every space of a
given dimension. -/
theorem exists_basis_apply_eq_J_of_iSup_eq_top_aux (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n → ∀ (B : LinearMap.BilinForm K V), B.IsAlt → B.Nondegenerate →
      ∀ {ι : Type*} (W : ι → Submodule K V) (σ : ι → ι), Function.Involutive σ →
        ⨆ i, W i = ⊤ → (∀ i j, j ≠ σ i → ∀ v ∈ W i, ∀ w ∈ W j, B v w = 0) →
        ∃ (m : ℕ) (b : Basis (Fin m ⊕ Fin m) K V),
          (∀ x y, B (b x) (b y) = Matrix.J (Fin m) K x y) ∧ ∀ x, ∃ i, b x ∈ W i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn B hB hnd ι W σ hσ hW horth
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, Basis.empty V, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  obtain ⟨i, hi⟩ : ∃ i, W i ≠ ⊥ := by
    by_contra! h
    exact bot_ne_top ((iSup_eq_bot.2 h).symm.trans hW)
  obtain ⟨e, he, he0⟩ := (Submodule.ne_bot_iff _).1 hi
  obtain ⟨w, hw, hwe⟩ := exists_mem_apply_ne_zero_of_iSup_eq_top hB hnd hσ hW horth he he0
  set f := (B w e)⁻¹ • w with hf_def
  have hf : f ∈ W (σ i) := Submodule.smul_mem _ _ hw
  have hfe : B f e = 1 := by rw [hf_def]; simp [inv_mul_cancel₀ hwe]
  set Z := B.orthogonal (Submodule.span K {e, f})
  have hZn : finrank K Z + 2 = n := hn ▸ finrank_orthogonal_span_pair_add_two hB hfe
  obtain ⟨m, c, hc, hcW⟩ := ih (finrank K Z) (by omega) Z rfl (B.restrict Z)
    (fun z => hB.self_eq_zero z) (restrict_nondegenerate_orthogonal_span_pair hB hfe hnd)
    (fun j => (W j).comap Z.subtype) σ hσ
    (iSup_comap_orthogonal_span_pair_eq_top hB hfe hσ hW horth he hf)
    (fun i j hij v hv w hw => horth i j hij v hv w hw)
  have hc' : ∀ x y, B (c x) (c y) = Matrix.J (Fin m) K x y := fun x y => by
    have h := hc x y
    rwa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at h
  obtain ⟨b, hb, hbd⟩ := exists_basis_apply_eq_J_of_basis_orthogonal_span_pair hB hfe c hc'
  refine ⟨m + 1, b, hb, ?_⟩
  rintro (x | x) <;> induction x using Fin.cases
  · exact ⟨i, by simpa [hbd] using he⟩
  · obtain ⟨j, hj⟩ := hcW (Sum.inl _)
    exact ⟨j, by simpa [hbd] using hj⟩
  · exact ⟨σ i, by simpa [hbd] using hf⟩
  · obtain ⟨j, hj⟩ := hcW (Sum.inr _)
    exact ⟨j, by simpa [hbd] using hj⟩

/-- **A nondegenerate alternating form on a compatibly graded space has a homogeneous symplectic
basis.** -/
theorem exists_basis_toMatrix_eq_J_of_iSup_eq_top {B : LinearMap.BilinForm K V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {ι : Type*} {W : ι → Submodule K V}
    {σ : ι → ι} (hσ : Function.Involutive σ) (hW : ⨆ i, W i = ⊤)
    (horth : ∀ i j, j ≠ σ i → ∀ v ∈ W i, ∀ w ∈ W j, B v w = 0) :
    ∃ (m : ℕ) (b : Basis (Fin m ⊕ Fin m) K V),
      BilinForm.toMatrix b B = Matrix.J (Fin m) K ∧ ∀ x, ∃ i, b x ∈ W i := by
  obtain ⟨m, b, hb, hbW⟩ := exists_basis_apply_eq_J_of_iSup_eq_top_aux (finrank K V) V rfl B hB
    hnd W σ hσ hW horth
  exact ⟨m, b, Matrix.ext fun x y => by rw [BilinForm.toMatrix_apply, hb], hbW⟩

/-- **A nondegenerate alternating form has a symplectic basis.** -/
theorem exists_basis_toMatrix_eq_J {B : LinearMap.BilinForm K V} (hB : B.IsAlt)
    (hnd : B.Nondegenerate) :
    ∃ (m : ℕ) (b : Basis (Fin m ⊕ Fin m) K V), BilinForm.toMatrix b B = Matrix.J (Fin m) K := by
  obtain ⟨m, b, hb, -⟩ := exists_basis_toMatrix_eq_J_of_iSup_eq_top hB hnd
    (W := fun _ : Unit => ⊤) (σ := fun i => i) (fun _ => rfl) (by simp)
    (fun _ _ h => absurd (Subsingleton.elim _ _) h)
  exact ⟨m, b, hb⟩

/-! ## Gram determinants under a change of basis -/

/-- A change of basis multiplies the Gram determinant by the square of the basis-change matrix
determinant. -/
theorem det_toMatrix_eq_det_sq_mul_det {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b c : Basis ι R M) (B : LinearMap.BilinForm R M) :
    (BilinForm.toMatrix c B).det =
      (b.toMatrix c).det ^ 2 * (BilinForm.toMatrix b B).det := by
  rw [← BilinForm.toMatrix_mul_basis_toMatrix b c B, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, pow_two]
  ring

/-! ## The determinant of a skew-symmetric matrix is a square -/

/-- **The determinant of a skew-symmetric matrix with zero diagonal over a field is a square.** -/
theorem isSquare_det_of_transpose_eq_neg_of_diag_eq_zero {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} (hM : Mᵀ = -M)
    (hd : ∀ i, M i i = 0) : IsSquare M.det := by
  by_cases h : M.det = 0
  · exact h ▸ IsSquare.zero
  -- The form `x, y ↦ xᵀ M y` is alternating: its terms pair off under swapping the indices.
  have halt : (toBilin' M).IsAlt := by
    intro x
    have hMji (i j : ι) : M j i = -M i j := by simpa using congrFun (congrFun hM i) j
    rw [toBilin'_apply, ← Finset.sum_product']
    refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p hp hswap => ?_) (by simp)
      Prod.swap_swap
    · simp only [Prod.fst_swap, Prod.snd_swap, hMji p.1 p.2]
      ring
    · obtain ⟨i, j⟩ := p
      obtain rfl : i = j := congrArg Prod.fst hswap.symm
      simp [hd] at hp
  -- A symplectic basis, relabelled by `ι`, carries the matrix `M` to a relabelling of `J`.
  obtain ⟨m, b, hb⟩ := exists_basis_toMatrix_eq_J halt
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 h)
  let e := b.indexEquiv (Pi.basisFun K ι)
  let c := b.reindex e
  have hc : BilinForm.toMatrix c (toBilin' M) = reindex e e (J (Fin m) K) := by
    ext i j
    rw [BilinForm.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, ← hb,
      BilinForm.toMatrix_apply]
    simp [c, Basis.reindex_apply]
  have hdet := det_toMatrix_eq_det_sq_mul_det c (Pi.basisFun K ι) (toBilin' M)
  rw [hc, BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin',
    det_reindex_self, det_J] at hdet
  exact ⟨_, by rw [hdet, mul_one, sq]⟩
/-- **The determinant of a skew-symmetric matrix over a characteristic-zero field is a
square.**  This covers the book's `S = ℚ`, `ℝ`, `ℂ`. -/
theorem isSquare_det_of_transpose_eq_neg_field {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} (hM : Mᵀ = -M) :
    IsSquare M.det := by
  have hd : ∀ i, M i i = 0 := fun i => by
    have h := congrFun (congrFun hM i) i
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h
    have h2 : (2 : K) * M i i = 0 := by
      rw [two_mul]
      nth_rewrite 2 [h]
      exact add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact isSquare_det_of_transpose_eq_neg_of_diag_eq_zero hM hd

/-- **The determinant of a skew-symmetric integer matrix is a square.** -/
theorem isSquare_det_of_transpose_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : Mᵀ = -M) : IsSquare M.det := by
  have hd : ∀ a, M a a = 0 := fun a => by
    have h := congrFun (congrFun hM a) a
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h
    omega
  rw [← Rat.isSquare_intCast_iff, Int.cast_det]
  refine isSquare_det_of_transpose_eq_neg_of_diag_eq_zero ?_ ?_
  · ext i j
    have h := congrFun (congrFun hM i) j
    rw [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply]
    rw [h]
    simp
  · intro i
    simp [hd]

/-- **The determinant of an antisymmetric integer matrix is a square.** -/
lemma det_square_of_antisym {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Det.IsAntisymmetric n A) :
    ∃ s : ℤ, A.det = s ^ 2 := by
  obtain ⟨s, hs⟩ := isSquare_det_of_transpose_eq_neg (Det.isAntisymmetric_iff A |>.mp hA)
  exact ⟨s, by rw [hs, sq]⟩

end PfSignSq

/-- 33. Example: for an antisymmetric integral `A` (`n`-square) and any field
`S` of characteristic zero (e.g. `ℚ`, `ℝ`, `ℂ`), `pf(A)` is an `S`-number and
`det A` is a square in `S`; in particular `det A` is a perfect square in `ℤ`.

The book states this for `S` one of `ℤ`, `ℚ`, `ℝ`, `ℂ`: since the pfaffian is
defined by sums, differences and products only, it is an `S`-number for each of
them, and `det A = (pf A)^2` makes `det A` a square (`IsSquare.zero` for odd
`n`, where `det A = 0`).

No parity hypothesis on `n` is needed: for odd `n`, `det A = 0 = 0^2` by item 13.
The general field-matrix case is proved in
`PfSignSq.isSquare_det_of_transpose_eq_neg_field`: for any `[Field K] [CharZero K]`
matrix `M` with `Mᵀ = -M`, `IsSquare M.det` holds (covering `ℚ`, `ℝ`, `ℂ` matrices). -/
theorem pfaffian_integral_det_square (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) :
    (∃ s : ℤ, det n A = s ^ 2) ∧
      (∀ (S : Type) [Field S] [CharZero S], IsSquare ((det n A : ℤ) : S)) := by
  have hfield : ∀ (S : Type) [Field S] [CharZero S], IsSquare ((det n A : ℤ) : S) := by
    intro S _ _
    have h : ((det n A : ℤ) : S) = (A.det : S) := by
      show ((detRec n A : ℤ) : S) = _
      rw [det_eq_mathlib]
    rw [h, Int.cast_det]
    have hAM : (A.map (fun x => (x : S)))ᵀ = -(A.map (fun x => (x : S))) := by
      rw [← Matrix.transpose_map, (isAntisymmetric_iff A).mp hA]
      ext i j
      simp
    exact PfSignSq.isSquare_det_of_transpose_eq_neg_field hAM
  refine ⟨?_, hfield⟩
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨s, hs⟩ := PfSignSq.det_square_of_antisym A hA
    exact ⟨s, by show detRec n A = s ^ 2; rw [det_eq_mathlib]; exact hs⟩
  · exact ⟨0, by rw [det_antisymmetric_odd n A hA hn]; ring⟩

namespace PfRowExp

open Finset Matrix

/-- The `j`-th summand of the Laplace expansion along row `i` (plain `deleteIJ`). -/
private def itTerm {m : ℕ} (B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)
    (r u : Fin (m + 2)) : ℤ :=
  if h : r = u then (0 : ℤ)
  else (-1 : ℤ) ^ (r.val + u.val + ρ r.val u.val + 1) * B r u *
    pfaffian m (deleteIJ B r u h)

private lemma negOnePowEq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rcases Nat.even_or_odd a with he | ho
  · have he2 : Even b := Nat.even_iff.mpr (by rw [Nat.even_iff] at he; omega)
    rw [he.neg_one_pow, he2.neg_one_pow]
  · have ho2 : Odd b := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
    rw [ho.neg_one_pow, ho2.neg_one_pow]

private lemma delIJSub {m : ℕ} (B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)
    (i j : Fin (m + 2)) (hij : i ≠ j) :
    deleteIJ B i j hij = B.submatrix (delIdx i j) (delIdx i j) := rfl

private lemma delIJComm {m : ℕ} (B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)
    (i j : Fin (m + 2)) (hij : i ≠ j) :
    deleteIJ B i j hij = deleteIJ B j i hij.symm := by
  rw [delIJSub, delIJSub, delIdx_comm i j hij]

private lemma delIdxVal {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j) (a : Fin m) :
    (delIdx i j a).val = a.val +
      ((if (i : ℕ) < (delIdx i j a).val then (1 : ℕ) else 0) +
        (if (j : ℕ) < (delIdx i j a).val then (1 : ℕ) else 0)) := by
  classical
  have hlt : (Finset.Iio a).card = a.val := Fin.card_Iio a
  have hx_card : (Finset.Iio (delIdx i j a)).card = (delIdx i j a).val := Fin.card_Iio _
  set S : Finset (Fin (m + 2)) := (Finset.Iio a).image (delIdx i j) with hS
  set T : Finset (Fin (m + 2)) := ({i, j} : Finset (Fin (m + 2))).filter
    (fun y => y.val < (delIdx i j a).val) with hT
  have hI : Finset.Iio (delIdx i j a) = S ∪ T := by
    ext y
    constructor
    · intro hy
      have hy' : y < delIdx i j a := Finset.mem_Iio.mp hy
      have hyv : y.val < (delIdx i j a).val := Fin.lt_def.mp hy'
      apply Finset.mem_union.mpr
      by_cases hyi : y = i
      · exact Or.inr (Finset.mem_filter.mpr ⟨by simp [hyi], hyv⟩)
      by_cases hyj : y = j
      · exact Or.inr (Finset.mem_filter.mpr ⟨by simp [hyj], hyv⟩)
      · have hyr : y ∈ Set.range (delIdx i j) := by
          rw [delIdx_range i j hij]
          exact ⟨hyi, hyj⟩
        obtain ⟨b, hb⟩ := hyr
        apply Or.inl
        apply Finset.mem_image.mpr
        refine ⟨b, ?_, hb⟩
        apply Finset.mem_Iio.mpr
        apply (delIdx_strictMono i j).lt_iff_lt.mp
        rw [hb]
        exact hy'
    · intro hy
      apply Finset.mem_Iio.mpr
      rcases Finset.mem_union.mp hy with hyS | hyT
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hyS
        apply (delIdx_strictMono i j).lt_iff_lt.mpr
        exact Finset.mem_Iio.mp hb
      · exact Fin.lt_def.mpr (Finset.mem_filter.mp hyT).2
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro y hy hty
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    have hne1 : delIdx i j b ≠ i := delIdx_ne_left i j hij b
    have hne2 : delIdx i j b ≠ j := delIdx_ne_right i j hij b
    have hmem := (Finset.mem_filter.mp hty).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    tauto
  have hScard : S.card = a.val := by
    rw [hS, Finset.card_image_of_injective _ (delIdx_injective i j), hlt]
  have hTcard : T.card = (if (i : ℕ) < (delIdx i j a).val then (1 : ℕ) else 0) +
      (if (j : ℕ) < (delIdx i j a).val then (1 : ℕ) else 0) := by
    rw [hT, Finset.card_filter, Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [← hI, hx_card, hScard, hTcard] at hcard
  exact hcard

/-- If `0` avoids rows/columns `i, j`, it is the first remaining index. -/
private lemma delIdxZero {m : ℕ} [NeZero m] (i j : Fin (m + 2)) (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (hij : i ≠ j) :
    delIdx i j (0 : Fin m) = (0 : Fin (m + 2)) := by
  obtain ⟨r, hr⟩ : ∃ r, delIdx i j r = (0 : Fin (m + 2)) := by
    have hm : (0 : Fin (m + 2)) ∈ Set.range (delIdx i j) := by
      rw [delIdx_range i j hij]
      simp only [Set.mem_setOf_eq]
      exact ⟨Ne.symm hi0, Ne.symm hj0⟩
    exact hm
  have hle := (delIdx_strictMono i j).monotone (show (0 : Fin m) ≤ r from Nat.zero_le _)
  rw [hr] at hle
  change (delIdx i j (0 : Fin m)).val ≤ (0 : Fin (m + 2)).val at hle
  apply Fin.ext
  have hz0 : ((0 : Fin (m + 2))).val = 0 := rfl
  omega

/-- Row-0 expansion in `itTerm` form for any order `m + 2` with antisymmetric `B`. -/
private lemma row0 : ∀ (m : ℕ) (B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)
    (_hB : IsAntisymmetric (m + 2) B),
    pfaffian (m + 2) B = ∑ j : Fin (m + 2), itTerm B (0 : Fin (m + 2)) j := by
  intro m
  match m with
  | 0 =>
    intro B hB
    rw [(pfaffian_two B hB).1, Fin.sum_univ_two]
    simp [itTerm, ρ]
    rw [pfaffian.eq_1, mul_one]
  | 1 =>
    intro B hB
    rw [(pfaffian_three B hB).1]
    symm
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : (0 : Fin 3) = j
    · simp only [itTerm, dif_pos hij]
    · simp only [itTerm, dif_neg hij]
      have hp1 (h : (0 : Fin 3) ≠ j) : pfaffian 1 (deleteIJ B 0 j h) = 0 := pfaffian.eq_2 _
      rw [hp1]
      ring
  | k + 2 =>
    intro B hB
    rw [Det.pfaffian.eq_def (k + 4) B]
    apply Finset.sum_congr rfl
    intro j _
    simp only [itTerm]
    by_cases hj : j.val = 0
    · have hj0 : (0 : Fin (k + 4)) = j := Fin.ext hj.symm
      rw [dif_pos hj, dif_pos hj0]
    · have hk0 : (0 : Fin (k + 4)) ≠ j := fun he => hj (by rw [← he]; rfl)
      rw [dif_neg hj, dif_neg hk0]
      have hrho : ρ ((0 : Fin (k + 4)) : ℕ) j.val = 0 := by
        unfold ρ
        rw [if_pos]
        have hz : ((0 : Fin (k + 4)) : ℕ) = 0 := rfl
        rw [hz]
        exact_mod_cast Nat.pos_of_ne_zero (fun h => hj h)
      rw [hrho]
      have hz : ((0 : Fin (k + 4)) : ℕ) = 0 := rfl
      rw [hz, Nat.zero_add, Nat.add_zero]
      rfl

private lemma compRange {m : ℕ} (p q : Fin (m + 4)) (u v : Fin (m + 2))
    (hpq : p ≠ q) (huv : u ≠ v) :
    Set.range (fun a => delIdx p q (delIdx u v a)) =
      {x : Fin (m + 4) | x ≠ p ∧ x ≠ q ∧ x ≠ delIdx p q u ∧ x ≠ delIdx p q v} := by
  ext x
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    have hfx : delIdx p q (delIdx u v a) ≠ p ∧ delIdx p q (delIdx u v a) ≠ q := by
      have h : delIdx p q (delIdx u v a) ∈ Set.range (delIdx p q) := ⟨_, rfl⟩
      rw [delIdx_range p q hpq] at h
      exact h
    have hgx : delIdx u v a ≠ u ∧ delIdx u v a ≠ v := by
      have h : delIdx u v a ∈ Set.range (delIdx u v) := ⟨a, rfl⟩
      rw [delIdx_range u v huv] at h
      exact h
    refine ⟨hfx.1, hfx.2, ?_, ?_⟩
    · intro h
      exact hgx.1 ((delIdx_strictMono p q).injective h)
    · intro h
      exact hgx.2 ((delIdx_strictMono p q).injective h)
  · rintro ⟨hxp, hxq, hxu, hxv⟩
    have hxr : x ∈ Set.range (delIdx p q) := by
      rw [delIdx_range p q hpq]
      exact ⟨hxp, hxq⟩
    obtain ⟨b, hb⟩ := hxr
    have hbu : b ≠ u := by
      intro h
      apply hxu
      rw [← hb, h]
    have hbv : b ≠ v := by
      intro h
      apply hxv
      rw [← hb, h]
    have hbg : b ∈ Set.range (delIdx u v) := by
      rw [delIdx_range u v huv]
      exact ⟨hbu, hbv⟩
    obtain ⟨a, ha⟩ := hbg
    exact ⟨a, by rw [ha, hb]⟩

set_option maxHeartbeats 800000 in
private lemma stepNeZero (M : ℕ) (A : Matrix (Fin (M + 4)) (Fin (M + 4)) ℤ)
    (hA : IsAntisymmetric (M + 4) A)
    (ih : ∀ (m' : ℕ), m' < M + 2 → ∀ (B : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℤ)
      (_hB : IsAntisymmetric (m' + 2) B) (r : Fin (m' + 2)),
      pfaffian (m' + 2) B = ∑ u : Fin (m' + 2), itTerm B r u)
    (i : Fin (M + 4)) (hi0 : i ≠ (0 : Fin (M + 4))) :
    pfaffian (M + 4) A = ∑ j : Fin (M + 4), itTerm A i j := by
  have hi0v : 0 < i.val := Nat.pos_of_ne_zero (fun hv => hi0 (Fin.ext hv))
  let D : Fin (M + 4) → Matrix (Fin (M + 2)) (Fin (M + 2)) ℤ :=
    fun k => A.submatrix (delIdx (0 : Fin (M + 4)) k) (delIdx (0 : Fin (M + 4)) k)
  let Dp : Fin (M + 4) → Matrix (Fin (M + 2)) (Fin (M + 2)) ℤ :=
    fun j => A.submatrix (delIdx i j) (delIdx i j)
  let R : Fin (M + 4) → Fin (M + 2) :=
    fun k => Function.invFun (delIdx (0 : Fin (M + 4)) k) i
  have hD : ∀ (k : Fin (M + 4)), IsAntisymmetric (M + 2) (D k) :=
    fun k => IsAntisymmetric.submatrix A hA (delIdx 0 k)
  have hDp : ∀ (j : Fin (M + 4)), IsAntisymmetric (M + 2) (Dp j) :=
    fun j => IsAntisymmetric.submatrix A hA (delIdx i j)
  have hR : ∀ (k : Fin (M + 4)), (0 : Fin (M + 4)) ≠ k → k ≠ i → delIdx 0 k (R k) = i := by
    intro k hk0 hki
    apply Function.invFun_eq
    have hm : i ∈ Set.range (delIdx (0 : Fin (M + 4)) k) := by
      rw [delIdx_range 0 k hk0]
      simp only [Set.mem_setOf_eq]
      tauto
    exact hm
  have hdel0 : ∀ (j : Fin (M + 4)), j ≠ i → j ≠ 0 →
      delIdx i j (0 : Fin (M + 2)) = (0 : Fin (M + 4)) := by
    intro j hji hj0
    have hij : i ≠ j := Ne.symm hji
    obtain ⟨r, hr⟩ : ∃ r, delIdx i j r = (0 : Fin (M + 4)) := by
      have hm : (0 : Fin (M + 4)) ∈ Set.range (delIdx i j) := by
        rw [delIdx_range i j hij]
        simp only [Set.mem_setOf_eq]
        exact ⟨Ne.symm hi0, Ne.symm hj0⟩
      exact hm
    have hle := (delIdx_strictMono i j).monotone (Fin.zero_le r)
    rw [hr] at hle
    change (delIdx i j (0 : Fin (M + 2))).val ≤ (0 : Fin (M + 4)).val at hle
    apply Fin.ext
    have hz0 : ((0 : Fin (M + 4))).val = 0 := rfl
    omega
  let S0 : Fin (M + 4) → ℤ := fun k =>
    if h : (0 : Fin (M + 4)) = k then (0 : ℤ)
    else (-1 : ℤ) ^ (k.val + 1) * A (0 : Fin (M + 4)) k *
      pfaffian (M + 2) (deleteIJ A (0 : Fin (M + 4)) k h)
  let S : Fin (M + 4) → ℤ := fun j =>
    if h : i = j then (0 : ℤ)
    else (-1 : ℤ) ^ (i.val + j.val + ρ i.val j.val + 1) * A i j *
      pfaffian (M + 2) (deleteIJ A i j h)
  let Lf : (Fin (M + 4) × Fin (M + 2)) → ℤ := fun p =>
    (-1 : ℤ) ^ (p.1.val + 1) * A (0 : Fin (M + 4)) p.1 * itTerm (D p.1) (R p.1) p.2
  let Rf : (Fin (M + 4) × Fin (M + 2)) → ℤ := fun q =>
    (-1 : ℤ) ^ (i.val + q.1.val + ρ i.val q.1.val + 1) * A i q.1 *
      itTerm (Dp q.1) (0 : Fin (M + 2)) q.2
  let sK : Finset (Fin (M + 4)) := Finset.univ.filter (fun k => k ≠ 0 ∧ k ≠ i)
  let sL : Finset (Fin (M + 4) × Fin (M + 2)) :=
    Finset.univ.filter (fun p => p.1 ≠ 0 ∧ p.1 ≠ i ∧ delIdx 0 p.1 p.2 ≠ i)
  let sR : Finset (Fin (M + 4) × Fin (M + 2)) :=
    Finset.univ.filter (fun q => q.1 ≠ i ∧ q.1 ≠ 0 ∧ delIdx i q.1 q.2 ≠ 0)
  have hsplit : ∀ (f : Fin (M + 4) → ℤ),
      (∑ k, f k) = f 0 + f i + ∑ k ∈ sK, f k := by
    intro f
    have huniv : (Finset.univ : Finset (Fin (M + 4))) = insert 0 (insert i sK) := by
      ext k
      simp only [sK, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and]
      by_cases h0 : k = 0
      · tauto
      by_cases hki : k = i
      · tauto
      tauto
    have h1 : (0 : Fin (M + 4)) ∉ insert i sK := by
      simp [sK, Ne.symm hi0]
    have h2 : i ∉ sK := by
      simp [sK]
    rw [huniv, Finset.sum_insert h1, Finset.sum_insert h2]
    ring
  have hS00 : S0 0 = 0 := by simp [S0]
  have hSi : S i = 0 := by simp [S]
  have hL0i : S0 i = S 0 := by
    have h0i : (0 : Fin (M + 4)) ≠ i := Ne.symm hi0
    simp only [S0, S, dif_neg h0i, dif_neg hi0]
    have hd : deleteIJ A (0 : Fin (M + 4)) i h0i = deleteIJ A i (0 : Fin (M + 4)) hi0 := by
      rw [delIJSub, delIJSub, delIdx_comm 0 i h0i]
    rw [hd]
    have hrho : ρ ((i : Fin (M + 4)) : ℕ) ((0 : Fin (M + 4)) : ℕ) = 1 := by
      unfold ρ
      rw [if_neg]
      have hv : ((i : Fin (M + 4)) : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
      have hz : ((0 : Fin (M + 4)) : ℕ) = 0 := rfl
      rw [hz]
      omega
    rw [hrho]
    have hpow : (-1 : ℤ) ^ ((i : ℕ) + ((0 : Fin (M + 4)) : ℕ) + 1 + 1) =
        -((-1 : ℤ) ^ ((i : ℕ) + 1)) := by
      have hz : ((0 : Fin (M + 4)) : ℕ) = 0 := rfl
      rw [hz]
      rw [show i.val + 0 + 1 + 1 = (i.val + 1) + 1 from by omega, pow_succ]
      ring
    rw [hpow]
    have hAi0 : A i (0 : Fin (M + 4)) = -A (0 : Fin (M + 4)) i := by
      have h := hA.2 (0 : Fin (M + 4)) i
      omega
    rw [hAi0]
    ring
  have hSk : ∀ k ∈ sK, S0 k = ∑ u : Fin (M + 2), Lf (k, u) := by
    intro k hk
    have hk' : k ≠ 0 ∧ k ≠ i := (Finset.mem_filter.mp hk).2
    have hk0 : (0 : Fin (M + 4)) ≠ k := Ne.symm hk'.1
    have hih := ih M (by omega) (D k) (hD k) (R k)
    change pfaffian (M + 2) (D k) = ∑ u : Fin (M + 2), itTerm (D k) (R k) u at hih
    simp only [S0, dif_neg hk0]
    rw [show deleteIJ A (0 : Fin (M + 4)) k hk0 = D k from delIJSub A 0 k hk0, hih,
      Finset.mul_sum]
  have hSj : ∀ j ∈ sK, S j = ∑ l : Fin (M + 2), Rf (j, l) := by
    intro j hj
    have hj' : j ≠ 0 ∧ j ≠ i := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := Ne.symm hj'.2
    simp only [S, dif_neg hij]
    rw [show deleteIJ A i j hij = Dp j from delIJSub A i j hij,
      row0 M (Dp j) (hDp j), Finset.mul_sum]
  have hsubL : sL ⊆ sK ×ˢ (Finset.univ : Finset (Fin (M + 2))) := by
    intro p hp
    have hp' : p.1 ≠ 0 ∧ p.1 ≠ i ∧ delIdx 0 p.1 p.2 ≠ i := (Finset.mem_filter.mp hp).2
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1, hp'.2.1⟩, Finset.mem_univ _⟩
  have hsubR : sR ⊆ sK ×ˢ (Finset.univ : Finset (Fin (M + 2))) := by
    intro q hq
    have hq' : q.1 ≠ i ∧ q.1 ≠ 0 ∧ delIdx i q.1 q.2 ≠ 0 := (Finset.mem_filter.mp hq).2
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'.2.1, hq'.1⟩, Finset.mem_univ _⟩
  have hLdouble : (∑ k ∈ sK, ∑ u : Fin (M + 2), Lf (k, u)) = ∑ p ∈ sL, Lf p := by
    rw [← Finset.sum_product sK (Finset.univ : Finset (Fin (M + 2))) Lf]
    symm
    apply Finset.sum_subset hsubL
    intro p hp hnp
    have hp1 : p.1 ≠ 0 ∧ p.1 ≠ i := by
      have hm := (Finset.mem_product.mp hp).1
      simp only [sK] at hm
      exact (Finset.mem_filter.mp hm).2
    have hcol : delIdx 0 p.1 p.2 = i := by
      by_cases hc : delIdx 0 p.1 p.2 = i
      · exact hc
      · have hmem : p ∈ sL := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, hp1.1, hp1.2, hc⟩
        exact absurd hmem hnp
    have hru : R p.1 = p.2 := by
      apply delIdx_injective 0 p.1
      rw [hR p.1 (Ne.symm hp1.1) hp1.2, hcol]
    have hit : itTerm (D p.1) (R p.1) p.2 = 0 := by
      simp only [itTerm, dif_pos hru]
    rw [show Lf p = (-1 : ℤ) ^ (p.1.val + 1) * A (0 : Fin (M + 4)) p.1 *
      itTerm (D p.1) (R p.1) p.2 from rfl, hit]
    ring
  have hRdouble : (∑ j ∈ sK, ∑ l : Fin (M + 2), Rf (j, l)) = ∑ q ∈ sR, Rf q := by
    rw [← Finset.sum_product sK (Finset.univ : Finset (Fin (M + 2))) Rf]
    symm
    apply Finset.sum_subset hsubR
    intro q hq hnp
    have hq1 : q.1 ≠ 0 ∧ q.1 ≠ i := by
      have hm := (Finset.mem_product.mp hq).1
      simp only [sK] at hm
      exact (Finset.mem_filter.mp hm).2
    have hcol : delIdx i q.1 q.2 = (0 : Fin (M + 4)) := by
      by_cases hc : delIdx i q.1 q.2 = (0 : Fin (M + 4))
      · exact hc
      · have hmem : q ∈ sR := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, hq1.2, hq1.1, hc⟩
        exact absurd hmem hnp
    have h0col : delIdx i q.1 (0 : Fin (M + 2)) = (0 : Fin (M + 4)) :=
      hdel0 q.1 hq1.2 hq1.1
    have hl0 : (0 : Fin (M + 2)) = q.2 := by
      apply delIdx_injective i q.1
      rw [h0col, hcol]
    have hit : itTerm (Dp q.1) (0 : Fin (M + 2)) q.2 = 0 := by
      simp only [itTerm, dif_pos hl0]
    rw [show Rf q = (-1 : ℤ) ^ (i.val + q.1.val + ρ i.val q.1.val + 1) * A i q.1 *
      itTerm (Dp q.1) (0 : Fin (M + 2)) q.2 from rfl, hit]
    ring
  let φ : (Fin (M + 4) × Fin (M + 2)) → (Fin (M + 4) × Fin (M + 2)) :=
    fun p => (delIdx 0 p.1 p.2, Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1)
  let ψ : (Fin (M + 4) × Fin (M + 2)) → (Fin (M + 4) × Fin (M + 2)) :=
    fun q => (delIdx i q.1 q.2, Function.invFun (delIdx 0 (delIdx i q.1 q.2)) q.1)
  have hφmem : ∀ p ∈ sL, φ p ∈ sR := by
    intro p hp
    have hp' : p.1 ≠ 0 ∧ p.1 ≠ i ∧ delIdx 0 p.1 p.2 ≠ i := (Finset.mem_filter.mp hp).2
    have hji : delIdx 0 p.1 p.2 ≠ i := hp'.2.2
    have hj0 : delIdx 0 p.1 p.2 ≠ (0 : Fin (M + 4)) :=
      delIdx_ne_left 0 p.1 (Ne.symm hp'.1) p.2
    have hjk : p.1 ≠ delIdx 0 p.1 p.2 := Ne.symm (delIdx_ne_right 0 p.1 (Ne.symm hp'.1) p.2)
    have hl : delIdx i (delIdx 0 p.1 p.2) (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) = p.1 := by
      apply Function.invFun_eq
      have hm : p.1 ∈ Set.range (delIdx i (delIdx 0 p.1 p.2)) := by
        rw [delIdx_range i _ (Ne.symm hji)]
        exact ⟨hp'.2.1, hjk⟩
      exact hm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · exact hji
    · exact hj0
    · show delIdx i (delIdx 0 p.1 p.2) (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) ≠ 0
      rw [hl]
      exact hp'.1
  have hψmem : ∀ q ∈ sR, ψ q ∈ sL := by
    intro q hq
    have hq' : q.1 ≠ i ∧ q.1 ≠ 0 ∧ delIdx i q.1 q.2 ≠ 0 := (Finset.mem_filter.mp hq).2
    have hk0 : delIdx i q.1 q.2 ≠ (0 : Fin (M + 4)) := hq'.2.2
    have hki : delIdx i q.1 q.2 ≠ i := delIdx_ne_left i q.1 (Ne.symm hq'.1) q.2
    have hjk : q.1 ≠ delIdx i q.1 q.2 := Ne.symm (delIdx_ne_right i q.1 (Ne.symm hq'.1) q.2)
    have hu : delIdx 0 (delIdx i q.1 q.2) (Function.invFun (delIdx 0 (delIdx i q.1 q.2)) q.1) = q.1 := by
      apply Function.invFun_eq
      have hm : q.1 ∈ Set.range (delIdx 0 (delIdx i q.1 q.2)) := by
        rw [delIdx_range 0 _ (Ne.symm hk0)]
        exact ⟨hq'.2.1, hjk⟩
      exact hm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hk0, hki, ?_⟩
    show delIdx 0 (delIdx i q.1 q.2) (Function.invFun (delIdx 0 (delIdx i q.1 q.2)) q.1) ≠ i
    rw [hu]
    exact hq'.1
  have hleft : ∀ p ∈ sL, ψ (φ p) = p := by
    intro p hp
    have hp' : p.1 ≠ 0 ∧ p.1 ≠ i ∧ delIdx 0 p.1 p.2 ≠ i := (Finset.mem_filter.mp hp).2
    have hji : delIdx 0 p.1 p.2 ≠ i := hp'.2.2
    have hjk : p.1 ≠ delIdx 0 p.1 p.2 := Ne.symm (delIdx_ne_right 0 p.1 (Ne.symm hp'.1) p.2)
    have hl : delIdx i (delIdx 0 p.1 p.2) (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) = p.1 := by
      apply Function.invFun_eq
      have hm : p.1 ∈ Set.range (delIdx i (delIdx 0 p.1 p.2)) := by
        rw [delIdx_range i _ (Ne.symm hji)]
        exact ⟨hp'.2.1, hjk⟩
      exact hm
    apply Prod.ext
    · exact hl
    · show Function.invFun (delIdx 0 (delIdx i (delIdx 0 p.1 p.2) (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1))) (delIdx 0 p.1 p.2) = p.2
      rw [hl]
      exact Function.leftInverse_invFun (delIdx_injective 0 p.1) p.2
  have hright : ∀ q ∈ sR, φ (ψ q) = q := by
    intro q hq
    have hq' : q.1 ≠ i ∧ q.1 ≠ 0 ∧ delIdx i q.1 q.2 ≠ 0 := (Finset.mem_filter.mp hq).2
    have hk0 : delIdx i q.1 q.2 ≠ (0 : Fin (M + 4)) := hq'.2.2
    have hjk : q.1 ≠ delIdx i q.1 q.2 := Ne.symm (delIdx_ne_right i q.1 (Ne.symm hq'.1) q.2)
    have hu : delIdx 0 (delIdx i q.1 q.2) (Function.invFun (delIdx 0 (delIdx i q.1 q.2)) q.1) = q.1 := by
      apply Function.invFun_eq
      have hm : q.1 ∈ Set.range (delIdx 0 (delIdx i q.1 q.2)) := by
        rw [delIdx_range 0 _ (Ne.symm hk0)]
        exact ⟨hq'.2.1, hjk⟩
      exact hm
    apply Prod.ext
    · exact hu
    · show Function.invFun (delIdx i (delIdx 0 (delIdx i q.1 q.2) (Function.invFun (delIdx 0 (delIdx i q.1 q.2)) q.1))) (delIdx i q.1 q.2) = q.2
      rw [hu]
      exact Function.leftInverse_invFun (delIdx_injective i q.1) q.2
  have hterm : ∀ p ∈ sL, Lf p = Rf (φ p) := by
    intro p hp
    have hp' : p.1 ≠ 0 ∧ p.1 ≠ i ∧ delIdx 0 p.1 p.2 ≠ i := (Finset.mem_filter.mp hp).2
    have hk0 : (0 : Fin (M + 4)) ≠ p.1 := Ne.symm hp'.1
    have hij : i ≠ delIdx 0 p.1 p.2 := Ne.symm hp'.2.2
    have hjp : p.1 ≠ delIdx 0 p.1 p.2 := Ne.symm (delIdx_ne_right 0 p.1 hk0 p.2)
    have hrk : delIdx 0 p.1 (R p.1) = i := hR p.1 hk0 hp'.2.1
    have hl : delIdx i (delIdx 0 p.1 p.2) (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) = p.1 := by
      apply Function.invFun_eq
      have hm : p.1 ∈ Set.range (delIdx i (delIdx 0 p.1 p.2)) := by
        rw [delIdx_range i _ hij]
        exact ⟨hp'.2.1, hjp⟩
      exact hm
    have hru : R p.1 ≠ p.2 := by
      intro he
      have h1 : delIdx 0 p.1 (R p.1) = delIdx 0 p.1 p.2 := congrArg (delIdx 0 p.1) he
      rw [hrk] at h1
      exact hp'.2.2 h1.symm
    have h0l : (0 : Fin (M + 2)) ≠ Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1 := by
      intro he
      have h1 : delIdx i (delIdx 0 p.1 p.2) (0 : Fin (M + 2)) =
          delIdx i (delIdx 0 p.1 p.2) (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) :=
        congrArg (delIdx i (delIdx 0 p.1 p.2)) he
      rw [hdel0 (delIdx 0 p.1 p.2) hp'.2.2 (delIdx_ne_left 0 p.1 hk0 p.2), hl] at h1
      exact hp'.1 h1.symm
    have hj0n : delIdx 0 p.1 p.2 ≠ (0 : Fin (M + 4)) := delIdx_ne_left 0 p.1 hk0 p.2
    have h0del : delIdx i (delIdx 0 p.1 p.2) (0 : Fin (M + 2)) = (0 : Fin (M + 4)) :=
      hdel0 (delIdx 0 p.1 p.2) hp'.2.2 hj0n
    have hDentry : (D p.1) (R p.1) p.2 = A i (delIdx 0 p.1 p.2) := by
      rw [show D p.1 = A.submatrix (delIdx 0 p.1) (delIdx 0 p.1) from rfl,
        Matrix.submatrix_apply, hrk]
    have hDpentry : (Dp (delIdx 0 p.1 p.2)) (0 : Fin (M + 2))
        (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) = A (0 : Fin (M + 4)) p.1 := by
      rw [show Dp (delIdx 0 p.1 p.2) = A.submatrix (delIdx i (delIdx 0 p.1 p.2))
        (delIdx i (delIdx 0 p.1 p.2)) from rfl, Matrix.submatrix_apply, h0del, hl]
    have hmin : deleteIJ (D p.1) (R p.1) p.2 hru =
        deleteIJ (Dp (delIdx 0 p.1 p.2)) (0 : Fin (M + 2))
          (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) h0l := by
      rw [delIJSub, delIJSub, Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
      have hfeq : (delIdx 0 p.1 ∘ delIdx (R p.1) p.2) =
          (delIdx i (delIdx 0 p.1 p.2) ∘ delIdx (0 : Fin (M + 2))
            (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1)) := by
        apply (StrictMono.range_inj
          ((delIdx_strictMono 0 p.1).comp (delIdx_strictMono (R p.1) p.2))
          ((delIdx_strictMono i (delIdx 0 p.1 p.2)).comp
            (delIdx_strictMono (0 : Fin (M + 2)) (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1)))).mp
        change Set.range (fun a => delIdx 0 p.1 (delIdx (R p.1) p.2 a)) =
          Set.range (fun a => delIdx i (delIdx 0 p.1 p.2) (delIdx (0 : Fin (M + 2))
            (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) a))
        rw [compRange (0 : Fin (M + 4)) p.1 (R p.1) p.2 hk0 hru,
          compRange i (delIdx 0 p.1 p.2) (0 : Fin (M + 2))
            (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) hij h0l, hrk, h0del, hl]
        ext x
        simp only [Set.mem_setOf_eq]
        tauto
      rw [hfeq]
    have hρ : ρ (R p.1).val p.2.val = ρ i.val (delIdx 0 p.1 p.2).val := by
      have hlt : R p.1 < p.2 ↔ i < delIdx 0 p.1 p.2 := by
        rw [← (delIdx_strictMono 0 p.1).lt_iff_lt, hrk]
      unfold ρ
      by_cases h : ((R p.1).val : ℤ) < (p.2.val : ℤ)
      · have h' : (i.val : ℤ) < ((delIdx 0 p.1 p.2).val : ℤ) := by
          have hnat : (R p.1).val < p.2.val := by exact_mod_cast h
          exact_mod_cast Fin.lt_def.mp (hlt.mp (Fin.lt_def.mpr hnat))
        rw [if_pos h, if_pos h']
      · have h' : ¬ (i.val : ℤ) < ((delIdx 0 p.1 p.2).val : ℤ) := by
          intro hc
          apply h
          have hnat : i.val < (delIdx 0 p.1 p.2).val := by exact_mod_cast hc
          have hfin : R p.1 < p.2 := hlt.mpr (Fin.lt_def.mpr hnat)
          exact_mod_cast Fin.lt_def.mp hfin
        rw [if_neg h, if_neg h']
    have hlu : (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1).val ≠ 0 := by
      intro he
      apply h0l
      apply Fin.ext
      simp only [Fin.val_zero]
      exact he.symm
    have hcond : (((0 : Fin (M + 2)) : ℕ) : ℤ) <
        (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1).val := by
      have hpos : 0 < (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1).val :=
        Nat.pos_of_ne_zero hlu
      rw [show ((0 : Fin (M + 2)) : ℕ) = 0 from rfl]
      exact_mod_cast hpos
    have hrho0 : ρ ((0 : Fin (M + 2)) : ℕ)
        (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1).val = 0 := by
      unfold ρ
      rw [if_pos hcond]
    have h1 := delIdxVal (0 : Fin (M + 4)) p.1 hk0 (R p.1)
    have h2 := delIdxVal (0 : Fin (M + 4)) p.1 hk0 p.2
    have h3 := delIdxVal i (delIdx 0 p.1 p.2) hij (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1)
    rw [hrk] at h1
    rw [hl] at h3
    have h04 : ((0 : Fin (M + 4)) : ℕ) = 0 := rfl
    rw [h04] at h1 h2
    rw [show Lf p = (-1 : ℤ) ^ (p.1.val + 1) * A (0 : Fin (M + 4)) p.1 *
      itTerm (D p.1) (R p.1) p.2 from rfl]
    rw [show Rf (φ p) = (-1 : ℤ) ^ (i.val + (delIdx 0 p.1 p.2).val + ρ i.val (delIdx 0 p.1 p.2).val + 1) *
      A i (delIdx 0 p.1 p.2) * itTerm (Dp (delIdx 0 p.1 p.2)) (0 : Fin (M + 2))
        (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) from rfl]
    simp only [itTerm]
    rw [dif_neg hru, dif_neg h0l, hDentry, hDpentry, hmin]
    rw [hrho0, hρ]
    have h02 : ((0 : Fin (M + 2)) : ℕ) = 0 := rfl
    rw [h02]
    have hmod : ((p.1.val + 1) + ((R p.1).val + p.2.val + ρ i.val (delIdx 0 p.1 p.2).val + 1)) % 2 =
        ((i.val + (delIdx 0 p.1 p.2).val + ρ i.val (delIdx 0 p.1 p.2).val + 1) + (0 + (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1).val + 0 + 1)) % 2 := by
      split_ifs at h1 h2 h3 <;> omega
    have hE : (-1 : ℤ) ^ ((p.1.val + 1) + ((R p.1).val + p.2.val + ρ i.val (delIdx 0 p.1 p.2).val + 1)) =
        (-1 : ℤ) ^ ((i.val + (delIdx 0 p.1 p.2).val + ρ i.val (delIdx 0 p.1 p.2).val + 1) + (0 + (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1).val + 0 + 1)) := by
      rcases Nat.even_or_odd ((p.1.val + 1) + ((R p.1).val + p.2.val + ρ i.val (delIdx 0 p.1 p.2).val + 1)) with he | ho
      · have he2 : Even ((i.val + (delIdx 0 p.1 p.2).val + ρ i.val (delIdx 0 p.1 p.2).val + 1) + (0 + (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1).val + 0 + 1)) :=
          Nat.even_iff.mpr (by rw [Nat.even_iff] at he; omega)
        rw [he.neg_one_pow, he2.neg_one_pow]
      · have ho2 : Odd ((i.val + (delIdx 0 p.1 p.2).val + ρ i.val (delIdx 0 p.1 p.2).val + 1) + (0 + (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1).val + 0 + 1)) :=
          Nat.odd_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
        rw [ho.neg_one_pow, ho2.neg_one_pow]
    have hpows : (-1 : ℤ) ^ (p.1.val + 1) * (-1 : ℤ) ^ ((R p.1).val + p.2.val + ρ i.val (delIdx 0 p.1 p.2).val + 1) =
        (-1 : ℤ) ^ (i.val + (delIdx 0 p.1 p.2).val + ρ i.val (delIdx 0 p.1 p.2).val + 1) * (-1 : ℤ) ^ (0 + (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1).val + 0 + 1) := by
      rw [← pow_add, ← pow_add]
      exact hE
    linear_combination (A i (delIdx 0 p.1 p.2) * A (0 : Fin (M + 4)) p.1 *
      pfaffian M (deleteIJ (Dp (delIdx 0 p.1 p.2)) (0 : Fin (M + 2))
        (Function.invFun (delIdx i (delIdx 0 p.1 p.2)) p.1) h0l)) * hpows
  have hbij : ∑ p ∈ sL, Lf p = ∑ q ∈ sR, Rf q := by
    apply Finset.sum_bij' (fun p _ => φ p) (fun q _ => ψ q)
    · exact hφmem
    · exact hψmem
    · exact hleft
    · exact hright
    · exact hterm
  have hA0 : pfaffian (M + 4) A = ∑ k, S0 k := by
    rw [row0 (M + 2) A hA]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : (0 : Fin (M + 4)) = k
    · simp only [itTerm, S0, dif_pos hk]
    · have hk' : k ≠ (0 : Fin (M + 4)) := Ne.symm hk
      have hrho : ρ ((0 : Fin (M + 4)) : ℕ) k.val = 0 := by
        unfold ρ
        rw [if_pos]
        have hz : ((0 : Fin (M + 4)) : ℕ) = 0 := rfl
        rw [hz]
        exact_mod_cast Nat.pos_of_ne_zero (fun h => hk (Fin.ext h.symm))
      simp only [itTerm, S0, dif_neg hk, dif_neg hk', hrho]
      have hz : ((0 : Fin (M + 4)) : ℕ) = 0 := rfl
      simp only [hz, Nat.zero_add, Nat.add_zero]
  have hLlhs : ∑ k ∈ sK, S0 k = ∑ p ∈ sL, Lf p := by
    rw [Finset.sum_congr rfl hSk]
    exact hLdouble
  have hRlhs : ∑ j ∈ sK, S j = ∑ q ∈ sR, Rf q := by
    rw [Finset.sum_congr rfl hSj]
    exact hRdouble
  have hfinal : pfaffian (M + 4) A = ∑ j : Fin (M + 4), S j := by
    rw [hA0, hsplit S0, hS00, zero_add, hLlhs, hsplit S, hSi, add_zero, hRlhs, hbij, hL0i]
  exact hfinal

private theorem rowExp : ∀ (m : ℕ) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)
    (_hA : IsAntisymmetric (m + 2) A) (i : Fin (m + 2)),
    pfaffian (m + 2) A = ∑ j : Fin (m + 2), itTerm A i j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A hA i
  by_cases hm0 : m = 0
  · subst hm0
    rw [(pfaffian_two A hA).1, Fin.sum_univ_two]
    have hp0 : ∀ (B : Matrix (Fin 0) (Fin 0) ℤ), pfaffian 0 B = 1 := fun B => pfaffian.eq_1 B
    fin_cases i <;> simp [itTerm, hp0, ρ, hA.2 0 1, hA.2 1 0]
    all_goals linarith [hA.2 0 1]
  by_cases hm1 : m = 1
  · subst hm1
    rw [(pfaffian_three A hA).1]
    symm
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i = j
    · simp only [itTerm, dif_pos hij]
    · simp only [itTerm, dif_neg hij]
      have hp1 (h : i ≠ j) : pfaffian 1 (deleteIJ A i j h) = 0 := pfaffian.eq_2 _
      rw [hp1]
      ring
  obtain ⟨M, hmM⟩ : ∃ M, m = M + 2 := ⟨m - 2, by omega⟩
  subst hmM
  by_cases hi0 : i = (0 : Fin (M + 4))
  · subst i
    exact row0 (M + 2) A hA
  · exact stepNeZero M A hA ih i hi0

end PfRowExp

/-! ## Expansions -/

/-- 34. Theorem: expansion along row `i` (`n > 2`):
`pf(A) = -∑_{j ≠ i} (-1)^{i+j+ρ(i,j)} [A]_{i,j} pf A({i,j}|{i,j})`.

This is the book's formula `pf(A) = ∑_{j ≠ i} (-1)^{i-1+j+ρ(i,j)} [A]_{i,j}
pf A({i,j}|{i,j})`: the exponents differ by `2`, so the signs agree. -/
theorem pfaffian_row_expansion (n : ℕ) (hn : 2 < n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (i : Fin n) :
    pfaffian n A = ∑ j : Fin n,
      if h : i = j then 0
      else (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + ρ (i : ℕ) (j : ℕ) + 1) * A i j *
        pfaffian (n - 2) ((deleteIJ A i j h).submatrix
          (finCongr (by omega : n - 2 = n - 2)) (finCongr (by omega : n - 2 = n - 2))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := PfRowExp.rowExp m A hA i
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp only [PfRowExp.itTerm, dif_pos hij]
  · have hfc : ∀ (M : Matrix (Fin (m + 2 - 2)) (Fin (m + 2 - 2)) ℤ)
        (e : m + 2 - 2 = m + 2 - 2),
        M.submatrix (finCongr e) (finCongr e) = M := by
      intro M e
      ext a b
      rfl
    simp only [PfRowExp.itTerm, dif_neg hij, hfc]
    rfl

/-- 35. Example: using `[A]_{i,j} = -[A]_{j,i}`, the row-`j` expansion equals
`-∑_{i ≠ j} (-1)^{i+j+ρ(i,j)} [A]_{i,j} pf A({i,j}|{i,j})`, i.e. formally the
expansion along column `j`. -/
theorem pfaffian_column_expansion (n : ℕ) (hn : 2 < n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (j : Fin n) :
    pfaffian n A = ∑ i : Fin n,
      if h : i = j then 0
      else (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + ρ (i : ℕ) (j : ℕ) + 1) * A i j *
        pfaffian (n - 2) ((deleteIJ A i j h).submatrix
          (finCongr (by omega : n - 2 = n - 2)) (finCongr (by omega : n - 2 = n - 2))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h34 := pfaffian_row_expansion (m + 2) hn A hA j
  rw [h34]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : i = j
  · rw [dif_pos hij.symm, dif_pos hij]
  · have hji : j ≠ i := Ne.symm hij
    rw [dif_neg hji, dif_neg hij]
    have hfc : ∀ (M : Matrix (Fin (m + 2 - 2)) (Fin (m + 2 - 2)) ℤ)
        (e : m + 2 - 2 = m + 2 - 2),
        M.submatrix (finCongr e) (finCongr e) = M := by
      intro M e
      ext a b
      rfl
    rw [hfc, hfc]
    have hdel : deleteIJ A j i hji = deleteIJ A i j hij :=
      PfRowExp.delIJComm A j i hji
    rw [hdel]
    have hAji : A j i = -A i j := by
      have h := hA.2 i j
      omega
    have hpow : (-1 : ℤ) ^ ((j : ℕ) + (i : ℕ) + ρ (j : ℕ) (i : ℕ) + 1 + 1) =
        (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + ρ (i : ℕ) (j : ℕ) + 1) := by
      apply PfRowExp.negOnePowEq
      unfold ρ
      split_ifs <;> omega
    rw [pow_succ] at hpow
    rw [hAji]
    linear_combination (A i j * pfaffian (m + 2 - 2) (deleteIJ A i j hij)) * hpow

/-! ## Diagonalization -/

/-- One step of the diagonalization: adding `s` times row `p` to row `q`
(`p ≠ q`), i.e. multiplying on the left by `E(m;q,p;s)`. -/
def RowAdd (m n : ℕ) (p q : Fin m) (s : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) ℤ :=
  E m q p s * A

/-- One step of the diagonalization: adding `s` times column `p` to column `q`
(`p ≠ q`), i.e. multiplying on the right by `E(n;p,q;s)`. -/
def ColAdd (m n : ℕ) (p q : Fin n) (s : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) ℤ :=
  A * E n p q s

/-- `B` is reached from `A` by finitely many row and column additions (each
adding a multiple of one row/column to another). -/
inductive ReachableByAdditions (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℤ → Matrix (Fin m) (Fin n) ℤ → Prop
  | refl (A) : ReachableByAdditions m n A A
  | row {A B : Matrix (Fin m) (Fin n) ℤ} (h : ReachableByAdditions m n A B)
      (p q : Fin m) (hpq : p ≠ q) (s : ℤ) :
      ReachableByAdditions m n A (RowAdd m n p q s B)
  | col {A B : Matrix (Fin m) (Fin n) ℤ} (h : ReachableByAdditions m n A B)
      (p q : Fin n) (hpq : p ≠ q) (s : ℤ) :
      ReachableByAdditions m n A (ColAdd m n p q s B)
/-- Composition of reachability: `ReachableByAdditions` is transitive. -/
lemma ReachableByAdditions.trans {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) ℤ}
    (h1 : ReachableByAdditions m n A B) (h2 : ReachableByAdditions m n B C) :
    ReachableByAdditions m n A C := by
  induction h2 generalizing A with
  | refl => exact h1
  | row _ p q hpq s ih => exact ReachableByAdditions.row (ih h1) p q hpq s
  | col _ p q hpq s ih => exact ReachableByAdditions.col (ih h1) p q hpq s

/-- `E` on shifted indices restricts to `E` on the smaller index type. -/
lemma E_succ_succ (m : ℕ) (p q : Fin m) (s : ℤ) (i j : Fin m) :
    E (m+1) p.succ q.succ s i.succ j.succ = E m p q s i j := by
  show (if i.succ = p.succ ∧ j.succ = q.succ then s else if i.succ = j.succ then (1:ℤ) else 0)
      = (if i = p ∧ j = q then s else if i = j then 1 else 0)
  by_cases h : i = p ∧ j = q
  · rw [if_pos (show i.succ = p.succ ∧ j.succ = q.succ from ⟨by rw [h.1], by rw [h.2]⟩), if_pos h]
  · rw [if_neg (fun h' => h ⟨Fin.succ_injective m h'.1, Fin.succ_injective m h'.2⟩)]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_neg h, if_pos rfl]
    · rw [if_neg (fun h' => hij (Fin.succ_injective m h')), if_neg h, if_neg hij]

/-- The `(0,0)` entry of `E` on shifted indices is `1`. -/
lemma E_succ_succ_zero_zero (m : ℕ) (p q : Fin m) (s : ℤ) :
    E (m+1) p.succ q.succ s 0 0 = 1 := by
  show (if (0:Fin (m+1)) = p.succ ∧ (0:Fin (m+1)) = q.succ then s
      else if (0:Fin (m+1)) = 0 then (1:ℤ) else 0) = 1
  rw [if_neg (fun h => Fin.succ_ne_zero p h.1.symm), if_pos rfl]

/-- The `(0, j+1)` entry of `E` on shifted indices is `0`. -/
lemma E_succ_succ_zero_succ (m : ℕ) (p q : Fin m) (s : ℤ) (j : Fin m) :
    E (m+1) p.succ q.succ s 0 j.succ = 0 := by
  show (if (0:Fin (m+1)) = p.succ ∧ j.succ = q.succ then s
      else if (0:Fin (m+1)) = j.succ then (1:ℤ) else 0) = 0
  rw [if_neg (fun h => Fin.succ_ne_zero p h.1.symm), if_neg (fun h => Fin.succ_ne_zero j h.symm)]

/-- The `(i+1, 0)` entry of `E` on shifted indices is `0`. -/
lemma E_succ_succ_succ_zero (m : ℕ) (p q : Fin m) (s : ℤ) (i : Fin m) :
    E (m+1) p.succ q.succ s i.succ 0 = 0 := by
  show (if i.succ = p.succ ∧ (0:Fin (m+1)) = q.succ then s
      else if i.succ = (0:Fin (m+1)) then (1:ℤ) else 0) = 0
  rw [if_neg (fun h => Fin.succ_ne_zero q h.2.symm), if_neg (fun h => Fin.succ_ne_zero i h)]

/-- Restricting `E` on shifted indices gives `E`. -/
lemma E_submatrix_succ_succ (k : ℕ) (p q : Fin k) (s : ℤ) :
    (E (k+1) p.succ q.succ s).submatrix Fin.succ Fin.succ = E k p q s := by
  ext i j
  exact E_succ_succ k p q s i j

/-- The remainder of an integer upon division stays smaller in absolute value. -/
lemma natAbs_emod_lt (a b : ℤ) (hb : b ≠ 0) : (a % b).natAbs < b.natAbs := by
  have h1 : 0 ≤ a % b := Int.emod_nonneg a hb
  have h2 : a % b < |b| := Int.emod_lt_abs a hb
  rw [Int.abs_eq_natAbs] at h2
  have := Int.natAbs_lt_natAbs_of_nonneg_of_lt h1 h2
  rwa [Int.natAbs_natCast] at this

/-- The gcd of two nonzero naturals is strictly below their maximum unless they coincide. -/
lemma gcd_lt_max (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) : a.gcd b < max a b := by
  rcases le_or_lt a b with h' | h'
  · have hmax : max a b = b := max_eq_right h'
    rw [hmax]
    have hb' : 0 < b := Nat.pos_of_ne_zero hb
    have hle : a.gcd b ≤ b := Nat.le_of_dvd hb' (Nat.gcd_dvd_right ..)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have h2 : a.gcd b ∣ a := Nat.gcd_dvd_left ..
      rw [heq] at h2
      have ha' : 0 < a := Nat.pos_of_ne_zero ha
      have hga : b ≤ a := Nat.le_of_dvd ha' h2
      exact hne (le_antisymm hga h').symm
  · have hmax : max a b = a := max_eq_left (le_of_lt h')
    rw [hmax]
    have ha' : 0 < a := Nat.pos_of_ne_zero ha
    have hle : a.gcd b ≤ a := Nat.le_of_dvd ha' (Nat.gcd_dvd_left ..)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have h2 : a.gcd b ∣ b := Nat.gcd_dvd_right ..
      rw [heq] at h2
      have hb' : 0 < b := Nat.pos_of_ne_zero hb
      have hgb : a ≤ b := Nat.le_of_dvd hb' h2
      exact hne (le_antisymm hgb (le_of_lt h'))

/-- 36. Theorem: using finitely many column and row additions, any `m × n`
matrix `A` can be turned into `B` with `[B]_{i,j} = 0` whenever `i ≠ j`.

`ReachableByAdditions` records the actual sequence of elementary additions:
each step adds a multiple of one row to another row (`p ≠ q`) or a multiple of
one column to another column (`p ≠ q`), i.e. multiplies by `E(m;q,p;s)` on the
left or by `E(n;p,q;s)` on the right.  This is the book's statement, not the
trivial "take the diagonal part".

Proof: by Euclidean reduction on `A 0 0` one clears row 1 and column 1 by
matched row/column additions (swapping a nonzero off-diagonal entry into `A 0 0`
when needed), then applies induction to the trailing submatrix. -/
theorem diagonalizable_by_additions (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ B : Matrix (Fin m) (Fin n) ℤ,
      ReachableByAdditions m n A B ∧ (∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → B i j = 0) := by
  have hlift : ∀ {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℤ},
      ReachableByAdditions m n X Y →
      ∀ (A : Matrix (Fin (m+1)) (Fin (n+1)) ℤ),
        A.submatrix Fin.succ Fin.succ = X →
        (∀ j : Fin (n+1), (j : ℕ) ≠ 0 → A 0 j = 0) →
        (∀ i : Fin (m+1), (i : ℕ) ≠ 0 → A i 0 = 0) →
        ∃ B, ReachableByAdditions (m+1) (n+1) A B ∧
          B.submatrix Fin.succ Fin.succ = Y ∧
          (∀ j : Fin (n+1), (j : ℕ) ≠ 0 → B 0 j = 0) ∧
          (∀ i : Fin (m+1), (i : ℕ) ≠ 0 → B i 0 = 0) := by
    intro m n X Y h
    induction h with
    | refl =>
      intro A hAX hr hc
      exact ⟨A, ReachableByAdditions.refl A, hAX, hr, hc⟩
    | row h p q hpq s ih =>
      intro A hAX hr hc
      obtain ⟨B₁, hAB₁, hB₁sub, hr₁, hc₁⟩ := ih A hAX hr hc
      have hpq' : p.succ ≠ q.succ := fun h' => hpq (Fin.succ_injective m h')
      refine ⟨RowAdd (m+1) (n+1) p.succ q.succ s B₁,
        ReachableByAdditions.row hAB₁ p.succ q.succ hpq' s, ?_, ?_, ?_⟩
      · ext i j
        simp only [Matrix.submatrix_apply, RowAdd]
        rw [E_mul_row (m+1) B₁ p.succ q.succ hpq' s, E_mul_row m _ p q hpq s]
        simp only [← hB₁sub, Matrix.submatrix_apply]
        by_cases hiq : i = q
        · subst hiq
          simp
        · have hiq' : i.succ ≠ q.succ := fun h' => hiq (Fin.succ_injective m h')
          simp [hiq, hiq']
      · intro j hj
        have hrow := E_mul_row (m+1) B₁ p.succ q.succ hpq' s
        show RowAdd (m+1) (n+1) p.succ q.succ s B₁ 0 j = 0
        rw [RowAdd, hrow]
        dsimp only
        have h0q : (0 : Fin (m+1)) ≠ q.succ := fun h' => (Fin.succ_ne_zero q) h'.symm
        rw [if_neg h0q]
        exact hr₁ j hj
      · intro i hi
        have hrow := E_mul_row (m+1) B₁ p.succ q.succ hpq' s
        show RowAdd (m+1) (n+1) p.succ q.succ s B₁ i 0 = 0
        rw [RowAdd, hrow]
        dsimp only
        by_cases hiq : i = q.succ
        · rw [if_pos hiq]
          have hq0 : ((q.succ : Fin (m+1)) : ℕ) ≠ 0 := by simp
          have hp0 : ((p.succ : Fin (m+1)) : ℕ) ≠ 0 := by simp
          rw [hc₁ q.succ hq0, hc₁ p.succ hp0]
          ring
        · rw [if_neg hiq]
          exact hc₁ i hi
    | col h p q hpq s ih =>
      intro A hAX hr hc
      obtain ⟨B₁, hAB₁, hB₁sub, hr₁, hc₁⟩ := ih A hAX hr hc
      have hpq' : p.succ ≠ q.succ := fun h' => hpq (Fin.succ_injective n h')
      refine ⟨ColAdd (m+1) (n+1) p.succ q.succ s B₁,
        ReachableByAdditions.col hAB₁ p.succ q.succ hpq' s, ?_, ?_, ?_⟩
      · ext i j
        simp only [Matrix.submatrix_apply, ColAdd]
        rw [mul_E_column (n+1) B₁ p.succ q.succ hpq' s, mul_E_column n _ p q hpq s]
        simp only [← hB₁sub, Matrix.submatrix_apply]
        by_cases hjq : j = q
        · subst hjq
          simp
        · have hjq' : j.succ ≠ q.succ := fun h' => hjq (Fin.succ_injective n h')
          simp [hjq, hjq']
      · intro j hj
        have hcol := mul_E_column (n+1) B₁ p.succ q.succ hpq' s
        show ColAdd (m+1) (n+1) p.succ q.succ s B₁ 0 j = 0
        rw [ColAdd, hcol]
        dsimp only
        by_cases hjq : j = q.succ
        · rw [if_pos hjq]
          have hq0 : ((q.succ : Fin (n+1)) : ℕ) ≠ 0 := by simp
          have hp0 : ((p.succ : Fin (n+1)) : ℕ) ≠ 0 := by simp
          rw [hr₁ q.succ hq0, hr₁ p.succ hp0]
          ring
        · rw [if_neg hjq]
          exact hr₁ j hj
      · intro i hi
        have hcol := mul_E_column (n+1) B₁ p.succ q.succ hpq' s
        show ColAdd (m+1) (n+1) p.succ q.succ s B₁ i 0 = 0
        rw [ColAdd, hcol]
        dsimp only
        have h0q : (0 : Fin (n+1)) ≠ q.succ := fun h' => (Fin.succ_ne_zero q) h'.symm
        rw [if_neg h0q]
        exact hc₁ i hi

  induction m generalizing n with
  | zero =>
    exact ⟨A, ReachableByAdditions.refl A, fun i => Fin.elim0 i⟩
  | succ m ih =>
    cases n with
    | zero =>
      exact ⟨A, ReachableByAdditions.refl A, fun _ j => Fin.elim0 j⟩
    | succ n =>
      have col_batch : ∀ (L : List (Fin (n+1))), (0 : Fin (n+1)) ∉ L → L.Nodup →
          ∀ (B : Matrix (Fin (m+1)) (Fin (n+1)) ℤ) (s : Fin (n+1) → ℤ),
          ∃ C, ReachableByAdditions (m+1) (n+1) B C ∧
            (∀ i, C i 0 = B i 0) ∧
            (∀ i j, j ∈ L → C i j = B i j + s j * B i 0) ∧
            (∀ i j, j ≠ 0 → j ∉ L → C i j = B i j) := by
        intro L
        induction L with
        | nil =>
          intro _ _ B s
          exact ⟨B, ReachableByAdditions.refl B, fun i => rfl, by simp, by simp⟩
        | cons j L ihL =>
          intro h0 hj B s
          rw [List.mem_cons, not_or] at h0
          rw [List.nodup_cons] at hj
          obtain ⟨h0j, h0L⟩ := h0
          obtain ⟨hj_notin, hLnd⟩ := hj
          have h0j' : (0 : Fin (n+1)) ≠ j := h0j
          have hj0 : j ≠ 0 := fun h => h0j h.symm
          have hstep : ReachableByAdditions (m+1) (n+1) B
              (ColAdd (m+1) (n+1) 0 j (s j) B) :=
            ReachableByAdditions.col (ReachableByAdditions.refl B) 0 j h0j (s j)
          obtain ⟨C, hB₁C, hC0, hCL, hCnot⟩ := ihL h0L hLnd
            (ColAdd (m+1) (n+1) 0 j (s j) B) s
          have hB₁ : ∀ a b, ColAdd (m+1) (n+1) 0 j (s j) B a b =
              if b = j then B a j + s j * B a 0 else B a b := by
            intro a b
            rw [ColAdd, mul_E_column (n+1) B 0 j h0j' (s j)]
          refine ⟨C, hstep.trans hB₁C, ?_, ?_, ?_⟩
          · intro i
            rw [hC0 i, hB₁ i 0, if_neg h0j']
          · intro i b hb
            rw [List.mem_cons] at hb
            rcases hb with hb_eq | hbL
            · subst b
              rw [hCnot i j hj0 hj_notin, hB₁ i j, if_pos rfl]
            · have hbj : b ≠ j := fun h => hj_notin (h ▸ hbL)
              rw [hCL i b hbL, hB₁ i b, hB₁ i 0, if_neg hbj, if_neg h0j']
          · intro i b hb0 hb
            rw [List.mem_cons, not_or] at hb
            rw [hCnot i b hb0 hb.2, hB₁ i b, if_neg hb.1]

      have row_batch : ∀ (L : List (Fin (m+1))), (0 : Fin (m+1)) ∉ L → L.Nodup →
          ∀ (B : Matrix (Fin (m+1)) (Fin (n+1)) ℤ) (s : Fin (m+1) → ℤ),
          ∃ C, ReachableByAdditions (m+1) (n+1) B C ∧
            (∀ j, C 0 j = B 0 j) ∧
            (∀ i j, i ∈ L → C i j = B i j + s i * B 0 j) ∧
            (∀ i j, i ≠ 0 → i ∉ L → C i j = B i j) := by
        intro L
        induction L with
        | nil =>
          intro _ _ B s
          exact ⟨B, ReachableByAdditions.refl B, fun j => rfl, by simp, by simp⟩
        | cons i L ihL =>
          intro h0 hi B s
          rw [List.mem_cons, not_or] at h0
          rw [List.nodup_cons] at hi
          obtain ⟨h0i, h0L⟩ := h0
          obtain ⟨hi_notin, hLnd⟩ := hi
          have h0i' : (0 : Fin (m+1)) ≠ i := h0i
          have hi0 : i ≠ 0 := fun h => h0i h.symm
          have hstep : ReachableByAdditions (m+1) (n+1) B
              (RowAdd (m+1) (n+1) 0 i (s i) B) :=
            ReachableByAdditions.row (ReachableByAdditions.refl B) 0 i h0i (s i)
          obtain ⟨C, hB₁C, hC0, hCL, hCnot⟩ := ihL h0L hLnd
            (RowAdd (m+1) (n+1) 0 i (s i) B) s
          have hB₁ : ∀ a b, RowAdd (m+1) (n+1) 0 i (s i) B a b =
              if a = i then B i b + s i * B 0 b else B a b := by
            intro a b
            rw [RowAdd, E_mul_row (m+1) B 0 i h0i' (s i)]
          refine ⟨C, hstep.trans hB₁C, ?_, ?_, ?_⟩
          · intro j
            rw [hC0 j, hB₁ 0 j, if_neg h0i']
          · intro a j ha
            rw [List.mem_cons] at ha
            rcases ha with ha_eq | haL
            · subst a
              rw [hCnot i j hi0 hi_notin, hB₁ i j, if_pos rfl]
            · have hai : a ≠ i := fun h => hi_notin (h ▸ haL)
              rw [hCL a j haL, hB₁ a j, hB₁ 0 j, if_neg hai, if_neg h0i']
          · intro a j ha0 ha
            rw [List.mem_cons, not_or] at ha
            rw [hCnot a j ha0 ha.2, hB₁ a j, if_neg ha.1]

      have hclear : ∀ (k : ℕ) (B : Matrix (Fin (m+1)) (Fin (n+1)) ℤ),
          B 0 0 ≠ 0 → (B 0 0).natAbs ≤ k →
          ∃ C, ReachableByAdditions (m+1) (n+1) B C ∧
            (∀ j : Fin (n+1), (j : ℕ) ≠ 0 → C 0 j = 0) ∧
            (∀ i : Fin (m+1), (i : ℕ) ≠ 0 → C i 0 = 0) := by
        intro k
        refine Nat.strong_induction_on k ?_
        intro k ihk B hB00 hk
        have hL0_mem : ∀ j : Fin (n+1), j ∈ (univ.erase (0 : Fin (n+1))).toList ↔ j ≠ 0 := by
          intro j
          simp
        have hL0_not : (0 : Fin (n+1)) ∉ (univ.erase (0 : Fin (n+1))).toList := by simp
        have hL0_nd : (univ.erase (0 : Fin (n+1))).toList.Nodup := Finset.nodup_toList _
        obtain ⟨C, hBC, hC0, hCL, _⟩ := col_batch (univ.erase (0 : Fin (n+1))).toList
          hL0_not hL0_nd B (fun j => -(B 0 j / B 0 0))
        have hC00 : C 0 0 = B 0 0 := hC0 0
        have hC00ne : C 0 0 ≠ 0 := by rw [hC00]; exact hB00
        have hCmod : ∀ j : Fin (n+1), j ≠ 0 → C 0 j = B 0 j % B 0 0 := by
          intro j hj
          rw [hCL 0 j ((hL0_mem j).mpr hj), Int.emod_def]
          ring
        by_cases hrowz : ∀ j : Fin (n+1), (j : ℕ) ≠ 0 → C 0 j = 0
        · have hL1_not : (0 : Fin (m+1)) ∉ (univ.erase (0 : Fin (m+1))).toList := by simp
          have hL1_nd : (univ.erase (0 : Fin (m+1))).toList.Nodup := Finset.nodup_toList _
          have hL1_mem : ∀ i : Fin (m+1), i ∈ (univ.erase (0 : Fin (m+1))).toList ↔ i ≠ 0 := by
            intro i
            simp
          obtain ⟨D, hCD, hD0, hDL, _⟩ := row_batch (univ.erase (0 : Fin (m+1))).toList
            hL1_not hL1_nd C (fun i => -(C i 0 / C 0 0))
          have hDmod : ∀ i : Fin (m+1), i ≠ 0 → D i 0 = C i 0 % C 0 0 := by
            intro i hi
            rw [hDL i 0 ((hL1_mem i).mpr hi), Int.emod_def]
            ring
          by_cases hcolz : ∀ i : Fin (m+1), (i : ℕ) ≠ 0 → D i 0 = 0
          · refine ⟨D, hBC.trans hCD, ?_, ?_⟩
            · intro j hj
              rw [hD0 j]
              exact hrowz j hj
            · exact hcolz
          · push_neg at hcolz
            obtain ⟨i₀, hi₀val, hi₀⟩ := hcolz
            have hi₀fin : i₀ ≠ 0 := by
              intro h
              subst h
              simp at hi₀val
            have h0i₀ : (0 : Fin (m+1)) ≠ i₀ := fun h => hi₀fin h.symm
            set D₁ := RowAdd (m+1) (n+1) 0 i₀ 1 D with hD₁def
            set E_sw := RowAdd (m+1) (n+1) i₀ 0 (-1) D₁ with hEswdef
            have hDE : ReachableByAdditions (m+1) (n+1) D E_sw := by
              rw [hEswdef, hD₁def]
              exact ReachableByAdditions.row
                (ReachableByAdditions.row (ReachableByAdditions.refl D) 0 i₀ h0i₀ 1)
                i₀ 0 hi₀fin (-1)
            have hEsw00 : E_sw 0 0 = -D i₀ 0 := by
              have h1 : ∀ a b, D₁ a b = if a = i₀ then D i₀ b + 1 * D 0 b else D a b := by
                intro a b
                rw [hD₁def, RowAdd, E_mul_row (m+1) D 0 i₀ h0i₀ 1]
              have h2 : ∀ a b, E_sw a b = if a = 0 then D₁ 0 b + (-1) * D₁ i₀ b else D₁ a b := by
                intro a b
                rw [hEswdef, RowAdd, E_mul_row (m+1) D₁ i₀ 0 hi₀fin (-1)]
              rw [h2 0 0, if_pos rfl, h1 0 0, h1 i₀ 0, if_neg h0i₀, if_pos rfl]
              ring
            have hlt : (E_sw 0 0).natAbs < k := by
              rw [hEsw00, Int.natAbs_neg, hDmod i₀ hi₀fin, hC00]
              exact lt_of_lt_of_le (natAbs_emod_lt (C i₀ 0) (B 0 0) hB00) hk
            have hne : E_sw 0 0 ≠ 0 := by
              rw [hEsw00]
              exact neg_ne_zero.mpr hi₀
            obtain ⟨F, hEF, hrF, hcF⟩ := ihk _ hlt E_sw hne (le_refl _)
            exact ⟨F, hBC.trans (hCD.trans (hDE.trans hEF)), hrF, hcF⟩
        · push_neg at hrowz
          obtain ⟨j₀, hj₀val, hj₀⟩ := hrowz
          have hj₀fin : j₀ ≠ 0 := by
            intro h
            subst h
            simp at hj₀val
          have h0j₀ : (0 : Fin (n+1)) ≠ j₀ := fun h => hj₀fin h.symm
          set C₁ := ColAdd (m+1) (n+1) 0 j₀ 1 C with hC₁def
          set E_sw := ColAdd (m+1) (n+1) j₀ 0 (-1) C₁ with hEswdef
          have hCE : ReachableByAdditions (m+1) (n+1) C E_sw := by
            rw [hEswdef, hC₁def]
            exact ReachableByAdditions.col
              (ReachableByAdditions.col (ReachableByAdditions.refl C) 0 j₀ h0j₀ 1)
              j₀ 0 hj₀fin (-1)
          have hEsw00 : E_sw 0 0 = -C 0 j₀ := by
            have h1 : ∀ a b, C₁ a b = if b = j₀ then C a j₀ + 1 * C a 0 else C a b := by
              intro a b
              rw [hC₁def, ColAdd, mul_E_column (n+1) C 0 j₀ h0j₀ 1]
            have h2 : ∀ a b, E_sw a b = if b = 0 then C₁ a 0 + (-1) * C₁ a j₀ else C₁ a b := by
              intro a b
              rw [hEswdef, ColAdd, mul_E_column (n+1) C₁ j₀ 0 hj₀fin (-1)]
            rw [h2 0 0, if_pos rfl, h1 0 0, h1 0 j₀, if_neg h0j₀, if_pos rfl]
            ring
          have hlt : (E_sw 0 0).natAbs < k := by
            rw [hEsw00, Int.natAbs_neg, hCmod j₀ hj₀fin]
            exact lt_of_lt_of_le (natAbs_emod_lt _ _ hB00) hk
          have hne : E_sw 0 0 ≠ 0 := by
            rw [hEsw00]
            exact neg_ne_zero.mpr hj₀
          obtain ⟨F, hEF, hrF, hcF⟩ := ihk _ hlt E_sw hne (le_refl _)
          exact ⟨F, hBC.trans (hCE.trans hEF), hrF, hcF⟩

      by_cases hzero : ∀ i j, A i j = 0
      · exact ⟨A, ReachableByAdditions.refl A, fun i j _ => hzero i j⟩
      push_neg at hzero
      obtain ⟨p₀, q₀, hp₀q₀⟩ := hzero
      have hinit : ∃ B₁, ReachableByAdditions (m+1) (n+1) A B₁ ∧ B₁ 0 0 ≠ 0 := by
        by_cases h00 : A 0 0 = 0
        · by_cases hc : ∃ i : Fin (m+1), (i : ℕ) ≠ 0 ∧ A i 0 ≠ 0
          · obtain ⟨i₀, hi₀val, hi₀⟩ := hc
            have hi₀fin : i₀ ≠ 0 := by
              intro h; subst h; simp at hi₀val
            refine ⟨RowAdd (m+1) (n+1) i₀ 0 1 A,
              ReachableByAdditions.row (ReachableByAdditions.refl A) i₀ 0 hi₀fin 1, ?_⟩
            have hform := E_mul_row (m+1) A i₀ 0 hi₀fin 1
            rw [RowAdd, hform]
            simp only [if_pos rfl, h00, one_mul, zero_add]
            exact hi₀
          · push_neg at hc
            by_cases hr : ∃ j : Fin (n+1), (j : ℕ) ≠ 0 ∧ A 0 j ≠ 0
            · obtain ⟨j₀, hj₀val, hj₀⟩ := hr
              have hj₀fin : j₀ ≠ 0 := by
                intro h; subst h; simp at hj₀val
              refine ⟨ColAdd (m+1) (n+1) j₀ 0 1 A,
                ReachableByAdditions.col (ReachableByAdditions.refl A) j₀ 0 hj₀fin 1, ?_⟩
              have hform := mul_E_column (n+1) A j₀ 0 hj₀fin 1
              rw [ColAdd, hform]
              simp only [if_pos rfl, h00, one_mul, zero_add]
              exact hj₀
            · push_neg at hr
              have hAcol : ∀ i : Fin (m+1), A i 0 = 0 := by
                intro i
                by_cases hi : (i : ℕ) = 0
                · have hi0 : i = 0 := Fin.ext hi
                  rw [hi0, h00]
                · exact hc i hi
              have hArow : ∀ j : Fin (n+1), A 0 j = 0 := by
                intro j
                by_cases hj : (j : ℕ) = 0
                · have hj0 : j = 0 := Fin.ext hj
                  rw [hj0, h00]
                · exact hr j hj
              have hq₀fin : q₀ ≠ 0 := fun h => hp₀q₀ (by rw [h]; exact hAcol p₀)
              have hp₀fin : p₀ ≠ 0 := fun h => hp₀q₀ (by rw [h]; exact hArow q₀)
              set X := RowAdd (m+1) (n+1) p₀ 0 1 A with hXdef
              set B₁ := ColAdd (m+1) (n+1) q₀ 0 1 X with hB₁def
              refine ⟨B₁, ?_, ?_⟩
              · rw [hB₁def, hXdef]
                exact ReachableByAdditions.col
                  (ReachableByAdditions.row (ReachableByAdditions.refl A) p₀ 0 hp₀fin 1)
                  q₀ 0 hq₀fin 1
              · have hX : ∀ a b, X a b = if a = 0 then A 0 b + 1 * A p₀ b else A a b := by
                  intro a b
                  rw [hXdef, RowAdd, E_mul_row (m+1) A p₀ 0 hp₀fin 1]
                have hB₁f : ∀ a b, B₁ a b = if b = 0 then X a 0 + 1 * X a q₀ else X a b := by
                  intro a b
                  rw [hB₁def, ColAdd, mul_E_column (n+1) X q₀ 0 hq₀fin 1]
                rw [hB₁f 0 0, if_pos rfl, hX 0 0, hX 0 q₀, if_pos rfl, if_pos rfl,
                  h00, hAcol p₀, hArow q₀]
                simpa using hp₀q₀
        · exact ⟨A, ReachableByAdditions.refl A, h00⟩
      obtain ⟨B₁, hAB₁, hB₁00⟩ := hinit
      obtain ⟨B₂, hB₁B₂, hrB₂, hcB₂⟩ := hclear (B₁ 0 0).natAbs B₁ hB₁00 (le_refl _)
      have hAB₂ : ReachableByAdditions (m+1) (n+1) A B₂ := hAB₁.trans hB₁B₂
      obtain ⟨C, hsubC, hCdiag⟩ := ih n (B₂.submatrix Fin.succ Fin.succ)
      obtain ⟨B, hB₂B, hBsub, hBrow, hBcol⟩ := hlift hsubC B₂ rfl hrB₂ hcB₂
      refine ⟨B, hAB₂.trans hB₂B, ?_⟩
      intro i j hij
      by_cases hi : (i : ℕ) = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst i
        exact hBrow j (by omega)
      · by_cases hj : (j : ℕ) = 0
        · have hj0 : j = 0 := Fin.ext hj
          subst j
          exact hBcol i hi
        · have hi_lt : (i : ℕ) < m + 1 := i.isLt
          have hj_lt : (j : ℕ) < n + 1 := j.isLt
          let i' : Fin m := ⟨(i : ℕ) - 1, by omega⟩
          let j' : Fin n := ⟨(j : ℕ) - 1, by omega⟩
          have his : i'.succ = i := by
            apply Fin.ext
            show ((i : ℕ) - 1) + 1 = (i : ℕ)
            omega
          have hjs : j'.succ = j := by
            apply Fin.ext
            show ((j : ℕ) - 1) + 1 = (j : ℕ)
            omega
          rw [← his, ← hjs]
          have hsubapp : B i'.succ j'.succ = (B.submatrix Fin.succ Fin.succ) i' j' := rfl
          rw [hsubapp, hBsub]
          apply hCdiag
          show ((i : ℕ) - 1) ≠ ((j : ℕ) - 1)
          omega

/-- `EIdx m p q s` is `E(m;p,q;s)` for `ℕ`-valued indices: entry `(i, j)` is `1`
on the diagonal plus `s` when `(i : ℕ) = p` and `(j : ℕ) = q`.  Whenever `s = 0`
or `p, q` are out of range, `EIdx m p q s = 1` — the book's convention that
`E(m; u, 1; 0) = I_m` for out-of-range `u`. -/
def EIdx (m : ℕ) (p q : ℕ) (s : ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (if (i : ℕ) = (j : ℕ) then 1 else 0) +
    if (i : ℕ) = p ∧ (j : ℕ) = q then s else 0

private lemma EIdx_zero (m p q : ℕ) : EIdx m p q 0 = 1 := by
  ext i j
  simp [EIdx, Matrix.one_apply, Fin.ext_iff]

private lemma EIdx_eq_E {m : ℕ} (p q : Fin m) (hpq : p ≠ q) (s : ℤ) :
    EIdx m (p : ℕ) (q : ℕ) s = E m p q s := by
  ext i j
  have hpq' : (p : ℕ) ≠ (q : ℕ) := fun h => hpq (Fin.ext h)
  simp only [EIdx, E]
  by_cases hp : i = p <;> by_cases hq : j = q <;> by_cases hij : i = j <;>
    simp_all [Fin.ext_iff]

/-- 37. Theorem: explicitly, for EVERY `m × n` matrix `A` (all `m, n : ℕ`,
including `m = 0`, `m = 1`, `n = 0`, `n = 1`), there are equal-length sequences
of `E`-type matrices `G_1, …, G_u` (right, `E(n;p,q;s)` with `p ≠ q`) and
`H_1, …, H_u` (left, `E(m;p',q';s')` with `p' ≠ q'`) such that
`[(H_u ⋯ H_2 H_1) A (G_1 G_2 ⋯ G_u)]_{i,j} = 0` whenever `i ≠ j`.

As in the book, the indices `p, q, p', q'` are natural numbers (`p k ≠ q k` and
`p' k ≠ q' k` are required in `ℕ`), and `EIdx` realizes the book's convention
that an out-of-range elementary matrix such as `E(m; u, 1; 0)` with `u > m` is
the identity `I_m` (`EIdx m p q 0 = 1` for all `p, q`, in range or not).  The
"do nothing" padding factors used to equalize the numbers of column and row
additions are `EIdx _ 0 1 0 = 1` with `0 ≠ 1` in `ℕ`, so no `2 ≤ m` or `2 ≤ n`
hypothesis is needed.

Proof: follows from item 36 by pairing each column addition with a "do nothing"
row addition `EIdx m 0 1 0 = 1` and conversely. -/
theorem diagonalizable_by_E (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ (u : ℕ) (p q : Fin u → ℕ) (s : Fin u → ℤ)
      (p' q' : Fin u → ℕ) (s' : Fin u → ℤ),
      (∀ k, p k ≠ q k) ∧ (∀ k, p' k ≠ q' k) ∧
      (∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) →
        ((List.ofFn fun k : Fin u => EIdx m (p' k) (q' k) (s' k)).prod * A *
          (List.ofFn fun k : Fin u => EIdx n (p k) (q k) (s k)).prod) i j = 0) := by
  obtain ⟨B, hAB, hBdiag⟩ := diagonalizable_by_additions m n A
  have hlists : ∀ {A B : Matrix (Fin m) (Fin n) ℤ},
      ReachableByAdditions m n A B →
      ∃ ls : List (ℕ × ℕ × ℤ), ∃ rs : List (ℕ × ℕ × ℤ),
        ls.length = rs.length ∧
        (∀ t ∈ ls, t.1 ≠ t.2.1) ∧
        (∀ t ∈ rs, t.1 ≠ t.2.1) ∧
        ((ls.map (fun t : ℕ × ℕ × ℤ => EIdx m t.1 t.2.1 t.2.2)).reverse.prod * A *
          (rs.map (fun t : ℕ × ℕ × ℤ => EIdx n t.1 t.2.1 t.2.2)).prod) = B := by
    intro A₀ B₀ h
    induction h with
    | refl =>
      exact ⟨[], [], rfl, by simp, by simp, by simp⟩
    | row h p q hpq s ih =>
      obtain ⟨ls, rs, hlen, hls, hrs, heq⟩ := ih
      refine ⟨ls ++ [((q : ℕ), (p : ℕ), s)], rs ++ [(0, 1, 0)], by simp [hlen], ?_, ?_, ?_⟩
      · intro t ht
        rw [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | ht
        · exact hls t ht
        · subst t
          exact fun h' => hpq (Fin.ext h').symm
      · intro t ht
        rw [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | ht
        · exact hrs t ht
        · subst t
          decide
      · have hLprod : ((ls ++ [((q : ℕ), (p : ℕ), s)]).map
            (fun t : ℕ × ℕ × ℤ => EIdx m t.1 t.2.1 t.2.2)).reverse.prod =
            E m q p s * (ls.map (fun t : ℕ × ℕ × ℤ => EIdx m t.1 t.2.1 t.2.2)).reverse.prod := by
          rw [List.map_append, List.reverse_append]
          simp [EIdx_eq_E q p hpq.symm s]
        have hRprod : ((rs ++ [(0, 1, 0)]).map
            (fun t : ℕ × ℕ × ℤ => EIdx n t.1 t.2.1 t.2.2)).prod =
            (rs.map (fun t : ℕ × ℕ × ℤ => EIdx n t.1 t.2.1 t.2.2)).prod := by
          have h1 : (rs ++ [(0, 1, 0)]).map (fun t : ℕ × ℕ × ℤ => EIdx n t.1 t.2.1 t.2.2) =
              rs.map (fun t : ℕ × ℕ × ℤ => EIdx n t.1 t.2.1 t.2.2) ++ [1] := by
            rw [List.map_append]
            simp [EIdx_zero]
          rw [h1, List.prod_append]
          simp
        rw [hLprod, hRprod, RowAdd, ← heq]
        simp only [Matrix.mul_assoc]
    | col h p q hpq s ih =>
      obtain ⟨ls, rs, hlen, hls, hrs, heq⟩ := ih
      refine ⟨ls ++ [(0, 1, 0)], rs ++ [((p : ℕ), (q : ℕ), s)], by simp [hlen], ?_, ?_, ?_⟩
      · intro t ht
        rw [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | ht
        · exact hls t ht
        · subst t
          decide
      · intro t ht
        rw [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | ht
        · exact hrs t ht
        · subst t
          exact fun h' => hpq (Fin.ext h')
      · have hLprod : ((ls ++ [(0, 1, 0)]).map
            (fun t : ℕ × ℕ × ℤ => EIdx m t.1 t.2.1 t.2.2)).reverse.prod =
            (ls.map (fun t : ℕ × ℕ × ℤ => EIdx m t.1 t.2.1 t.2.2)).reverse.prod := by
          have h1 : (ls ++ [(0, 1, 0)]).map (fun t : ℕ × ℕ × ℤ => EIdx m t.1 t.2.1 t.2.2) =
              ls.map (fun t : ℕ × ℕ × ℤ => EIdx m t.1 t.2.1 t.2.2) ++ [1] := by
            rw [List.map_append]
            simp [EIdx_zero]
          rw [h1, List.reverse_append]
          simp
        have hRprod : ((rs ++ [((p : ℕ), (q : ℕ), s)]).map
            (fun t : ℕ × ℕ × ℤ => EIdx n t.1 t.2.1 t.2.2)).prod =
            (rs.map (fun t : ℕ × ℕ × ℤ => EIdx n t.1 t.2.1 t.2.2)).prod * E n p q s := by
          rw [List.map_append, List.prod_append]
          simp [EIdx_eq_E p q hpq s]
        rw [hLprod, hRprod, ColAdd, ← heq]
        simp only [Matrix.mul_assoc]
  obtain ⟨ls, rs, hlen, hls, hrs, heq⟩ := hlists hAB
  refine ⟨ls.reverse.length,
    fun k : Fin ls.reverse.length => (rs.get (k.cast (by simp [hlen]))).1,
    fun k : Fin ls.reverse.length => (rs.get (k.cast (by simp [hlen]))).2.1,
    fun k : Fin ls.reverse.length => (rs.get (k.cast (by simp [hlen]))).2.2,
    fun k : Fin ls.reverse.length => (ls.reverse.get k).1,
    fun k : Fin ls.reverse.length => (ls.reverse.get k).2.1,
    fun k : Fin ls.reverse.length => (ls.reverse.get k).2.2, ?_, ?_, ?_⟩
  · intro k
    exact hrs _ (List.get_mem _ _)
  · intro k
    have hmem := List.get_mem ls.reverse k
    rw [List.mem_reverse] at hmem
    exact hls _ hmem
  · have hofn_l :
        List.ofFn (fun k : Fin ls.reverse.length =>
          EIdx m (ls.reverse.get k).1 (ls.reverse.get k).2.1 (ls.reverse.get k).2.2) =
        ls.reverse.map (fun t : ℕ × ℕ × ℤ => EIdx m t.1 t.2.1 t.2.2) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [List.get_eq_getElem]
    have hofn_r :
        List.ofFn (fun k : Fin ls.reverse.length =>
          EIdx n (rs.get (k.cast (by simp [hlen]))).1
            (rs.get (k.cast (by simp [hlen]))).2.1
            (rs.get (k.cast (by simp [hlen]))).2.2) =
        rs.map (fun t : ℕ × ℕ × ℤ => EIdx n t.1 t.2.1 t.2.2) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp [List.get_eq_getElem]
    rw [hofn_l, hofn_r]
    have hmat : (ls.reverse.map (fun t : ℕ × ℕ × ℤ => EIdx m t.1 t.2.1 t.2.2)).prod * A *
        (rs.map (fun t : ℕ × ℕ × ℤ => EIdx n t.1 t.2.1 t.2.2)).prod = B := by
      rw [List.map_reverse]
      exact heq
    intro i j hij
    rw [hmat]
    exact hBdiag i j hij

namespace PfM

/-- The matching on `Fin (m + m)`: `i ↦ i + m` for `i < m`, `i ↦ i - m` otherwise. -/
private def mt (m : ℕ) (x : Fin (m + m)) : Fin (m + m) :=
  if h : (x : ℕ) < m then ⟨x + m, by omega⟩ else ⟨x - m, by omega⟩

private lemma mt_left {m : ℕ} {x : Fin (m + m)} (h : (x : ℕ) < m) :
    mt m x = ⟨x + m, by omega⟩ := by
  unfold mt
  rw [dif_pos h]

private lemma mt_right {m : ℕ} {x : Fin (m + m)} (h : ¬ (x : ℕ) < m) :
    mt m x = ⟨x - m, by omega⟩ := by
  unfold mt
  rw [dif_neg h]

private lemma lt_mt_iff (m : ℕ) (x : Fin (m + m)) : x < mt m x ↔ (x : ℕ) < m := by
  by_cases h : (x : ℕ) < m
  · rw [mt_left h, Fin.lt_def]
    simp only [Fin.val_mk]
    omega
  · rw [mt_right h, Fin.lt_def]
    simp only [Fin.val_mk]
    have : x < m + m := x.isLt
    omega

private lemma mt_involutive (m : ℕ) : Function.Involutive (mt m) := by
  intro x
  by_cases h : (x : ℕ) < m
  · rw [mt_left h]
    have h2 : ¬ ((⟨x + m, by omega⟩ : Fin (m + m)) : ℕ) < m := by
      show ¬ (x + m) < m
      omega
    rw [mt_right h2]
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  · rw [mt_right h]
    have h2 : ((⟨x - m, by omega⟩ : Fin (m + m)) : ℕ) < m := by
      show x - m < m
      have : x < m + m := x.isLt
      omega
    rw [mt_left h2]
    apply Fin.ext
    simp only [Fin.val_mk]
    have : x < m + m := x.isLt
    omega

/-- The matching as a permutation. -/
private def matchPerm (m : ℕ) : Equiv.Perm (Fin (m + m)) :=
  Function.Involutive.toPerm (mt m) (mt_involutive m)

private lemma matchPerm_apply (m : ℕ) (x : Fin (m + m)) : (matchPerm m) x = mt m x := by
  rw [matchPerm, Function.Involutive.toPerm]
  rfl

end PfM

namespace PfM

open Finset

/-- Reindexing a `Fin (m+m)` into `Fin m ⊕ Fin m` via `finSumFinEquiv`. -/
private lemma finSumFinEquiv_inl_val (m : ℕ) (i : Fin m) :
    (((finSumFinEquiv (Sum.inl i)) : Fin (m + m)) : ℕ) = i := by
  rw [finSumFinEquiv_apply_left]
  rfl

private lemma finSumFinEquiv_inr_val (m : ℕ) (i : Fin m) :
    (((finSumFinEquiv (Sum.inr i)) : Fin (m + m)) : ℕ) = m + i := by
  rw [finSumFinEquiv_apply_right]
  rfl

private lemma mt_inl (m : ℕ) (i : Fin m) :
    mt m (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inr i) := by
  apply Fin.ext
  rw [mt_left, finSumFinEquiv_inr_val]
  · simp only [Fin.val_mk, finSumFinEquiv_inl_val]
    omega
  · rw [finSumFinEquiv_inl_val]
    exact i.isLt

private lemma mt_inr (m : ℕ) (i : Fin m) :
    mt m (finSumFinEquiv (Sum.inr i)) = finSumFinEquiv (Sum.inl i) := by
  apply Fin.ext
  have h : ¬ ((finSumFinEquiv (Sum.inr i) : Fin (m + m)) : ℕ) < m := by
    rw [finSumFinEquiv_inr_val]
    omega
  rw [mt_right h, finSumFinEquiv_inl_val]
  simp only [Fin.val_mk, finSumFinEquiv_inr_val]
  omega

end PfM


/-- The upper ends `{i | i < σ i}` of the matching are the `inl` block. -/
private lemma left_arcs (m : ℕ) :
    (Finset.univ.filter (fun i : Fin (m + m) => i < PfM.matchPerm m i)) =
      Finset.univ.image (fun i : Fin m => finSumFinEquiv (Sum.inl i)) := by
  ext x
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro hx
    rcases h : finSumFinEquiv.symm x with i | i
    · refine ⟨i, ?_⟩
      rw [← h, Equiv.apply_symm_apply]
    · exfalso
      have hx' : x = finSumFinEquiv (Sum.inr i) := by rw [← h, Equiv.apply_symm_apply]
      rw [hx', PfM.matchPerm_apply, PfM.mt_inr, Fin.lt_def, PfM.finSumFinEquiv_inl_val,
        PfM.finSumFinEquiv_inr_val] at hx
      omega
  · rintro ⟨i, rfl⟩
    rw [PfM.matchPerm_apply, PfM.mt_inl, Fin.lt_def, PfM.finSumFinEquiv_inl_val,
      PfM.finSumFinEquiv_inr_val]
    omega

private lemma crossPairs_matchPerm (m : ℕ) :
    crossPairs (PfM.matchPerm m) =
      (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).image
        (fun p : Fin m × Fin m =>
          (finSumFinEquiv (Sum.inl p.1), finSumFinEquiv (Sum.inl p.2))) := by
  rw [crossPairs, left_arcs]
  apply Finset.Subset.antisymm
  · intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hp1, hpp⟩ := hp
    rw [Finset.mem_product] at hp1
    obtain ⟨hx, hy⟩ := hp1
    rw [Finset.mem_image] at hx hy ⊢
    obtain ⟨i, -, hix⟩ := hx
    obtain ⟨j, -, hjy⟩ := hy
    have hxi : (p.1 : ℕ) = (i : ℕ) := by rw [← hix, PfM.finSumFinEquiv_inl_val]
    have hyj : (p.2 : ℕ) = (j : ℕ) := by rw [← hjy, PfM.finSumFinEquiv_inl_val]
    have h1v : (p.1 : ℕ) < (p.2 : ℕ) := hpp.1
    have hij : i < j := by
      rw [Fin.lt_def]
      omega
    refine ⟨(i, j), ?_, Prod.ext hix hjy⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hij⟩
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hp
    rw [Finset.mem_filter] at hij
    have hij' : (i : ℕ) < (j : ℕ) := hij.2
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [Fin.lt_def]; exact hij'
    · rw [PfM.matchPerm_apply, PfM.mt_inl, Fin.lt_def, PfM.finSumFinEquiv_inl_val,
        PfM.finSumFinEquiv_inr_val]
      have hj' : (j : ℕ) < m := j.isLt
      omega
    · rw [PfM.matchPerm_apply, PfM.matchPerm_apply, PfM.mt_inl, PfM.mt_inl, Fin.lt_def,
        PfM.finSumFinEquiv_inr_val, PfM.finSumFinEquiv_inr_val]
      omega

/-- The cardinality of the crossing pairs of the matching. -/
private lemma card_crossPairs_matchPerm (m : ℕ) :
    (crossPairs (PfM.matchPerm m)).card = m * (m - 1) / 2 := by
  rw [crossPairs_matchPerm, Finset.card_image_of_injective]
  · have hsum : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card
        = ∑ p : Fin m, (Finset.Ioi p).card := by
      rw [Finset.card_filter]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simpa only [Finset.filter_lt_eq_Ioi] using
        (Finset.sum_boole (fun q : Fin m => p < q) Finset.univ)
    rw [hsum]
    have h1 : ∑ p : Fin m, (Finset.Ioi p).card = ∑ p : Fin m, (m - 1 - (p : ℕ)) := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [Fin.card_Ioi]
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => m - 1 - i) m]
    have h2 : ∑ i ∈ Finset.range m, (m - 1 - i) = ∑ i ∈ Finset.range m, i := by
      rw [← Finset.sum_range_reflect (fun i => i) m]
    rw [h2, Finset.sum_range_id]
  · intro p q h
    simp only [Prod.mk.injEq] at h
    have h1 : p.1 = q.1 := Sum.inl_injective (finSumFinEquiv.injective h.1)
    have h2 : p.2 = q.2 := Sum.inl_injective (finSumFinEquiv.injective h.2)
    exact Prod.ext h1 h2


/-- The main statement: the crossing number of the matching `i ↔ i + m` is
`m * (m - 1) / 2`. -/
private theorem crossNum_matchPerm (m : ℕ) :
    crossNum (PfM.matchPerm m) = m * (m - 1) / 2 := by
  rw [crossNum_eq_card]
  exact card_crossPairs_matchPerm m


/-! ### Crossings of the matching, and `pf(K_m)` -/

namespace PfM

open Finset

private lemma matchPerm_invol (m : ℕ) : ∀ i, matchPerm m (matchPerm m i) = i := by
  intro i
  rw [matchPerm_apply, matchPerm_apply]
  exact mt_involutive m i

private lemma matchPerm_ne (m : ℕ) (x : Fin (m + m)) : matchPerm m x ≠ x := by
  rw [matchPerm_apply]
  intro h
  by_cases hx : (x : ℕ) < m
  · rw [mt_left hx] at h
    have : ((⟨x + m, by omega⟩ : Fin (m + m)) : ℕ) = (x : ℕ) := congrArg Fin.val h
    simp only [Fin.val_mk] at this
    omega
  · rw [mt_right hx] at h
    have : ((⟨x - m, by omega⟩ : Fin (m + m)) : ℕ) = (x : ℕ) := congrArg Fin.val h
    simp only [Fin.val_mk] at this
    have : x < m + m := x.isLt
    omega

end PfM

namespace Det

open Finset

/-- The matching is a fixed-point-free involution. -/
private def matchFpf (m : ℕ) : FpfInvol (m + m) :=
  ⟨PfM.matchPerm m, PfM.matchPerm_invol m, PfM.matchPerm_ne m⟩

/-- The upper ends of the matching number `m`. -/
private lemma card_upper_matchPerm (m : ℕ) :
    (Finset.univ.filter (fun p : Fin (m + m) => p < PfM.matchPerm m p)).card = m := by
  rw [left_arcs, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Sum.inl_injective (finSumFinEquiv.injective h)

/-- `K m` is antisymmetric. -/
private lemma K_antisymmetric (m : ℕ) : IsAntisymmetric (m + m) (K m) := by
  have h := K_antisym m
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have hii : (K m) i i = -((K m) i i) := by
      have := congrFun (congrFun h i) i
      rw [Matrix.transpose_apply] at this
      exact this
    omega
  · have hji : (K m) j i = -((K m) i j) := by
      have := congrFun (congrFun h i) j
      rw [Matrix.transpose_apply] at this
      exact this
    linarith

/-- Entry values of `K m` on the `inl`/`inr` blocks. -/
private lemma K_entry (m : ℕ) (a b : Fin m) :
    K m (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) = (if a = b then (1 : ℤ) else 0) ∧
    K m (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl b)) = -(if a = b then (1 : ℤ) else 0) ∧
    K m (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) = 0 ∧
    K m (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) = 0 := by
  have hblk : K m = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) 1 (-1) 0) := rfl
  have h₁₂ : K m (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) = if a = b then 1 else 0 := by
    rw [hblk]
    simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    rw [Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
  have h₂₁ : K m (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl b)) =
      -(if a = b then 1 else 0) := by
    rw [hblk]
    simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    rw [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.one_apply]
  have h₁₁ : K m (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) = 0 := by
    rw [hblk]
    simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    rw [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
  have h₂₂ : K m (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) = 0 := by
    rw [hblk]
    simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    rw [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  exact ⟨h₁₂, h₂₁, h₁₁, h₂₂⟩

/-- Nonzero entries of `K m` pair an `inl` with the corresponding `inr`. -/
private lemma K_ne_zero {m : ℕ} {x y : Fin (m + m)} (h : K m x y ≠ 0) :
    (∃ a, x = finSumFinEquiv (Sum.inl a) ∧ y = finSumFinEquiv (Sum.inr a)) ∨
    (∃ a, x = finSumFinEquiv (Sum.inr a) ∧ y = finSumFinEquiv (Sum.inl a)) := by
  have hk := K_entry m
  have h₁₂ : ∀ a b, K m (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) = (if a = b then (1 : ℤ) else 0) :=
    fun a b => (hk a b).1
  have h₂₁ : ∀ a b, K m (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl b)) = -(if a = b then (1 : ℤ) else 0) :=
    fun a b => (hk a b).2.1
  have h₁₁ : ∀ a b, K m (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) = 0 :=
    fun a b => (hk a b).2.2.1
  have h₂₂ : ∀ a b, K m (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) = 0 :=
    fun a b => (hk a b).2.2.2
  have hx := finSumFinEquiv.surjective x
  have hy := finSumFinEquiv.surjective y
  obtain ⟨a | a, rfl⟩ := hx
  · obtain ⟨b | b, rfl⟩ := hy
    · exact absurd (h₁₁ a b) h
    · by_cases hab : a = b
      · exact Or.inl ⟨a, rfl, by rw [hab]⟩
      · rw [h₁₂, if_neg hab] at h
        exact absurd rfl h
  · obtain ⟨b | b, rfl⟩ := hy
    · by_cases hab : a = b
      · exact Or.inr ⟨a, rfl, by rw [hab]⟩
      · rw [h₂₁, if_neg hab] at h
        exact absurd h (by simp)
    · exact absurd (h₂₂ a b) h



/-- Lower ends of the matching are the `inr` block. -/
private lemma right_arcs (m : ℕ) :
    (Finset.univ.filter (fun i : Fin (m + m) => PfM.matchPerm m i < i)) =
      Finset.univ.image (fun i : Fin m => finSumFinEquiv (Sum.inr i)) := by
  ext x
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro hx
    rcases h : finSumFinEquiv.symm x with i | i
    · exfalso
      have hx' : x = finSumFinEquiv (Sum.inl i) := by rw [← h, Equiv.apply_symm_apply]
      rw [hx', PfM.matchPerm_apply, PfM.mt_inl, Fin.lt_def, PfM.finSumFinEquiv_inr_val,
        PfM.finSumFinEquiv_inl_val] at hx
      omega
    · refine ⟨i, ?_⟩
      rw [← h, Equiv.apply_symm_apply]
  · rintro ⟨i, rfl⟩
    rw [PfM.matchPerm_apply, PfM.mt_inr, Fin.lt_def, PfM.finSumFinEquiv_inl_val,
      PfM.finSumFinEquiv_inr_val]
    omega

/-- For the matching, the `FpfInvol` structure forces any `σ` agreeing with the
matching on all `inl` points to be the matching. -/
private lemma eq_matchFpf_of_inl {m : ℕ} (σ : FpfInvol (m + m))
    (h : ∀ i : Fin m, σ.1 (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inr i)) :
    σ = matchFpf m := by
  have hv : σ.1 = (matchFpf m).1 := by
    apply Equiv.ext
    intro x
    rcases hx : finSumFinEquiv.symm x with i | i
    · have hx' : x = finSumFinEquiv (Sum.inl i) := by rw [← hx, Equiv.apply_symm_apply]
      rw [hx', h i]
      show finSumFinEquiv (Sum.inr i) = PfM.matchPerm m (finSumFinEquiv (Sum.inl i))
      rw [PfM.matchPerm_apply, PfM.mt_inl]
    · have hx' : x = finSumFinEquiv (Sum.inr i) := by rw [← hx, Equiv.apply_symm_apply]
      rw [hx']
      have hinv := σ.2.1 (finSumFinEquiv (Sum.inl i))
      rw [h i] at hinv
      rw [hinv]
      show finSumFinEquiv (Sum.inl i) = PfM.matchPerm m (finSumFinEquiv (Sum.inr i))
      rw [PfM.matchPerm_apply, PfM.mt_inr]
  exact Subtype.ext hv


/-- The product of the entries of `K m` along the matching arcs is `1`. -/
private lemma prod_match_arcs (m : ℕ) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (m + m) => i < PfM.matchPerm m i),
      K m i (PfM.matchPerm m i)) = 1 := by
  rw [left_arcs]
  rw [Finset.prod_image (fun a _ b _ h => Sum.inl_injective (finSumFinEquiv.injective h))]
  refine Finset.prod_eq_one (fun i _ => ?_)
  rw [PfM.matchPerm_apply, PfM.mt_inl]
  have hk := K_entry m i i
  exact hk.1.trans (if_pos rfl)

/-- If the nonzero entries of an antisymmetric `A` lie on the arcs of a
fixed-point-free involution `σ`, then `pfPerm A` is the single term of `σ`. -/
private lemma pfPerm_eq_of_arc {N : ℕ} (σ : FpfInvol N) (A : Matrix (Fin N) (Fin N) ℤ)
    (hA : ∀ i j, i ≠ j → A i j ≠ 0 → j = σ.1 i) :
    pfPerm A = (-1 : ℤ) ^ crossNum σ.1 * ∏ i ∈ Finset.univ.filter (fun i => i < σ.1 i),
      A i (σ.1 i) := by
  rw [pfPerm, Fintype.sum_eq_single σ]
  · intro τ hτ
    have hne : ∃ x, τ.1 x ≠ σ.1 x := by
      by_contra h
      push_neg at h
      exact hτ (Subtype.ext (Equiv.ext h))
    obtain ⟨x, hx⟩ := hne
    have hxfix : τ.1 x ≠ x := τ.2.2 x
    set i := if x < τ.1 x then x else τ.1 x with hi
    have hi_lt : i < τ.1 i := by
      by_cases hc : x < τ.1 x
      · rw [hi, if_pos hc]
        exact hc
      · rw [hi, if_neg hc]
        have h2 : τ.1 (τ.1 x) = x := τ.2.1 x
        rw [h2]
        exact lt_of_le_of_ne (le_of_not_gt hc) hxfix
    have hi_ne : i ≠ τ.1 i := (τ.2.2 i).symm
    have hAzero : A i (τ.1 i) = 0 := by
      by_contra hAz
      have hthis := hA i (τ.1 i) hi_ne hAz
      by_cases hc : x < τ.1 x
      · rw [hi, if_pos hc] at hthis
        exact hx hthis
      · rw [hi, if_neg hc] at hthis
        have h2 : τ.1 (τ.1 x) = x := τ.2.1 x
        have h3 : σ.1 (τ.1 x) = x := by rw [← hthis, h2]
        exact hx (calc τ.1 x = σ.1 (σ.1 (τ.1 x)) := (σ.2.1 (τ.1 x)).symm
          _ = σ.1 x := by rw [h3])
    have hp : (∏ i ∈ Finset.univ.filter (fun i => i < τ.1 i), A i (τ.1 i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩) hAzero
    rw [hp, mul_zero]

/-- Nonzero entries of `K m` lie on the arcs of the matching. -/
private lemma K_arc {m : ℕ} {i j : Fin (m + m)} (h : K m i j ≠ 0) :
    j = PfM.matchPerm m i := by
  rcases K_ne_zero h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  · rw [PfM.matchPerm_apply, PfM.mt_inl]
  · rw [PfM.matchPerm_apply, PfM.mt_inr]

/-- `pfPerm (K m)` is the single surviving term of the matching involution. -/
private lemma pfPerm_K (m : ℕ) : pfPerm (K m) = (-1 : ℤ) ^ (m * (m - 1) / 2) := by
  have h := pfPerm_eq_of_arc (matchFpf m) (K m) (fun i j _ hij => K_arc hij)
  have hprod : (∏ i ∈ Finset.univ.filter (fun i => i < (matchFpf m).1 i),
      K m i ((matchFpf m).1 i)) = 1 := prod_match_arcs m
  have hcn : Det.crossNum (matchFpf m).1 = m * (m - 1) / 2 := crossNum_matchPerm m
  rw [h, hprod, mul_one, hcn]

/-- `pf(K m) = (-1)^{m(m-1)/2}`. -/
private lemma pfaffian_K (m : ℕ) : pfaffian (m + m) (K m) = (-1 : ℤ) ^ (m * (m - 1) / 2) := by
  rw [pfaffian_eq_pfPerm]
  exact pfPerm_K m


/-- Entries of `blockAntisymmetric m b` in the `inl`/`inr` blocks: the
`(inl i, inr j)` entry is `b i` if `i = j` and `0` otherwise.

The same matrix is the book's interleaved `2 × 2` block matrix read through
`interleave`, i.e. `S(diag b)` after interleaving, which is why the
`blockAntisymmetric` lemma below carries the sign `(-1)^{m(m-1)/2}`. -/
private lemma block_entry₁₂ (m : ℕ) (b : Fin m → ℤ) (i j : Fin m) :
    blockAntisymmetric m b (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) =
      if i = j then b i else 0 := by
  have hmain : (fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal b) (-Matrix.diagonal b) 0)
      (Sum.inl i) (Sum.inr j) = if i = j then b i else 0 := by
    rw [Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply]
  have h3 : blockAntisymmetric m b (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) =
      (fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal b) (-Matrix.diagonal b) 0)
        (Sum.inl i) (Sum.inr j) := by
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal b) (-Matrix.diagonal b) 0))
      (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = _
    simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [h3, hmain]

private lemma block_entry₂₁ (m : ℕ) (b : Fin m → ℤ) (i j : Fin m) :
    blockAntisymmetric m b (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) =
      -(if i = j then b i else 0) := by
  have hmain : (fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal b) (-Matrix.diagonal b) 0)
      (Sum.inr i) (Sum.inl j) = -(if i = j then b i else 0) := by
    rw [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.diagonal_apply]
  have h3 : blockAntisymmetric m b (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) =
      (fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal b) (-Matrix.diagonal b) 0)
        (Sum.inr i) (Sum.inl j) := by
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal b) (-Matrix.diagonal b) 0))
      (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = _
    simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [h3, hmain]

private lemma block_entry₁₁ (m : ℕ) (b : Fin m → ℤ) (i j : Fin m) :
    blockAntisymmetric m b (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = 0 := by
  show (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal b) (-Matrix.diagonal b) 0))
    (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = 0
  simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]

private lemma block_entry₂₂ (m : ℕ) (b : Fin m → ℤ) (i j : Fin m) :
    blockAntisymmetric m b (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) = 0 := by
  show (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal b) (-Matrix.diagonal b) 0))
    (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) = 0
  simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

/-- Nonzero entries of `blockAntisymmetric m b` pair an `inl` with the
corresponding `inr`. -/
private lemma block_ne_zero {m : ℕ} {b : Fin m → ℤ} {x y : Fin (m + m)}
    (h : blockAntisymmetric m b x y ≠ 0) :
    (∃ a, x = finSumFinEquiv (Sum.inl a) ∧ y = finSumFinEquiv (Sum.inr a)) ∨
    (∃ a, x = finSumFinEquiv (Sum.inr a) ∧ y = finSumFinEquiv (Sum.inl a)) := by
  have h₁₂ : ∀ a c, blockAntisymmetric m b (finSumFinEquiv (Sum.inl a))
      (finSumFinEquiv (Sum.inr c)) = (if a = c then b a else 0) := fun a c => block_entry₁₂ m b a c
  have h₂₁ : ∀ a c, blockAntisymmetric m b (finSumFinEquiv (Sum.inr a))
      (finSumFinEquiv (Sum.inl c)) = -(if a = c then b a else 0) := fun a c => block_entry₂₁ m b a c
  have h₁₁ : ∀ a c, blockAntisymmetric m b (finSumFinEquiv (Sum.inl a))
      (finSumFinEquiv (Sum.inl c)) = 0 := fun a c => block_entry₁₁ m b a c
  have h₂₂ : ∀ a c, blockAntisymmetric m b (finSumFinEquiv (Sum.inr a))
      (finSumFinEquiv (Sum.inr c)) = 0 := fun a c => block_entry₂₂ m b a c
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective x
  · obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective y
    · exact absurd (h₁₁ a c) h
    · by_cases hac : a = c
      · exact Or.inl ⟨a, rfl, by rw [hac]⟩
      · rw [h₁₂, if_neg hac] at h
        exact absurd rfl h
  · obtain ⟨c | c, rfl⟩ := finSumFinEquiv.surjective y
    · by_cases hac : a = c
      · exact Or.inr ⟨a, rfl, by rw [hac]⟩
      · rw [h₂₁, if_neg hac] at h
        exact absurd h (by simp)
    · exact absurd (h₂₂ a c) h

/-- Nonzero entries of `blockAntisymmetric m b` lie on the arcs of the
matching `i ↔ i + m`. -/
private lemma block_arc {m : ℕ} {b : Fin m → ℤ} {x y : Fin (m + m)}
    (h : blockAntisymmetric m b x y ≠ 0) : y = PfM.matchPerm m x := by
  rcases block_ne_zero h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  · rw [PfM.matchPerm_apply, PfM.mt_inl]
  · rw [PfM.matchPerm_apply, PfM.mt_inr]

/-- The product of the entries of `blockAntisymmetric m b` along the matching
arcs is `∏ b`. -/
private lemma prod_block_arcs (m : ℕ) (b : Fin m → ℤ) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (m + m) => i < PfM.matchPerm m i),
      blockAntisymmetric m b i (PfM.matchPerm m i)) = ∏ i : Fin m, b i := by
  rw [left_arcs]
  rw [Finset.prod_image (fun a _ c _ h => Sum.inl_injective (finSumFinEquiv.injective h))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [PfM.matchPerm_apply, PfM.mt_inl, block_entry₁₂, if_pos rfl]

/-- `pfPerm (blockAntisymmetric m b)` is the single surviving term of the
matching involution. -/
private lemma pfPerm_block (m : ℕ) (b : Fin m → ℤ) :
    pfPerm (blockAntisymmetric m b) = (-1 : ℤ) ^ (m * (m - 1) / 2) * ∏ i : Fin m, b i := by
  have h := pfPerm_eq_of_arc (matchFpf m) (blockAntisymmetric m b)
    (fun i j _ hij => block_arc hij)
  have hprod := prod_block_arcs m b
  have hcn : Det.crossNum (matchFpf m).1 = m * (m - 1) / 2 := crossNum_matchPerm m
  have hperm : (matchFpf m).1 = PfM.matchPerm m := rfl
  rw [hperm] at hcn
  rw [h, hperm, hprod, hcn]

/-- Block determinant: `det [[0, D], [-D, 0]] = (det D)^2`. -/
private lemma det_block_antisym (m : ℕ) (D : Matrix (Fin m) (Fin m) ℤ) :
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) D (-D) 0).det = D.det * D.det := by
  set X := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) D (-D) 0 with hX
  set U := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin m) ℤ)
    (1 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ) with hU
  set Y := Matrix.fromBlocks D D (-D) 0 with hY
  set Z := Matrix.fromBlocks D D (0 : Matrix (Fin m) (Fin m) ℤ) D with hZ
  have hUd : U.det = 1 := by
    rw [hU, Matrix.det_fromBlocks_zero₁₂ (A := (1 : Matrix (Fin m) (Fin m) ℤ))
      (C := (1 : Matrix (Fin m) (Fin m) ℤ)) (D := (1 : Matrix (Fin m) (Fin m) ℤ)),
      Matrix.det_one, one_mul]
  have h1 : X * U = Y := by
    rw [hX, hU, hY, Matrix.fromBlocks_multiply]
    simp
  have h2 : U * Y = Z := by
    rw [hU, hY, hZ, Matrix.fromBlocks_multiply]
    simp
  have e1 : X.det = (X * U).det := by
    rw [Matrix.det_mul, hUd, mul_one]
  have e2 : (X * U).det = Y.det := by rw [h1]
  have e3 : Y.det = (U * Y).det := by
    rw [Matrix.det_mul, hUd, one_mul]
  have e4 : (U * Y).det = Z.det := by rw [h2]
  rw [e1, e2, e3, e4, hZ, Matrix.det_fromBlocks_zero₂₁]

theorem pfaffian_blockAntisymmetric (m : ℕ) (b : Fin m → ℤ) :
    pfaffian (m + m) (blockAntisymmetric m b) = (-1 : ℤ) ^ (m * (m - 1) / 2) * ∏ i : Fin m, b i ∧
      det (m + m) (blockAntisymmetric m b) =
        (pfaffian (m + m) (blockAntisymmetric m b)) ^ 2 := by
  have hpf : pfaffian (m + m) (blockAntisymmetric m b) =
      (-1 : ℤ) ^ (m * (m - 1) / 2) * ∏ i : Fin m, b i := by
    rw [pfaffian_eq_pfPerm]
    exact pfPerm_block m b
  refine ⟨hpf, ?_⟩
  rw [hpf]
  have hdet : det (m + m) (blockAntisymmetric m b) = (∏ i : Fin m, b i) * (∏ i : Fin m, b i) := by
    change detRec (m + m) (blockAntisymmetric m b) = _
    rw [det_eq_mathlib]
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ)
        (Matrix.diagonal b) (-Matrix.diagonal b) 0)).det = _
    rw [Matrix.det_reindex_self]
    rw [det_block_antisym, Matrix.det_diagonal]
  have hs : ((-1 : ℤ) ^ (m * (m - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨_, by ring⟩
  have h2 : ((-1 : ℤ) ^ (m * (m - 1) / 2) * ∏ i : Fin m, b i) ^ 2 =
      (∏ i : Fin m, b i) * (∏ i : Fin m, b i) := by
    rw [pow_two, mul_mul_mul_comm, ← pow_two, hs, one_mul]
  rw [hdet, ← h2, ← hpf]



/-- The `2m`-square matrix with interleaved `2 × 2` blocks `[[0, b_i], [-b_i, 0]]`. -/
noncomputable def interleavedBlock (m : ℕ) (b : Fin m → ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ :=
  (blockAntisymmetric m b).submatrix ((PfCanon2.interleave m).symm.trans finSumFinEquiv)
    ((PfCanon2.interleave m).symm.trans finSumFinEquiv)

private lemma interleave_symm_even (m : ℕ) (k : Fin m) :
    (PfCanon2.interleave m).symm (⟨2 * (k : ℕ), by omega⟩ : Fin (m + m)) = Sum.inl k := by
  rw [Equiv.symm_apply_eq]
  rfl

private lemma interleave_apply_even (m : ℕ) (k : Fin m) :
    (PfCanon2.interleave m) (Sum.inl k) = ⟨2 * (k : ℕ), by omega⟩ := rfl

private lemma interleave_apply_odd (m : ℕ) (k : Fin m) :
    (PfCanon2.interleave m) (Sum.inr k) = ⟨2 * (k : ℕ) + 1, by omega⟩ := rfl

private lemma interleave_symm_odd (m : ℕ) (k : Fin m) :
    (PfCanon2.interleave m).symm (⟨2 * (k : ℕ) + 1, by omega⟩ : Fin (m + m)) = Sum.inr k := by
  rw [Equiv.symm_apply_eq]
  rfl

private lemma interleavedBlock_even_even (m : ℕ) (b : Fin m → ℤ) (i j : Fin m) :
    interleavedBlock m b ⟨2 * (i : ℕ), by omega⟩ ⟨2 * (j : ℕ), by omega⟩ = 0 := by
  have h : interleavedBlock m b ⟨2 * (i : ℕ), by omega⟩ ⟨2 * (j : ℕ), by omega⟩ =
      blockAntisymmetric m b (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) := by
    show blockAntisymmetric m b _ _ = _
    rw [Equiv.trans_apply, Equiv.trans_apply, interleave_symm_even, interleave_symm_even]
  rw [h]
  exact block_entry₁₁ m b i j

private lemma interleavedBlock_even_odd (m : ℕ) (b : Fin m → ℤ) (i j : Fin m) :
    interleavedBlock m b ⟨2 * (i : ℕ), by omega⟩ ⟨2 * (j : ℕ) + 1, by omega⟩ =
      if i = j then b i else 0 := by
  have h : interleavedBlock m b ⟨2 * (i : ℕ), by omega⟩ ⟨2 * (j : ℕ) + 1, by omega⟩ =
      blockAntisymmetric m b (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) := by
    show blockAntisymmetric m b _ _ = _
    rw [Equiv.trans_apply, Equiv.trans_apply, interleave_symm_even, interleave_symm_odd]
  rw [h]
  exact block_entry₁₂ m b i j

private lemma interleavedBlock_odd_even (m : ℕ) (b : Fin m → ℤ) (i j : Fin m) :
    interleavedBlock m b ⟨2 * (i : ℕ) + 1, by omega⟩ ⟨2 * (j : ℕ), by omega⟩ =
      -(if i = j then b i else 0) := by
  have h : interleavedBlock m b ⟨2 * (i : ℕ) + 1, by omega⟩ ⟨2 * (j : ℕ), by omega⟩ =
      blockAntisymmetric m b (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) := by
    show blockAntisymmetric m b _ _ = _
    rw [Equiv.trans_apply, Equiv.trans_apply, interleave_symm_odd, interleave_symm_even]
  rw [h]
  exact block_entry₂₁ m b i j

private lemma interleavedBlock_odd_odd (m : ℕ) (b : Fin m → ℤ) (i j : Fin m) :
    interleavedBlock m b ⟨2 * (i : ℕ) + 1, by omega⟩ ⟨2 * (j : ℕ) + 1, by omega⟩ = 0 := by
  have h : interleavedBlock m b ⟨2 * (i : ℕ) + 1, by omega⟩ ⟨2 * (j : ℕ) + 1, by omega⟩ =
      blockAntisymmetric m b (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) := by
    show blockAntisymmetric m b _ _ = _
    rw [Equiv.trans_apply, Equiv.trans_apply, interleave_symm_odd, interleave_symm_odd]
  rw [h]
  exact block_entry₂₂ m b i j
/-- Every index of `Fin (m + m)` is `2k` or `2k + 1`. -/
private lemma split_two (m : ℕ) (x : Fin (m + m)) :
    ∃ k : Fin m, (x : ℕ) = 2 * (k : ℕ) ∨ (x : ℕ) = 2 * (k : ℕ) + 1 := by
  have hx := x.isLt
  rcases Nat.even_or_odd (x : ℕ) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht' : t < m := by omega
    refine ⟨⟨t, ht'⟩, Or.inl ?_⟩
    show (x : ℕ) = 2 * t
    omega
  · have ht' : t < m := by omega
    refine ⟨⟨t, ht'⟩, Or.inr ?_⟩
    show (x : ℕ) = 2 * t + 1
    omega

/-- The interleaved block matrix is antisymmetric. -/
private lemma interleavedBlock_antisym (m : ℕ) (b : Fin m → ℤ) :
    IsAntisymmetric (m + m) (interleavedBlock m b) := by
  constructor
  · intro x
    obtain ⟨k, hk⟩ := split_two m x
    rcases hk with hk | hk
    · rw [show x = ⟨2 * (k : ℕ), by omega⟩ from Fin.ext hk]
      rw [interleavedBlock_even_even]
    · rw [show x = ⟨2 * (k : ℕ) + 1, by omega⟩ from Fin.ext hk]
      rw [interleavedBlock_odd_odd]
  · intro x y
    obtain ⟨k, hk⟩ := split_two m x
    obtain ⟨l, hl⟩ := split_two m y
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · rw [show x = ⟨2 * (k : ℕ), by omega⟩ from Fin.ext hk,
        show y = ⟨2 * (l : ℕ), by omega⟩ from Fin.ext hl,
        interleavedBlock_even_even, interleavedBlock_even_even]
      ring
    · rw [show x = ⟨2 * (k : ℕ), by omega⟩ from Fin.ext hk,
        show y = ⟨2 * (l : ℕ) + 1, by omega⟩ from Fin.ext hl,
        interleavedBlock_even_odd, interleavedBlock_odd_even]
      by_cases hkl : k = l
      · subst hkl; simp
      · rw [if_neg hkl, if_neg (Ne.symm hkl)]; ring
    · rw [show x = ⟨2 * (k : ℕ) + 1, by omega⟩ from Fin.ext hk,
        show y = ⟨2 * (l : ℕ), by omega⟩ from Fin.ext hl,
        interleavedBlock_odd_even, interleavedBlock_even_odd]
      by_cases hkl : k = l
      · subst hkl; simp
      · rw [if_neg hkl, if_neg (Ne.symm hkl)]; ring
    · rw [show x = ⟨2 * (k : ℕ) + 1, by omega⟩ from Fin.ext hk,
        show y = ⟨2 * (l : ℕ) + 1, by omega⟩ from Fin.ext hl,
        interleavedBlock_odd_odd, interleavedBlock_odd_odd]
      ring
/-- The pairing `2k ↔ 2k+1` of `Fin (m + m)`. -/
private def pairFun (m : ℕ) (x : Fin (m + m)) : Fin (m + m) :=
  if h : (x : ℕ) % 2 = 0 then ⟨(x : ℕ) + 1, by have hx := x.isLt; omega⟩
  else ⟨(x : ℕ) - 1, by have hx := x.isLt; omega⟩

private lemma pairFun_even {m : ℕ} {x : Fin (m + m)} (h : (x : ℕ) % 2 = 0) :
    pairFun m x = ⟨(x : ℕ) + 1, by have hx := x.isLt; omega⟩ := by
  unfold pairFun
  rw [dif_pos h]

private lemma pairFun_odd {m : ℕ} {x : Fin (m + m)} (h : ¬ (x : ℕ) % 2 = 0) :
    pairFun m x = ⟨(x : ℕ) - 1, by have hx := x.isLt; omega⟩ := by
  unfold pairFun
  rw [dif_neg h]

private lemma pairFun_invol (m : ℕ) : Function.Involutive (pairFun m) := by
  intro x
  rcases Nat.even_or_odd (x : ℕ) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hx : (x : ℕ) % 2 = 0 := by omega
    rw [pairFun_even hx]
    have : ¬ ((⟨(x : ℕ) + 1, by have hx := x.isLt; omega⟩ : Fin (m + m)) : ℕ) % 2 = 0 := by
      show ((x : ℕ) + 1) % 2 ≠ 0
      omega
    rw [pairFun_odd this]
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  · have hx : ¬ (x : ℕ) % 2 = 0 := by omega
    rw [pairFun_odd hx]
    have : ((⟨(x : ℕ) - 1, by have hx := x.isLt; omega⟩ : Fin (m + m)) : ℕ) % 2 = 0 := by
      show ((x : ℕ) - 1) % 2 = 0
      omega
    rw [pairFun_even this]
    apply Fin.ext
    simp only [Fin.val_mk]
    omega

private lemma pairFun_ne (m : ℕ) (x : Fin (m + m)) : pairFun m x ≠ x := by
  intro h
  rcases Nat.even_or_odd (x : ℕ) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hx : (x : ℕ) % 2 = 0 := by omega
    rw [pairFun_even hx] at h
    have := congrArg Fin.val h
    simp only [Fin.val_mk] at this
    omega
  · have hx : ¬ (x : ℕ) % 2 = 0 := by omega
    rw [pairFun_odd hx] at h
    have := congrArg Fin.val h
    simp only [Fin.val_mk] at this
    omega

private def pairFpf (m : ℕ) : FpfInvol (m + m) :=
  ⟨Function.Involutive.toPerm _ (pairFun_invol m), by
    intro i; show Function.Involutive.toPerm _ _ (Function.Involutive.toPerm _ _ i) = i
    exact pairFun_invol m i, pairFun_ne m⟩

private lemma pairFpf_apply (m : ℕ) (x : Fin (m + m)) : (pairFpf m).1 x = pairFun m x := rfl

private lemma pairFun_crossPairs (m : ℕ) : crossPairs (pairFpf m).1 = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  rw [mem_crossPairs_iff] at hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  rw [pairFpf_apply] at h4
  rcases Nat.even_or_odd (p.1 : ℕ) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hx : (p.1 : ℕ) % 2 = 0 := by omega
    rw [pairFun_even hx] at h4
    have := h4
    have h4' : (p.2 : ℕ) < (p.1 : ℕ) + 1 := h4
    omega
  · have hx : ¬ (p.1 : ℕ) % 2 = 0 := by omega
    rw [pairFun_odd hx] at h4
    have h4' : (p.2 : ℕ) < (p.1 : ℕ) - 1 := h4
    omega

private lemma pairFun_crossNum (m : ℕ) : Det.crossNum (pairFpf m).1 = 0 := by
  rw [crossNum_eq_card, pairFun_crossPairs]
  simp

private lemma pairFun_arcs (m : ℕ) :
    Finset.univ.filter (fun i : Fin (m + m) => i < (pairFpf m).1 i) =
      Finset.univ.image (fun k : Fin m => (⟨2 * (k : ℕ), by omega⟩ : Fin (m + m))) := by
  ext x
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    rw [pairFpf_apply] at h
    rcases Nat.even_or_odd (x : ℕ) with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨⟨t, by omega⟩, ?_⟩
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    · exfalso
      have hx : ¬ (x : ℕ) % 2 = 0 := by omega
      rw [pairFun_odd hx] at h
      have := h
      have : (x : ℕ) < (x : ℕ) - 1 := h
      omega
  · rintro ⟨k, rfl⟩
    show (⟨2 * (k : ℕ), by omega⟩ : Fin (m + m)) < (pairFpf m).1 _
    rw [pairFpf_apply]
    have hx : ((⟨2 * (k : ℕ), by omega⟩ : Fin (m + m)) : ℕ) % 2 = 0 := by
      show (2 * (k : ℕ)) % 2 = 0
      omega
    rw [pairFun_even hx]
    show 2 * (k : ℕ) < 2 * (k : ℕ) + 1
    omega

private lemma pairFun_prod (m : ℕ) (b : Fin m → ℤ) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (m + m) => i < (pairFpf m).1 i),
      interleavedBlock m b i ((pairFpf m).1 i)) = ∏ k : Fin m, b k := by
  rw [pairFun_arcs]
  rw [Finset.prod_image (fun a _ c _ h => by
    have := congrArg Fin.val h
    simp only [Fin.val_mk] at this
    exact Fin.ext (by omega))]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  show interleavedBlock m b ⟨2 * (k : ℕ), by omega⟩ ((pairFpf m).1 ⟨2 * (k : ℕ), by omega⟩) = b k
  rw [pairFpf_apply]
  have hx : ((⟨2 * (k : ℕ), by omega⟩ : Fin (m + m)) : ℕ) % 2 = 0 := by
    show (2 * (k : ℕ)) % 2 = 0
    omega
  rw [pairFun_even hx]
  show interleavedBlock m b ⟨2 * (k : ℕ), by omega⟩ ⟨2 * (k : ℕ) + 1, by omega⟩ = b k
  rw [interleavedBlock_even_odd, if_pos rfl]

private lemma pfPerm_interleavedBlock (m : ℕ) (b : Fin m → ℤ) :
    pfPerm (interleavedBlock m b) = ∏ k : Fin m, b k := by
  have h := pfPerm_eq_of_arc (pairFpf m) (interleavedBlock m b) (fun i j _ hne => ?_)
  · rw [h, pairFun_prod, pairFun_crossNum]
    simp
  · -- nonzero entries lie on the arcs
    obtain ⟨a, ha⟩ : ∃ a : Fin m,
        (i : ℕ) = 2 * (a : ℕ) ∨ (i : ℕ) = 2 * (a : ℕ) + 1 := split_two m i
    obtain ⟨c, hc⟩ : ∃ c : Fin m,
        (j : ℕ) = 2 * (c : ℕ) ∨ (j : ℕ) = 2 * (c : ℕ) + 1 := split_two m j
    rcases ha with ha | ha <;> rcases hc with hc | hc
    · rw [show i = ⟨2 * (a : ℕ), by omega⟩ from Fin.ext ha,
        show j = ⟨2 * (c : ℕ), by omega⟩ from Fin.ext hc,
        interleavedBlock_even_even] at hne
      exact absurd rfl hne
    · rw [show i = ⟨2 * (a : ℕ), by omega⟩ from Fin.ext ha,
        show j = ⟨2 * (c : ℕ) + 1, by omega⟩ from Fin.ext hc,
        interleavedBlock_even_odd] at hne
      have hac : a = c := by
        by_contra h
        rw [if_neg h] at hne
        exact hne rfl
      subst hac
      apply Fin.ext
      show (j : ℕ) = ((pairFpf m).1 i : ℕ)
      rw [pairFpf_apply]
      rw [show i = ⟨2 * (a : ℕ), by omega⟩ from Fin.ext ha]
      have hi : ((⟨2 * (a : ℕ), by omega⟩ : Fin (m + m)) : ℕ) % 2 = 0 := by
        show (2 * (a : ℕ)) % 2 = 0
        omega
      rw [pairFun_even hi]
      show (j : ℕ) = 2 * (a : ℕ) + 1
      omega
    · rw [show i = ⟨2 * (a : ℕ) + 1, by omega⟩ from Fin.ext ha,
        show j = ⟨2 * (c : ℕ), by omega⟩ from Fin.ext hc,
        interleavedBlock_odd_even] at hne
      have hac : a = c := by
        by_contra h
        rw [if_neg h] at hne
        exact hne rfl
      subst hac
      apply Fin.ext
      show (j : ℕ) = ((pairFpf m).1 i : ℕ)
      rw [pairFpf_apply]
      rw [show i = ⟨2 * (a : ℕ) + 1, by omega⟩ from Fin.ext ha]
      have hi : ¬ ((⟨2 * (a : ℕ) + 1, by omega⟩ : Fin (m + m)) : ℕ) % 2 = 0 := by
        show (2 * (a : ℕ) + 1) % 2 ≠ 0
        omega
      rw [pairFun_odd hi]
      show (j : ℕ) = (2 * (a : ℕ) + 1) - 1
      omega
    · rw [show i = ⟨2 * (a : ℕ) + 1, by omega⟩ from Fin.ext ha,
        show j = ⟨2 * (c : ℕ) + 1, by omega⟩ from Fin.ext hc,
        interleavedBlock_odd_odd] at hne
      exact absurd rfl hne

/-- `pf` of the interleaved block matrix is `b_1 ⋯ b_m`. -/
private lemma pfaffian_interleavedBlock (m : ℕ) (b : Fin m → ℤ) :
    pfaffian (m + m) (interleavedBlock m b) = ∏ k : Fin m, b k := by
  rw [pfaffian_eq_pfPerm]
  exact pfPerm_interleavedBlock m b

/-- The determinant of the interleaved block matrix is `(b_1 ⋯ b_m)^2`. -/
private lemma det_interleavedBlock (m : ℕ) (b : Fin m → ℤ) :
    det (m + m) (interleavedBlock m b) = (∏ k : Fin m, b k) * (∏ k : Fin m, b k) := by
  change detRec (m + m) (interleavedBlock m b) = _
  rw [det_eq_mathlib]
  have h : interleavedBlock m b =
      (blockAntisymmetric m b).submatrix ((PfCanon2.interleave m).symm.trans finSumFinEquiv)
        ((PfCanon2.interleave m).symm.trans finSumFinEquiv) := rfl
  rw [h, Matrix.det_submatrix_equiv_self]
  have h2 : blockAntisymmetric m b = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ)
        (Matrix.diagonal b) (-Matrix.diagonal b) 0) := rfl
  rw [h2, Matrix.det_reindex_self, det_block_antisym, Matrix.det_diagonal]

/-- 24. Example: pfaffian and determinant of the interleaved block matrix. -/
theorem pfaffian_interleavedBlock_pair (m : ℕ) (b : Fin m → ℤ) :
    pfaffian (m + m) (interleavedBlock m b) = ∏ k : Fin m, b k ∧
      det (m + m) (interleavedBlock m b) =
        (pfaffian (m + m) (interleavedBlock m b)) ^ 2 := by
  refine ⟨pfaffian_interleavedBlock m b, ?_⟩
  rw [pfaffian_interleavedBlock, det_interleavedBlock, pow_two]
private lemma finSum_val_inl {a b : ℕ} (i : Fin a) :
    ((finSumFinEquiv (Sum.inl i) : Fin (a + b)) : ℕ) = (i : ℕ) := rfl


private lemma finSum_val_inr {a b : ℕ} (i : Fin b) :
    ((finSumFinEquiv (Sum.inr i) : Fin (a + b)) : ℕ) = a + (i : ℕ) := rfl


private lemma permCongr_sumCongr_inl {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
    (i : Fin a) :
    (finSumFinEquiv.permCongr (σ.sumCongr τ)) (finSumFinEquiv (Sum.inl i)) =
      finSumFinEquiv (Sum.inl (σ i)) := by
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]


private lemma permCongr_sumCongr_inr {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
    (i : Fin b) :
    (finSumFinEquiv.permCongr (σ.sumCongr τ)) (finSumFinEquiv (Sum.inr i)) =
      finSumFinEquiv (Sum.inr (τ i)) := by
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr]


private lemma inl_lt_inl {a b : ℕ} {x y : Fin a} :
    ((finSumFinEquiv (Sum.inl x) : Fin (a + b))) < finSumFinEquiv (Sum.inl y) ↔ x < y := by
  rw [Fin.lt_def, Fin.lt_def, finSum_val_inl, finSum_val_inl]


private lemma inr_lt_inr {a b : ℕ} {x y : Fin b} :
    ((finSumFinEquiv (Sum.inr x) : Fin (a + b))) < finSumFinEquiv (Sum.inr y) ↔ x < y := by
  rw [Fin.lt_def, Fin.lt_def, finSum_val_inr, finSum_val_inr]
  omega


private lemma inl_lt_inr {a b : ℕ} (x : Fin a) (y : Fin b) :
    ((finSumFinEquiv (Sum.inl x) : Fin (a + b))) < finSumFinEquiv (Sum.inr y) := by
  rw [Fin.lt_def, finSum_val_inl, finSum_val_inr]
  have := x.isLt
  omega


private lemma not_inr_lt_inl {a b : ℕ} (x : Fin b) (y : Fin a) :
    ¬ ((finSumFinEquiv (Sum.inr x) : Fin (a + b))) < finSumFinEquiv (Sum.inl y) := by
  rw [Fin.lt_def, finSum_val_inl, finSum_val_inr]
  have := y.isLt
  omega


private lemma not_inl_eq_inr {a b : ℕ} (x : Fin a) (y : Fin b) :
    ((finSumFinEquiv (Sum.inl x) : Fin (a + b))) ≠ finSumFinEquiv (Sum.inr y) :=
  ne_of_lt (inl_lt_inr x y)


private lemma not_inr_eq_inl {a b : ℕ} (x : Fin b) (y : Fin a) :
    ((finSumFinEquiv (Sum.inr x) : Fin (a + b))) ≠ finSumFinEquiv (Sum.inl y) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finSum_val_inl, finSum_val_inr] at hv
  have := y.isLt
  omega


private lemma crossPairs_sumCongr {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    crossPairs (finSumFinEquiv.permCongr (σ.sumCongr τ)) =
      (crossPairs σ).map ((Fin.castAddEmb b).prodMap (Fin.castAddEmb b)) ∪
      (crossPairs τ).map ((Fin.natAddEmb a).prodMap (Fin.natAddEmb a)) := by
  ext ⟨x, y⟩
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective x
  · obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective y
    · -- inl, inl
      have hmem := mem_crossPairs_iff (σ := σ) (p := (i, j))
      rw [mem_crossPairs_iff, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      rw [permCongr_sumCongr_inl, permCongr_sumCongr_inl]
      constructor
      · intro h
        rw [inl_lt_inl] at h
        exact Or.inl ⟨(i, j), hmem.mpr h, rfl⟩
      · rintro (⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩)
        · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hq'
          obtain rfl : q.1 = i := Sum.inl_injective (finSumFinEquiv.injective h1)
          obtain rfl : q.2 = j := Sum.inl_injective (finSumFinEquiv.injective h2)
          rw [inl_lt_inl]
          exact hmem.mp hq
        · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hq'
          exact absurd h1 (by simpa using not_inr_eq_inl q.1 i)
    · -- inl, inr
      rw [mem_crossPairs_iff, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      rw [permCongr_sumCongr_inl, permCongr_sumCongr_inr]
      constructor
      · intro h
        have h44 : ((finSumFinEquiv (Sum.inr j) : Fin (a + b))) <
            ((finSumFinEquiv (Sum.inl (σ i)) : Fin (a + b))) := h.2.2.2.1
        exact absurd h44 (not_inr_lt_inl j (σ i))
      · rintro (⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩)
        · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hq'
          exact absurd h2 (by simpa using not_inl_eq_inr q.2 j)
        · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hq'
          exact absurd h1 (by simpa using not_inr_eq_inl q.1 i)
  · obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective y
    · -- inr, inl
      rw [mem_crossPairs_iff, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      rw [permCongr_sumCongr_inr, permCongr_sumCongr_inl]
      constructor
      · intro h
        have h31 : ((finSumFinEquiv (Sum.inr i) : Fin (a + b))) <
            ((finSumFinEquiv (Sum.inl j) : Fin (a + b))) := h.2.2.1
        exact absurd h31 (not_inr_lt_inl i j)
      · rintro (⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩)
        · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hq'
          exact absurd h1 (by simpa using not_inl_eq_inr q.1 i)
        · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hq'
          exact absurd h2 (by simpa using not_inr_eq_inl q.2 j)
    · -- inr, inr
      have hmem := mem_crossPairs_iff (σ := τ) (p := (i, j))
      rw [mem_crossPairs_iff, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      rw [permCongr_sumCongr_inr, permCongr_sumCongr_inr]
      constructor
      · intro h
        have h1 := h.1
        have h2 := h.2.1
        have h3 := h.2.2.1
        have h4 := h.2.2.2.1
        have h5 := h.2.2.2.2
        rw [inr_lt_inr] at h1 h2 h3 h4 h5
        exact Or.inr ⟨(i, j), hmem.mpr ⟨h1, h2, h3, h4, h5⟩, rfl⟩
      · rintro (⟨q, hq, hq'⟩ | ⟨q, hq, hq'⟩)
        · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hq'
          exact absurd h1 (by simpa using not_inl_eq_inr q.1 i)
        · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hq'
          obtain rfl : q.1 = i := Sum.inr_injective (finSumFinEquiv.injective h1)
          obtain rfl : q.2 = j := Sum.inr_injective (finSumFinEquiv.injective h2)
          have hh := hmem.mp hq
          simp only [inr_lt_inr] at hh ⊢
          exact hh


private lemma crossNum_sumCongr {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    crossNum (finSumFinEquiv.permCongr (σ.sumCongr τ)) = crossNum σ + crossNum τ := by
  rw [crossNum_eq_card, crossNum_eq_card, crossNum_eq_card, crossPairs_sumCongr]
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_map]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_map] at hp1 hp2
    obtain ⟨q1, -, hq1⟩ := hp1
    obtain ⟨q2, -, hq2⟩ := hp2
    have h : ((Fin.castAddEmb b).prodMap (Fin.castAddEmb b)) q1 =
        ((Fin.natAddEmb a).prodMap (Fin.natAddEmb a)) q2 := hq1.trans hq2.symm
    exact not_inl_eq_inr q1.1 q2.1 (congrArg Prod.fst h)


/-- Build a matching on `Fin (n+t)` from matchings on the two blocks. -/

private noncomputable def mk {n t : ℕ} (p : FpfInvol n × FpfInvol t) : FpfInvol (n + t) :=
  ⟨finSumFinEquiv.permCongr (p.1.1.sumCongr p.2.1),
    ⟨fun i => by
      have hM : ∀ z : Fin n ⊕ Fin t, (p.1.1.sumCongr p.2.1)
          ((p.1.1.sumCongr p.2.1) z) = z := by
        intro z
        rw [Equiv.Perm.sumCongr_apply, Equiv.Perm.sumCongr_apply]
        rcases z with x | y
        · rw [Sum.map_inl, Sum.map_inl, p.1.2.1 x]
        · rw [Sum.map_inr, Sum.map_inr, p.2.2.1 y]
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply]
      rw [show finSumFinEquiv.symm (finSumFinEquiv ((p.1.1.sumCongr p.2.1)
        (finSumFinEquiv.symm i))) = (p.1.1.sumCongr p.2.1) (finSumFinEquiv.symm i) from
        Equiv.symm_apply_apply _ _]
      rw [hM, Equiv.apply_symm_apply],
    fun i => by
      intro h
      rw [Equiv.permCongr_apply] at h
      have h2 : (p.1.1.sumCongr p.2.1) (finSumFinEquiv.symm i) = finSumFinEquiv.symm i :=
        finSumFinEquiv.injective (by rw [h]; exact (Equiv.apply_symm_apply _ _).symm)
      rcases hz : finSumFinEquiv.symm i with x | y
      · rw [hz, Equiv.Perm.sumCongr_apply, Sum.map_inl] at h2
        exact p.1.2.2 x (Sum.inl_injective h2)
      · rw [hz, Equiv.Perm.sumCongr_apply, Sum.map_inr] at h2
        exact p.2.2.2 y (Sum.inr_injective h2)⟩⟩


private lemma mk_apply_inl {n t : ℕ} (p : FpfInvol n × FpfInvol t) (i : Fin n) :
    (mk p).1 (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p.1.1 i)) :=
  permCongr_sumCongr_inl p.1.1 p.2.1 i


private lemma mk_apply_inr {n t : ℕ} (p : FpfInvol n × FpfInvol t) (i : Fin t) :
    (mk p).1 (finSumFinEquiv (Sum.inr i)) = finSumFinEquiv (Sum.inr (p.2.1 i)) :=
  permCongr_sumCongr_inr p.1.1 p.2.1 i


private lemma mk_injective {n t : ℕ} : Function.Injective (mk (n := n) (t := t)) := by
  intro p q h
  have h' : finSumFinEquiv.permCongr (p.1.1.sumCongr p.2.1) =
      finSumFinEquiv.permCongr (q.1.1.sumCongr q.2.1) := congrArg Subtype.val h
  have h1 : p.1.1.sumCongr p.2.1 = q.1.1.sumCongr q.2.1 :=
    finSumFinEquiv.permCongr.injective h'
  have h2 : (p.1.1, p.2.1) = (q.1.1, q.2.1) := Equiv.Perm.sumCongrHom_injective h1
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h2)) (Subtype.ext (congrArg Prod.snd h2))


private lemma exists_mk_of_preserving {n t : ℕ} (σ : FpfInvol (n + t))
    (h : ∀ i : Fin n, (finSumFinEquiv.symm (σ.1 (finSumFinEquiv (Sum.inl i)))).isLeft) :
    ∃ p, mk p = σ := by
  have hinl : ∀ i : Fin n, ∃ y : Fin n, σ.1 (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl y) := by
    intro i
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp (h i)
    have hy' : finSumFinEquiv.symm (σ.1 (finSumFinEquiv (Sum.inl i))) = Sum.inl y := hy
    exact ⟨y, by rw [← Equiv.apply_symm_apply finSumFinEquiv (σ.1 (finSumFinEquiv (Sum.inl i))), hy']⟩
  choose f hf using hinl
  have hinr : ∀ i : Fin t, ∃ y : Fin t, σ.1 (finSumFinEquiv (Sum.inr i)) = finSumFinEquiv (Sum.inr y) := by
    intro i
    obtain ⟨w, hw⟩ : ∃ w : Fin n ⊕ Fin t, (finSumFinEquiv (m := n) (n := t)) w =
      σ.1 (finSumFinEquiv (m := n) (n := t) (Sum.inr i)) :=
      finSumFinEquiv.surjective (σ.1 (finSumFinEquiv (m := n) (n := t) (Sum.inr i)))
    rcases w with y | y
    · exfalso
      have hinv := σ.2.1 (finSumFinEquiv (m := n) (n := t) (Sum.inr i))
      rw [← hw] at hinv
      have h2 := h y
      have h2' : ((finSumFinEquiv (m := n) (n := t)).symm
          (finSumFinEquiv (m := n) (n := t) (Sum.inr i))).isLeft = true := by
        rw [← hinv]
        exact h2
      rw [Equiv.symm_apply_apply] at h2'
      exact absurd h2' (by simp)
    · exact ⟨y, by rw [← hw]⟩
  choose g hg using hinr
  have hf_invol : ∀ i, f (f i) = i := by
    intro i
    have h1 : σ.1 (σ.1 (finSumFinEquiv (Sum.inl i))) = finSumFinEquiv (Sum.inl i) := σ.2.1 _
    rw [hf, hf] at h1
    exact Sum.inl_injective (finSumFinEquiv.injective h1)
  have hf_ne : ∀ i, f i ≠ i := by
    intro i hii
    exact σ.2.2 (finSumFinEquiv (Sum.inl i)) (by rw [hf, hii])
  have hg_invol : ∀ i, g (g i) = i := by
    intro i
    have h1 : σ.1 (σ.1 (finSumFinEquiv (Sum.inr i))) = finSumFinEquiv (Sum.inr i) := σ.2.1 _
    rw [hg, hg] at h1
    exact Sum.inr_injective (finSumFinEquiv.injective h1)
  have hg_ne : ∀ i, g i ≠ i := by
    intro i hii
    exact σ.2.2 (finSumFinEquiv (Sum.inr i)) (by rw [hg, hii])
  refine ⟨(⟨⟨f, f, hf_invol, hf_invol⟩, hf_invol, hf_ne⟩,
    ⟨⟨g, g, hg_invol, hg_invol⟩, hg_invol, hg_ne⟩), ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective x
  rcases w with i | i
  · show (finSumFinEquiv.permCongr ((⟨f, f, hf_invol, hf_invol⟩ : Equiv.Perm (Fin n)).sumCongr
      ⟨g, g, hg_invol, hg_invol⟩)) (finSumFinEquiv (Sum.inl i)) = σ.1 (finSumFinEquiv (Sum.inl i))
    rw [permCongr_sumCongr_inl]
    exact (hf i).symm
  · show (finSumFinEquiv.permCongr ((⟨f, f, hf_invol, hf_invol⟩ : Equiv.Perm (Fin n)).sumCongr
      ⟨g, g, hg_invol, hg_invol⟩)) (finSumFinEquiv (Sum.inr i)) = σ.1 (finSumFinEquiv (Sum.inr i))
    rw [permCongr_sumCongr_inr]
    exact (hg i).symm

/-- The `inl` block of a matching is preserved iff the matching is `mk p`. -/

private lemma blockPreserving_iff {n t : ℕ} (σ : FpfInvol (n + t)) :
    (∀ i : Fin n, (finSumFinEquiv.symm (σ.1 (finSumFinEquiv (Sum.inl i)))).isLeft) ↔
      ∃ p, mk p = σ :=
  ⟨fun h => exists_mk_of_preserving σ h, by
    rintro ⟨p, rfl⟩ i
    have h : ((mk p).1 (finSumFinEquiv (Sum.inl i))) = finSumFinEquiv (Sum.inl ((p.1.1) i)) :=
      mk_apply_inl p i
    rw [h]
    have h2 := Equiv.symm_apply_apply (finSumFinEquiv (m := n) (n := t)) (Sum.inl ((p.1.1) i))
    rw [h2]
    exact Sum.isLeft_inl⟩

/-- If `σ` pairs some `inl` with an `inr`, the arc product vanishes. -/

private lemma prod_eq_zero_of_not_preserving {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin t) (Fin t) ℤ) (σ : FpfInvol (n + t))
    (h : ¬ ∀ i : Fin n, (finSumFinEquiv.symm (σ.1 (finSumFinEquiv (Sum.inl i)))).isLeft) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (n + t) => i < σ.1 i),
      blockDiagonalSum A D i (σ.1 i)) = 0 := by
  have e12 : ∀ a : Fin n, ∀ c : Fin t,
      blockDiagonalSum A D (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr c)) = 0 := by
    intro a c
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D))
      (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr c)) = 0
    simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  have e21 : ∀ a : Fin n, ∀ c : Fin t,
      blockDiagonalSum A D (finSumFinEquiv (Sum.inr c)) (finSumFinEquiv (Sum.inl a)) = 0 := by
    intro a c
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D))
      (finSumFinEquiv (Sum.inr c)) (finSumFinEquiv (Sum.inl a)) = 0
    simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  push_neg at h
  obtain ⟨i, hi⟩ := h
  rcases hz : finSumFinEquiv.symm (σ.1 (finSumFinEquiv (Sum.inl i))) with y | y
  · rw [hz] at hi
    exact absurd rfl hi
  · set a := finSumFinEquiv (Sum.inl i) with ha
    set b := finSumFinEquiv (Sum.inr y) with hb
    have hab : σ.1 a = b := by
      nth_rewrite 1 [← Equiv.apply_symm_apply finSumFinEquiv (σ.1 (finSumFinEquiv (Sum.inl i)))]
      rw [hb, ← ha, hz]
    have hne : a ≠ b := by
      rw [ha, hb]
      intro h'
      have hv : ((Fin.castAdd t i : Fin (n + t)) : ℕ) = ((Fin.natAdd n y : Fin (n + t)) : ℕ) :=
        congrArg Fin.val h'
      simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hv
      have := i.isLt
      omega
    have hentry : blockDiagonalSum A D a b = 0 ∧ blockDiagonalSum A D b a = 0 := by
      rw [ha, hb]
      exact ⟨e12 i y, e21 i y⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hab]; exact hlt⟩)
        (by rw [hab]; exact hentry.1)
    · have hmem : b ∈ Finset.univ.filter (fun i : Fin (n + t) => i < σ.1 i) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [show σ.1 b = a from by rw [← hab, σ.2.1 a]]
        exact hlt
      have hz0 : blockDiagonalSum A D b (σ.1 b) = 0 := by
        rw [show σ.1 b = a from by rw [← hab, σ.2.1 a]]
        exact hentry.2
      exact Finset.prod_eq_zero hmem hz0


/-- The block-preserving matchings are the matchings built from the two blocks. -/
private abbrev PresFpf (n t : ℕ) :=
  {σ : FpfInvol (n + t) // (∀ i : Fin n,
    (finSumFinEquiv.symm (σ.1 (finSumFinEquiv (Sum.inl i)))).isLeft)}

private noncomputable def blockEquiv {n t : ℕ} :
    (FpfInvol n × FpfInvol t) ≃ PresFpf n t :=
  Equiv.ofBijective
    (fun p => (⟨mk p, blockPreserving_iff (mk p) |>.mpr ⟨p, rfl⟩⟩ : PresFpf n t))
    ⟨fun p q h => mk_injective (congrArg Subtype.val h), fun σ => by
      obtain ⟨p, hp⟩ := (blockPreserving_iff σ.1).mp σ.2
      exact ⟨p, Subtype.ext hp⟩⟩

private lemma upper_arcs_sumCongr {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    (Finset.univ.filter (fun i : Fin (a + b) => i < (finSumFinEquiv.permCongr (σ.sumCongr τ)) i)) =
      (Finset.univ.filter (fun i : Fin a => i < σ i)).map (Fin.castAddEmb b) ∪
      (Finset.univ.filter (fun i : Fin b => i < τ i)).map (Fin.natAddEmb a) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective x
  · rw [permCongr_sumCongr_inl, Fin.lt_def, finSum_val_inl, finSum_val_inl]
    constructor
    · intro h
      left
      exact ⟨i, h, rfl⟩
    · rintro (⟨j, hj, hj'⟩ | ⟨j, hj, hj'⟩)
      · have hji : j = i := by simpa using hj'
        rw [← hji]
        exact hj
      · have hv : (Fin.natAdd a j : ℕ) = (Fin.castAdd b i : ℕ) := congrArg Fin.val hj'
        simp only [Fin.coe_natAdd, Fin.coe_castAdd] at hv
        have := i.isLt
        omega
  · rw [permCongr_sumCongr_inr, Fin.lt_def, finSum_val_inr, finSum_val_inr]
    constructor
    · intro h
      right
      exact ⟨i, by simpa using h, rfl⟩
    · rintro (⟨j, hj, hj'⟩ | ⟨j, hj, hj'⟩)
      · have hv : (Fin.castAdd b j : ℕ) = (Fin.natAdd a i : ℕ) := congrArg Fin.val hj'
        simp only [Fin.coe_natAdd, Fin.coe_castAdd] at hv
        have := j.isLt
        omega
      · have hji : j = i := by simpa using hj'
        subst hji
        exact (Fin.natAdd_lt_natAdd_iff a).mpr hj

private lemma disjoint_block_maps (a b : ℕ) (sA : Finset (Fin a)) (sD : Finset (Fin b)) :
    Disjoint (sA.map (Fin.castAddEmb b)) (sD.map (Fin.natAddEmb a)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [Finset.mem_map] at hx hy
  obtain ⟨i, -, hi⟩ := hx
  obtain ⟨j, -, hj⟩ := hy
  have h : ((Fin.castAddEmb b) i) = ((Fin.natAddEmb a) j) := hi.trans hj.symm
  have hv : ((Fin.castAddEmb b) i : ℕ) = ((Fin.natAddEmb a) j : ℕ) := congrArg Fin.val h
  have h1 : (((Fin.castAddEmb b) i : Fin (a + b)) : ℕ) = (i : ℕ) := rfl
  have h2 : (((Fin.natAddEmb a) j : Fin (a + b)) : ℕ) = a + (j : ℕ) := rfl
  have hi : (i : ℕ) < a := i.isLt
  have hj : (j : ℕ) < b := j.isLt
  omega

private lemma prod_block_arcs_sumCongr {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℤ)
    (D : Matrix (Fin b) (Fin b) ℤ) (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (a + b) => i < (finSumFinEquiv.permCongr (σ.sumCongr τ)) i),
      blockDiagonalSum A D i ((finSumFinEquiv.permCongr (σ.sumCongr τ)) i)) =
    (∏ i ∈ Finset.univ.filter (fun i : Fin a => i < σ i), A i (σ i)) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin b => i < τ i), D i (τ i)) := by
  have e11 : ∀ (x1 x2 : Fin a),
      blockDiagonalSum A D (finSumFinEquiv (Sum.inl x1)) (finSumFinEquiv (Sum.inl x2)) = A x1 x2 := by
    intro x1 x2
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D))
      (finSumFinEquiv (Sum.inl x1)) (finSumFinEquiv (Sum.inl x2)) = A x1 x2
    simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [Matrix.fromBlocks_apply₁₁]
  have e22 : ∀ (x1 x2 : Fin b),
      blockDiagonalSum A D (finSumFinEquiv (Sum.inr x1)) (finSumFinEquiv (Sum.inr x2)) = D x1 x2 := by
    intro x1 x2
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D))
      (finSumFinEquiv (Sum.inr x1)) (finSumFinEquiv (Sum.inr x2)) = D x1 x2
    simp only [Matrix.reindex_apply, Equiv.coe_fn_mk, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [Matrix.fromBlocks_apply₂₂]
  rw [upper_arcs_sumCongr]
  rw [Finset.prod_union (disjoint_block_maps a b _ _)]
  rw [Finset.prod_map, Finset.prod_map]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    have h1 : (Fin.castAddEmb b) i = finSumFinEquiv (Sum.inl i) := rfl
    rw [h1, permCongr_sumCongr_inl]
    exact e11 i (σ i)
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    have h1 : (Fin.natAddEmb a) i = finSumFinEquiv (Sum.inr i) := rfl
    rw [h1, permCongr_sumCongr_inr]
    exact e22 i (τ i)

private lemma pfPerm_blockDiagonal {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin t) (Fin t) ℤ) :
    pfPerm (blockDiagonalSum A D) = pfPerm A * pfPerm D := by
  have hterm : ∀ σ : FpfInvol (n + t),
      (-1 : ℤ) ^ crossNum σ.1 * ∏ i ∈ Finset.univ.filter (fun i : Fin (n + t) => i < σ.1 i),
        blockDiagonalSum A D i (σ.1 i) =
      if (∀ i : Fin n, (finSumFinEquiv.symm (σ.1 (finSumFinEquiv (Sum.inl i)))).isLeft) then
        (-1 : ℤ) ^ crossNum σ.1 * ∏ i ∈ Finset.univ.filter (fun i : Fin (n + t) => i < σ.1 i),
          blockDiagonalSum A D i (σ.1 i)
      else 0 := by
    intro σ
    by_cases h : ∀ i : Fin n, (finSumFinEquiv.symm (σ.1 (finSumFinEquiv (Sum.inl i)))).isLeft
    · rw [if_pos h]
    · rw [if_neg h, prod_eq_zero_of_not_preserving A D σ h, mul_zero]
  rw [pfPerm, pfPerm, pfPerm, Finset.sum_congr rfl (fun σ _ => hterm σ)]
  rw [← Finset.sum_filter]
  have hmem : ∀ σ : FpfInvol (n + t), σ ∈ Finset.univ.filter (fun σ : FpfInvol (n + t) =>
      ∀ i : Fin n, (finSumFinEquiv.symm (σ.1 (finSumFinEquiv (Sum.inl i)))).isLeft) ↔
      ∀ i : Fin n, (finSumFinEquiv.symm (σ.1 (finSumFinEquiv (Sum.inl i)))).isLeft :=
    fun σ => by rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [Finset.sum_bij (fun σ hσ => blockEquiv.symm ⟨σ, hmem σ |>.mp hσ⟩)
    (fun σ _ => Finset.mem_univ _)
    (fun σ1 h1 σ2 h2 heq => by
      have e1 : (⟨σ1, hmem σ1 |>.mp h1⟩ : PresFpf n t) = ⟨σ2, hmem σ2 |>.mp h2⟩ :=
        blockEquiv.symm.injective heq
      exact congrArg Subtype.val e1)
    (fun p _ => ⟨(blockEquiv p).1, by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (blockEquiv p).2⟩, ?_⟩)
    (fun σ hσ => ?_)]
  · have h2 : ∀ p : FpfInvol n × FpfInvol t,
        (-1 : ℤ) ^ crossNum (mk p).1 * ∏ i ∈ Finset.univ.filter (fun i : Fin (n + t) => i < (mk p).1 i),
          blockDiagonalSum A D i ((mk p).1 i) =
        ((-1 : ℤ) ^ crossNum p.1.1 * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i < p.1.1 i),
          A i (p.1.1 i)) *
        ((-1 : ℤ) ^ crossNum p.2.1 * ∏ i ∈ Finset.univ.filter (fun i : Fin t => i < p.2.1 i),
          D i (p.2.1 i)) := by
      intro p
      show (-1 : ℤ) ^ crossNum (finSumFinEquiv.permCongr (p.1.1.sumCongr p.2.1)) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin (n + t) =>
            i < (finSumFinEquiv.permCongr (p.1.1.sumCongr p.2.1)) i),
            blockDiagonalSum A D i ((finSumFinEquiv.permCongr (p.1.1.sumCongr p.2.1)) i) = _
      rw [prod_block_arcs_sumCongr A D p.1.1 p.2.1]
      rw [crossNum_sumCongr p.1.1 p.2.1, pow_add]
      ring
    rw [Finset.sum_congr rfl (fun p _ => h2 p)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
  · show blockEquiv.symm (blockEquiv p) = p
    rw [Equiv.symm_apply_apply]
  · have h2 : (blockEquiv (blockEquiv.symm ⟨σ, hmem σ |>.mp hσ⟩)).1 = σ :=
      congrArg Subtype.val (Equiv.apply_symm_apply blockEquiv ⟨σ, hmem σ |>.mp hσ⟩)
    have h3 : (mk (blockEquiv.symm ⟨σ, hmem σ |>.mp hσ⟩) : FpfInvol (n + t)) =
        (blockEquiv (blockEquiv.symm ⟨σ, hmem σ |>.mp hσ⟩)).1 := rfl
    rw [h3, h2]

/-! ## Sign of a fixed-point-free involution and crossings of the block matching

These lemmas support the pfaffian of `symplecticEmbedding`: the sign of a
fixed-point-free involution of `Fin (2m)` is `(-1)^m`, and the crossing parity of
the block matching `l ↦ m + ρ l` is `(-1)^{m(m-1)/2} · (-1)^{inv ρ}`.
-/

namespace Pfsign

open Finset Equiv Matrix

/-- Every cycle of a fixed-point-free involution has length `2`. -/
lemma mem_cycleType_two {n : ℕ} {σ : Perm (Fin n)}
    (_hinv : ∀ i, σ (σ i) = i) (_hfp : ∀ i, σ i ≠ i) {k : ℕ}
    (hk : k ∈ σ.cycleType) : k = 2 := by
  have hk' := hk
  obtain ⟨c, τ, hcτ, hd, hc, hkc⟩ := Equiv.Perm.mem_cycleType_iff.mp hk
  have hσ2 : σ * σ = 1 := by
    ext x
    exact congrArg Fin.val (_hinv x)
  have h2 : (c * τ) * (c * τ) = 1 := by
    rw [← hcτ]
    exact hσ2
  have hdvd : k ∣ orderOf (c * τ) := hcτ ▸ Equiv.Perm.dvd_of_mem_cycleType hk'
  have hdvd2 : orderOf (c * τ) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
  have hk2 : 2 ≤ k := Equiv.Perm.two_le_of_mem_cycleType hk'
  exact Nat.le_antisymm (Nat.le_of_dvd (by norm_num) (hdvd.trans hdvd2)) hk2

/-- For a fixed-point-free involution on `Fin n`, all cycles have length `2`, so
`2 * #cycles = n` and the sign is `(-1)^#cycles`. -/
lemma card_cycleType_and_sign {n : ℕ} {σ : Perm (Fin n)}
    (hinv : ∀ i, σ (σ i) = i) (hfp : ∀ i, σ i ≠ i) :
    Multiset.card σ.cycleType * 2 = n ∧
      σ.sign = (-1 : ℤˣ) ^ Multiset.card σ.cycleType := by
  have hct : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, fun k hk => mem_cycleType_two hinv hfp hk⟩
  have hsupp : σ.support = Finset.univ := by
    ext x
    simp [hfp x]
  have hsum : Multiset.card σ.cycleType * 2 = n := by
    have h := σ.sum_cycleType
    rw [hct, Multiset.sum_replicate, nsmul_eq_mul] at h
    rw [hsupp, Finset.card_univ, Fintype.card_fin] at h
    exact h
  constructor
  · exact hsum
  · rw [σ.sign_of_cycleType', hct, Multiset.map_replicate, Multiset.prod_replicate]
    congr 1
    norm_num

/-- **Sign of a fixed-point-free involution.** If `n = 2m` and `σ` is a
fixed-point-free involution of `Fin n`, then `sign σ = (-1)^m`. -/
theorem sign_fpf_involution {n m : ℕ} (hn : n = 2 * m) (σ : Perm (Fin n))
    (hinv : ∀ i, σ (σ i) = i) (hfp : ∀ i, σ i ≠ i) :
    (σ.sign : ℤ) = (-1) ^ m := by
  obtain ⟨h2, hsign⟩ := card_cycleType_and_sign hinv hfp
  have hcard : Multiset.card σ.cycleType = m := by omega
  rw [hsign, hcard]
  push_cast
  ring


namespace Pfsign
open Finset Equiv

/-- The block matching on `Fin (m + m)` sending `l ↦ m + ρ l` and `m + x ↦ ρ⁻¹ x`. -/
noncomputable def matchPerm (m : ℕ) (ρ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + m)) :=
  finSumFinEquiv.permCongr (Equiv.sumComm (Fin m) (Fin m) |>.trans
    (Equiv.sumCongr ρ.symm ρ))

lemma matchPerm_inl (m : ℕ) (ρ : Equiv.Perm (Fin m)) (i : Fin m) :
    matchPerm m ρ (Fin.castAdd m i) = Fin.natAdd m (ρ i) := by
  unfold matchPerm
  rw [Equiv.permCongr_apply, Equiv.trans_apply, Equiv.sumCongr_apply]
  rw [show finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i from
    finSumFinEquiv.symm_apply_apply (Sum.inl i)]
  rw [show (Sum.map ρ.symm ρ (Equiv.sumComm (Fin m) (Fin m) (Sum.inl i))) = Sum.inr (ρ i) from rfl]
  rw [finSumFinEquiv_apply_right]

lemma matchPerm_inr (m : ℕ) (ρ : Equiv.Perm (Fin m)) (i : Fin m) :
    matchPerm m ρ (Fin.natAdd m i) = Fin.castAdd m (ρ⁻¹ i) := by
  unfold matchPerm
  rw [Equiv.permCongr_apply, Equiv.trans_apply, Equiv.sumCongr_apply]
  rw [show finSumFinEquiv.symm (Fin.natAdd m i) = Sum.inr i from
    finSumFinEquiv.symm_apply_apply (Sum.inr i)]
  rw [show (Sum.map ρ.symm ρ (Equiv.sumComm (Fin m) (Fin m) (Sum.inr i))) = Sum.inl (ρ⁻¹ i) from rfl]
  rw [finSumFinEquiv_apply_left]

/-- Every index of `Fin (m + m)` is `castAdd m a` or `natAdd m a`. -/
lemma fin_add_cases {m : ℕ} {p : Fin (m + m) → Prop} (h1 : ∀ a, p (Fin.castAdd m a))
    (h2 : ∀ a, p (Fin.natAdd m a)) (i : Fin (m + m)) : p i := by
  have := Fin.addCases (motive := fun i : Fin (m + m) => p i) h1 h2 i
  exact this

lemma matchPerm_invol (m : ℕ) (ρ : Equiv.Perm (Fin m)) (i : Fin (m + m)) :
    matchPerm m ρ (matchPerm m ρ i) = i := by
  revert i
  intro i
  induction i using fin_add_cases with
  | h1 a =>
    rw [matchPerm_inl, matchPerm_inr]
    simp
  | h2 x =>
    rw [matchPerm_inr, matchPerm_inl]
    simp

/-- For diagonal `A`, the symplectic embedding is the `b`-block matrix. -/
lemma symplecticEmbedding_diagonal {m : ℕ} (b : Fin m → ℤ) :
    Det.symplecticEmbedding (Matrix.diagonal b) = Det.blockAntisymmetric m b := by
  unfold Det.symplecticEmbedding Det.blockAntisymmetric
  rw [Matrix.diagonal_transpose]

/-- The pfaffian of the symplectic embedding of a diagonal matrix. -/
theorem pfaffian_symplecticEmbedding_diagonal (m : ℕ) (b : Fin m → ℤ) :
    Det.pfaffian (m + m) (Det.symplecticEmbedding (Matrix.diagonal b)) =
      (-1 : ℤ) ^ (m * (m - 1) / 2) * ∏ i : Fin m, b i := by
  rw [symplecticEmbedding_diagonal]
  exact (Det.pfaffian_blockAntisymmetric m b).1

/-- An antisymmetric matrix satisfies `A i j + A j i = 0`. -/
lemma antisym_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : Det.IsAntisymmetric n A)
    (i j : Fin n) : A i j + A j i = 0 := hA.2 i j

/-- For an antisymmetric `A`, equal columns `p`, `q` force `A` to be invariant under the
simultaneous row/column swap `p q`. -/
lemma submatrix_swap_eq_of_equal_cols {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : Det.IsAntisymmetric n A) {p q : Fin n} (_hpq : p ≠ q)
    (hcol : ∀ i, A i p = A i q) :
    A.submatrix (Equiv.swap p q) (Equiv.swap p q) = A := by
  have hrow : ∀ i, A p i = A q i := by
    intro i
    have h1 := hcol i
    have h2 := hA.2 p i
    have h3 := hA.2 q i
    omega
  ext i j
  show A (Equiv.swap p q i) (Equiv.swap p q j) = A i j
  by_cases hi : i = p
  · by_cases hj : j = p
    · rw [hi, hj, show Equiv.swap p q p = q from Equiv.swap_apply_left p q]
      exact (hA.1 q).trans (hA.1 p).symm
    · by_cases hj' : j = q
      · rw [hi, hj', show Equiv.swap p q p = q from Equiv.swap_apply_left p q,
          show Equiv.swap p q q = p from Equiv.swap_apply_right p q, hrow, hcol]
      · rw [hi, show Equiv.swap p q p = q from Equiv.swap_apply_left p q,
          Equiv.swap_apply_of_ne_of_ne hj hj', ← hrow]
  · by_cases hi' : i = q
    · by_cases hj : j = p
      · rw [hi', hj, show Equiv.swap p q q = p from Equiv.swap_apply_right p q,
          show Equiv.swap p q p = q from Equiv.swap_apply_left p q]
        rw [hrow, hcol]
      · by_cases hj' : j = q
        · rw [hi', hj', show Equiv.swap p q q = p from Equiv.swap_apply_right p q]
          exact (hA.1 p).trans (hA.1 q).symm
        · rw [hi', show Equiv.swap p q q = p from Equiv.swap_apply_right p q,
            Equiv.swap_apply_of_ne_of_ne hj hj', ← hrow]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hi']
      by_cases hj : j = p
      · rw [hj, Equiv.swap_apply_left, hcol]
      · by_cases hj' : j = q
        · rw [hj', Equiv.swap_apply_right, ← hcol]
        · rw [Equiv.swap_apply_of_ne_of_ne hj hj']

end Pfsign
/-- The block matrix `[[0, A], [-Aᵀ, 0]]` before reindexing. -/
def symBlock {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 A (-Aᵀ) 0)

lemma symBlock_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (x y : Fin m ⊕ Fin m) :
    symBlock A (finSumFinEquiv x) (finSumFinEquiv y) =
      Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) A (-Aᵀ) 0 x y := by
  rw [symBlock, Matrix.reindex_apply]
  show (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) A (-Aᵀ) 0)
      (finSumFinEquiv.symm (finSumFinEquiv x)) (finSumFinEquiv.symm (finSumFinEquiv y)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma symBlock_antisym {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    Det.IsAntisymmetric (m + m) (symBlock A) := by
  constructor
  · intro i
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    rcases x with a | b
    · rw [symBlock_apply, Matrix.fromBlocks_apply₁₁]; rfl
    · rw [symBlock_apply, Matrix.fromBlocks_apply₂₂]; rfl
  · intro i j
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
    rcases x with a | b
    · rcases y with a' | b'
      · rw [symBlock_apply, symBlock_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁]
        exact add_zero 0
      · rw [symBlock_apply, symBlock_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
        show A a b' + -A a b' = 0
        exact add_neg_cancel _
    · rcases y with a' | b'
      · rw [symBlock_apply, symBlock_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂]
        rw [show (-Aᵀ) b a' = -A a' b from rfl]
        exact neg_add_cancel _
      · rw [symBlock_apply, symBlock_apply, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂]
        exact add_zero 0

/-- `symBlock A = symplecticEmbedding A`. -/
lemma symBlock_eq_symplecticEmbedding {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    symBlock A = Det.symplecticEmbedding A := rfl


/-- For diagonal `A`, the symplectic embedding is the `b`-block matrix. -/
lemma symplecticEmbedding_diagonal {m : ℕ} (b : Fin m → ℤ) :
    Det.symplecticEmbedding (Matrix.diagonal b) = Det.blockAntisymmetric m b := by
  unfold Det.symplecticEmbedding Det.blockAntisymmetric
  rw [Matrix.diagonal_transpose]

/-- The pfaffian of the symplectic embedding of a diagonal matrix. -/
theorem pfaffian_symplecticEmbedding_diagonal (m : ℕ) (b : Fin m → ℤ) :
    Det.pfaffian (m + m) (Det.symplecticEmbedding (Matrix.diagonal b)) =
      (-1 : ℤ) ^ (m * (m - 1) / 2) * ∏ i : Fin m, b i := by
  rw [symplecticEmbedding_diagonal]
  exact (Det.pfaffian_blockAntisymmetric m b).1

/-- An antisymmetric matrix satisfies `A i j + A j i = 0`. -/
lemma antisym_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hA : Det.IsAntisymmetric n A)
    (i j : Fin n) : A i j + A j i = 0 := hA.2 i j

/-- For an antisymmetric `A`, equal columns `p`, `q` force `A` to be invariant under the
simultaneous row/column swap `p q`. -/
lemma submatrix_swap_eq_of_equal_cols {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : Det.IsAntisymmetric n A) {p q : Fin n} (_hpq : p ≠ q)
    (hcol : ∀ i, A i p = A i q) :
    A.submatrix (Equiv.swap p q) (Equiv.swap p q) = A := by
  have hrow : ∀ i, A p i = A q i := by
    intro i
    have h1 := hcol i
    have h2 := hA.2 p i
    have h3 := hA.2 q i
    omega
  ext i j
  show A (Equiv.swap p q i) (Equiv.swap p q j) = A i j
  by_cases hi : i = p
  · by_cases hj : j = p
    · rw [hi, hj, show Equiv.swap p q p = q from Equiv.swap_apply_left p q]
      exact (hA.1 q).trans (hA.1 p).symm
    · by_cases hj' : j = q
      · rw [hi, hj', show Equiv.swap p q p = q from Equiv.swap_apply_left p q,
          show Equiv.swap p q q = p from Equiv.swap_apply_right p q, hrow, hcol]
      · rw [hi, show Equiv.swap p q p = q from Equiv.swap_apply_left p q,
          Equiv.swap_apply_of_ne_of_ne hj hj', ← hrow]
  · by_cases hi' : i = q
    · by_cases hj : j = p
      · rw [hi', hj, show Equiv.swap p q q = p from Equiv.swap_apply_right p q,
          show Equiv.swap p q p = q from Equiv.swap_apply_left p q]
        rw [hrow, hcol]
      · by_cases hj' : j = q
        · rw [hi', hj', show Equiv.swap p q q = p from Equiv.swap_apply_right p q]
          exact (hA.1 p).trans (hA.1 q).symm
        · rw [hi', show Equiv.swap p q q = p from Equiv.swap_apply_right p q,
            Equiv.swap_apply_of_ne_of_ne hj hj', ← hrow]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hi']
      by_cases hj : j = p
      · rw [hj, Equiv.swap_apply_left, hcol]
      · by_cases hj' : j = q
        · rw [hj', Equiv.swap_apply_right, ← hcol]
        · rw [Equiv.swap_apply_of_ne_of_ne hj hj']

end Pfsign


/-! ## Block-diagonal multiplicativity of the pfaffian -/

/-- The pfaffian is multiplicative on block-diagonal matrices. -/
theorem pfaffian_blockDiagonalSum (n t : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin t) (Fin t) ℤ) :
    pfaffian (n + t) (blockDiagonalSum A D) = pfaffian n A * pfaffian t D := by
  rw [pfaffian_eq_pfPerm, pfaffian_eq_pfPerm, pfaffian_eq_pfPerm, pfPerm_blockDiagonal]

/-- 25. Example: for antisymmetric `A` (`n`-square) and `D` (`t`-square),
`pf [[A, 0], [0, D]] = pf(A) · pf(D)`. -/
theorem pfaffian_blockDiagonalSum_antisym (n t : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin t) (Fin t) ℤ) (hA : IsAntisymmetric n A) (hD : IsAntisymmetric t D) :
    pfaffian (n + t) (blockDiagonalSum A D) = pfaffian n A * pfaffian t D :=
  pfaffian_blockDiagonalSum n t A D


/-! ## Row expansion of the pfaffian (row 0) -/

namespace Pfsign



/-- Row-`0` expansion of the pfaffian for order `n + 1` with `0 < n`. -/
lemma pfaffian_expand_zero {n : ℕ} (hn : 0 < n) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Det.pfaffian (n + 1) A = ∑ j : Fin (n + 1),
      if h : (j : ℕ) = 0 then 0
      else (-1 : ℤ) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
        Det.pfaffian (n - 1) (Det.deleteIJ A ⟨0, by omega⟩ j
          (fun h0 => h (congrArg Fin.val h0).symm)) := by
  match n with
  | 0 => exact absurd hn (Nat.lt_irrefl 0)
  | 1 =>
    show Det.pfaffian 2 A = ∑ j : Fin (1 + 1),
      if h : (j : ℕ) = 0 then 0
      else (-1 : ℤ) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
        Det.pfaffian (1 - 1) (Det.deleteIJ A ⟨0, by omega⟩ j
          (fun h0 => h (congrArg Fin.val h0).symm))
    rw [Det.pfaffian.eq_3]
    rw [Finset.sum_eq_single_of_mem (1 : Fin 2) (Finset.mem_univ _) (fun b _ hb => ?_)]
    · rw [dif_neg (by norm_num : ((1 : Fin 2) : ℕ) ≠ 0)]
      have hpf0 : Det.pfaffian (1 - 1) (Det.deleteIJ A ⟨0, by omega⟩ 1
          (by norm_num)) = 1 := Det.pfaffian.eq_1 _
      rw [hpf0, mul_one]
      norm_num
    · have hb0 : (b : ℕ) = 0 := by
        have hlt := b.isLt
        have hne : (b : ℕ) ≠ 1 := by
          intro h
          exact hb (Fin.ext (by rw [h]; rfl))
        omega
      rw [dif_pos hb0]
  | k + 2 =>
    exact Det.pfaffian.eq_def (k + 3) A






/-- Row-`0` expansion for any `n ≥ 2`. -/
theorem pfaffian_expand_row_zero {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    Det.pfaffian n A = ∑ j : Fin n,
      if h : (j : ℕ) = 0 then 0
      else (-1 : ℤ) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
        Det.pfaffian (n - 2) (Det.deleteIJ A ⟨0, by omega⟩ j
          (fun h0 => h (congrArg Fin.val h0).symm)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  exact pfaffian_expand_zero (n := n' + 1) (by omega) A






/-- The `j = 0` term of row-`0` expansion vanishes. -/
lemma row_expansion_term_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : (j : ℕ) = 0) :
    (if h : (j : ℕ) = 0 then (0 : ℤ)
      else (-1 : ℤ) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
        Det.pfaffian (n - 2) (Det.deleteIJ A ⟨0, by omega⟩ j
          (fun h0 => h (congrArg Fin.val h0).symm))) = 0 := by
  rw [dif_pos hj]






/-- Row-`0` expansion of `pf` with `(-1)^(j+1)`, for `n ≥ 2`. -/
lemma pfaffian_row_zero_alt {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    Det.pfaffian n A = ∑ j : Fin n,
      if h : (j : ℕ) = 0 then 0
      else (-1 : ℤ) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
        Det.pfaffian (n - 2) (Det.deleteIJ A ⟨0, by omega⟩ j
          (fun h0 => h (congrArg Fin.val h0).symm)) :=
  pfaffian_expand_row_zero hn A

/-- Row-`0` expansion with a `-` sign: for `n ≥ 2` and antisymmetric `A`,
`pf A = -∑ j ≠ 0, (-1)^j · A 0 j · pf A({0,j}|{0,j})`. -/
lemma pfaffian_row_zero {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : Det.IsAntisymmetric n A) :
    Det.pfaffian n A = -∑ j : Fin n,
      if h : (j : ℕ) = 0 then 0
      else (-1 : ℤ) ^ (j : ℕ) * A ⟨0, by omega⟩ j *
        Det.pfaffian (n - 2) (Det.deleteIJ A ⟨0, by omega⟩ j
          (fun h0 => h (congrArg Fin.val h0).symm)) := by
  rw [pfaffian_row_zero_alt hn A, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : (j : ℕ) = 0
  · rw [dif_pos hj, dif_pos hj, neg_zero]
  · rw [dif_neg hj, dif_neg hj]
    have hneg : A ⟨0, by omega⟩ j = -A j ⟨0, by omega⟩ := by
      have h := hA.2 j ⟨0, by omega⟩
      have h0 : A j j = 0 := hA.1 j
      have h1 : A ⟨0, by omega⟩ j + A j ⟨0, by omega⟩ = 0 := by omega
      omega
    rw [hneg, pow_succ]
    ring












end Pfsign


/-! ## `deleteIJ` as an explicit submatrix -/

namespace Pfsign

/-- The index embedding of `deleteIJ · 0 j`, as a strictly monotone map. -/
def delEmb {n : ℕ} (j : Fin (n + 2)) : Fin (n + 2 - 2) → Fin (n + 2) :=
  delIdx (m := n) (⟨0, by omega⟩ : Fin (n + 2)) j

lemma delEmb_strictMono {n : ℕ} (j : Fin (n + 2)) : StrictMono (delEmb j) :=
  delIdx_strictMono _ _

lemma deleteIJ_eq_submatrix {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (j : Fin (n + 2))
    (hj : (⟨0, by omega⟩ : Fin (n + 2)) ≠ j) :
    Det.deleteIJ A ⟨0, by omega⟩ j hj = A.submatrix (delEmb j) (delEmb j) := by
  match n with
  | 0 => ext a; exact Fin.elim0 a
  | 1 =>
    ext a
    have ha : (a : ℕ) < 1 := a.isLt
    have : a = 0 := Fin.ext (by omega)
    rw [this]
    rfl
  | k + 2 =>
    rw [Det.deleteIJ.eq_def]
    rfl

/-- The index embedding of the `(n+2)`-point row-`i` deletion, composed back to `Fin (n+2)`. -/
def delEmbI {n : ℕ} (i j : Fin (n + 2)) : Fin (n + 2 - 2) → Fin (n + 2) :=
  delIdx (m := n) i j

lemma delEmbI_strictMono {n : ℕ} (i j : Fin (n + 2)) : StrictMono (delEmbI i j) :=
  delIdx_strictMono _ _

lemma deleteIJ_eq_submatrix_gen {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (i j : Fin (n + 2)) (hij : i ≠ j) :
    Det.deleteIJ A i j hij = A.submatrix (delEmbI i j) (delEmbI i j) := by
  match n with
  | 0 => ext a; exact Fin.elim0 a
  | 1 =>
    ext a
    have ha : (a : ℕ) < 1 := a.isLt
    have : a = 0 := Fin.ext (by omega)
    rw [this]
    rfl
  | k + 2 =>
    rw [Det.deleteIJ.eq_def]
    rfl

/-- The complement index iso: `Fin (n+2-2) ≃ {x // x ≠ i ∧ x ≠ j}`. -/
def complEquiv {n : ℕ} (i j : Fin (n + 2)) (hij : i ≠ j) :
    Fin (n + 2 - 2) ≃ {x : Fin (n + 2) // x ≠ i ∧ x ≠ j} :=
  (Finset.orderIsoOfFin (Finset.univ \ {i, j}) (by
    have h1 : ({i, j} : Finset (Fin (n+2))).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp only [Finset.mem_singleton]; exact hij
    rw [Finset.card_sdiff (Finset.subset_univ _), h1, Finset.card_univ, Fintype.card_fin])).toEquiv.trans
  (Equiv.subtypeEquivRight (fun x => by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      true_and, not_or]))

end Pfsign




/-! ## Column-0 expansion of the pfaffian -/

namespace Pfsign
open Finset

/-- The summands of the row-`0` and column-`0` expansions agree at each index. -/
lemma summand_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : Det.IsAntisymmetric n A) (i : Fin n) :
    (if h : (i : ℕ) = 0 then (0 : ℤ)
      else (-1 : ℤ) ^ ((i : ℕ) + 1) * A ⟨0, by omega⟩ i *
        Det.pfaffian (n - 2) (Det.deleteIJ A ⟨0, by omega⟩ i
          (fun h0 => h (congrArg Fin.val h0).symm))) =
    (if h : (i : ℕ) = 0 then (0 : ℤ)
      else (-1 : ℤ) ^ ((i : ℕ) + Det.ρ (i : ℤ) 0 + 1) * A i ⟨0, by omega⟩ *
        Det.pfaffian (n - 2) (Det.deleteIJ A ⟨0, by omega⟩ i
          (fun h0 => h (congrArg Fin.val h0).symm))) := by
  by_cases hi : (i : ℕ) = 0
  · rw [dif_pos hi, dif_pos hi]
  · rw [dif_neg hi, dif_neg hi]
    have hneg : A ⟨0, by omega⟩ i = -A i ⟨0, by omega⟩ := by
      have h := hA.2 i ⟨0, by omega⟩
      have h0 : A i i = 0 := hA.1 i
      omega
    rw [hneg]
    have h0i : (0 : ℤ) < (i : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hi
    have hi0 : ¬(i : ℤ) < 0 := by omega
    have hrho0 : Det.ρ (i : ℤ) 0 = 1 := by
      unfold Det.ρ
      rw [if_neg hi0]
    have hr03 : Det.ρ (0 : ℤ) (i : ℤ) = 0 := by
      unfold Det.ρ
      rw [if_pos h0i]
    have hexp : (i : ℕ) + Det.ρ (i : ℤ) 0 = ((i : ℕ) + 1) + Det.ρ (0 : ℤ) (i : ℤ) := by
      rw [hrho0, hr03]
    rw [hexp]
    ring_nf
    rw [hr03, pow_zero, mul_one]

/-- Column-`0` expansion. -/
lemma pfaffian_column_zero {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : Det.IsAntisymmetric n A) :
    Det.pfaffian n A = ∑ i : Fin n,
      if h : (i : ℕ) = 0 then 0
      else (-1 : ℤ) ^ ((i : ℕ) + Det.ρ (i : ℤ) 0 + 1) * A i ⟨0, by omega⟩ *
        Det.pfaffian (n - 2) (Det.deleteIJ A ⟨0, by omega⟩ i
          (fun h0 => h (congrArg Fin.val h0).symm)) := by
  have hrow := pfaffian_row_zero hn A hA
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => summand_eq A hA i)
  have hneg : (-∑ j : Fin n, (if h : (j : ℕ) = 0 then (0 : ℤ)
      else (-1 : ℤ) ^ (j : ℕ) * A ⟨0, by omega⟩ j *
        Det.pfaffian (n - 2) (Det.deleteIJ A ⟨0, by omega⟩ j
          (fun h0 => h (congrArg Fin.val h0).symm)))) =
      ∑ j : Fin n, (if h : (j : ℕ) = 0 then (0 : ℤ)
      else -((-1 : ℤ) ^ (j : ℕ) * A ⟨0, by omega⟩ j *
        Det.pfaffian (n - 2) (Det.deleteIJ A ⟨0, by omega⟩ j
          (fun h0 => h (congrArg Fin.val h0).symm)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, dif_pos, neg_zero]
    · simp only [dif_neg hj, neg_mul]
  rw [hrow, hneg]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : (j : ℕ) = 0
  · have h0 : A ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := hA.1 _
    simp only [hj, dif_pos, h0, mul_zero]
  · simp only [dif_neg hj]
    have hneg2 : A ⟨0, by omega⟩ j = -A j ⟨0, by omega⟩ := by
      have h := hA.2 j ⟨0, by omega⟩
      have h0 : A j j = 0 := hA.1 j
      omega
    rw [hneg2]
    have h0i : (0 : ℤ) < (j : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hj0 : ¬(j : ℤ) < 0 := by omega
    have hrho0 : Det.ρ (j : ℤ) 0 = 1 := by
      unfold Det.ρ
      rw [if_neg hj0]
    have hr03 : Det.ρ (0 : ℤ) (j : ℤ) = 0 := by
      unfold Det.ρ
      rw [if_pos h0i]
    have hexp : (j : ℕ) + Det.ρ (j : ℤ) 0 = ((j : ℕ) + 1) + Det.ρ (0 : ℤ) (j : ℤ) := by
      rw [hrho0, hr03]
    rw [hexp]
    ring_nf
    rw [hr03, pow_zero, mul_one]


end Pfsign

end Det

namespace Det

open Finset

/-- The number of interior points of the interval between `i` and `σ i` that are
paired outside it has the parity of the number of interior points. -/
private lemma card_interior_crossing_parity {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ (σ i) = i) (hfp : ∀ i, σ i ≠ i) (i : Fin n) :
    ((Finset.Ioo (min i (σ i)) (max i (σ i))).filter
        (fun x => σ x ∉ Finset.Ioo (min i (σ i)) (max i (σ i)))).card % 2 =
      (max i (σ i) - min i (σ i) - 1) % 2 := by
  set lo := min i (σ i) with hlo
  set hi := max i (σ i) with hhi
  set S := (Finset.Ioo lo hi).filter (fun x => σ x ∈ Finset.Ioo lo hi) with hS
  have hsinv : ∀ x, x ∈ S ↔ σ x ∈ S := by
    intro x
    simp only [hS, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hx'⟩
      refine ⟨hx', ?_⟩
      rw [hσ x]
      exact hx
    · rintro ⟨hx, hx'⟩
      refine ⟨?_, hx⟩
      rw [hσ x] at hx'
      exact hx' 
  have heven := pair_even σ hσ hfp S hsinv
  have hcard : (max i (σ i) - min i (σ i) - 1) = (Finset.Ioo lo hi).card := by
    rw [Fin.card_Ioo]
  rw [hcard]
  have hsplit : (Finset.Ioo lo hi).filter (fun x => σ x ∉ Finset.Ioo lo hi) =
      (Finset.Ioo lo hi) \ S := by
    rw [hS]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hsum : (Finset.Ioo lo hi).card =
      ((Finset.Ioo lo hi).filter (fun x => σ x ∉ Finset.Ioo lo hi)).card + S.card := by
    rw [hsplit]
    rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
  omega

/-- The crossings that meet the arc `{i, σ i}` are counted by the interior points
of the arc that are paired outside it. -/
private lemma hrest {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ (σ i) = i) (i : Fin n) (hi : i < σ i) :
    ((crossPairs σ).filter (fun p => p.1 = i ∨ p.2 = i)).card =
      ((Finset.Ioo i (σ i)).filter (fun c => σ c ∉ Finset.Ioo i (σ i))).card := by
  set T : Finset (Fin n) := (Finset.Ioo i (σ i)).filter (fun c => σ c ∉ Finset.Ioo i (σ i)) with hT
  set X : Finset (Fin n × Fin n) := (crossPairs σ).filter (fun p => p.1 = i ∨ p.2 = i) with hX
  set Thigh : Finset (Fin n) := (Finset.Ioo i (σ i)).filter (fun c => σ i < σ c) with hThigh
  set Tlow : Finset (Fin n) := (Finset.Ioo i (σ i)).filter (fun c => σ c < i) with hTlow
  set A : Finset (Fin n × Fin n) := X.filter (fun p => p.1 = i) with hA
  set B : Finset (Fin n × Fin n) := X.filter (fun p => p.2 = i) with hB
  have hinj : Function.Injective σ := fun a b h => by
    have := congrArg σ h
    rwa [hσ, hσ] at this
  have hXmem : ∀ p : Fin n × Fin n, p ∈ X ↔
      p.1 < σ p.1 ∧ p.2 < σ p.2 ∧ p.1 < p.2 ∧ p.2 < σ p.1 ∧ σ p.1 < σ p.2 ∧
        (p.1 = i ∨ p.2 = i) := by
    intro p
    rw [hX, Finset.mem_filter, mem_crossPairs_iff]
    tauto
  have hThighMem : ∀ c : Fin n, c ∈ Thigh ↔ i < c ∧ c < σ i ∧ σ i < σ c := by
    intro c
    rw [hThigh, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hTlowMem : ∀ c : Fin n, c ∈ Tlow ↔ i < c ∧ c < σ i ∧ σ c < i := by
    intro c
    rw [hTlow, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hTmem : ∀ c : Fin n, c ∈ T ↔ i < c ∧ c < σ i ∧ σ c ∉ Finset.Ioo i (σ i) := by
    intro c
    rw [hT, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hTeq : T = Thigh ∪ Tlow := by
    ext c
    rw [hTmem, Finset.mem_union, hThighMem, hTlowMem]
    constructor
    · rintro ⟨hic, hci, hcout⟩
      rcases lt_trichotomy (σ c) i with h | h | h
      · exact Or.inr ⟨hic, hci, h⟩
      · exfalso
        have : c = σ i := by rw [← hσ c, h]
        omega
      · rcases lt_trichotomy (σ c) (σ i) with h' | h' | h'
        · exact absurd (Finset.mem_Ioo.mpr ⟨h, h'⟩) hcout
        · exfalso
          have : c = i := by
            have := congrArg σ h'
            rwa [hσ, hσ] at this
          omega
        · exact Or.inl ⟨hic, hci, h'⟩
    · rintro (⟨hic, hci, hlt⟩ | ⟨hic, hci, hlt⟩)
      · exact ⟨hic, hci, fun hc => absurd (Finset.mem_Ioo.mp hc).2 (not_lt.mpr hlt.le)⟩
      · exact ⟨hic, hci, fun hc => absurd (Finset.mem_Ioo.mp hc).1 (not_lt.mpr hlt.le)⟩
  have hTdisj : Disjoint Thigh Tlow := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    rw [hThighMem] at h1
    rw [hTlowMem] at h2
    omega
  have hAeq : A = Thigh.image (fun c => (i, c)) := by
    ext p
    rw [hA, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hp, hpi⟩
      obtain ⟨h1, h2, h12, h2i, hi2, _⟩ := (hXmem p).mp hp
      refine ⟨p.2, ?_, ?_⟩
      · rw [hThighMem]
        exact ⟨hpi ▸ h12, hpi ▸ h2i, hpi ▸ hi2⟩
      · exact Prod.ext hpi.symm rfl
    · rintro ⟨c, hc, rfl⟩
      rw [hThighMem] at hc
      obtain ⟨hic, hci, hsc⟩ := hc
      exact ⟨(hXmem _).mpr ⟨hic.trans hci, hci.trans hsc, hic, hci, hsc, Or.inl rfl⟩, rfl⟩
  have hBeq : B = Tlow.image (fun c => (σ c, i)) := by
    ext p
    rw [hB, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hp, hpi⟩
      obtain ⟨h1, h2, h12, h2i, hi2, _⟩ := (hXmem p).mp hp
      refine ⟨σ p.1, ?_, ?_⟩
      · rw [hTlowMem]
        exact ⟨hpi ▸ h2i, hpi ▸ hi2, by rw [hσ]; exact hpi ▸ h12⟩
      · exact Prod.ext (hσ p.1) hpi.symm
    · rintro ⟨c, hc, rfl⟩
      rw [hTlowMem] at hc
      obtain ⟨hic, hci, hsc⟩ := hc
      refine ⟨(hXmem _).mpr ⟨?_, ?_, ?_, ?_, ?_, Or.inr rfl⟩, rfl⟩
      · show σ c < σ (σ c)
        rw [hσ]
        exact lt_trans hsc hic
      · show i < σ i
        exact hi
      · show σ c < i
        exact hsc
      · show i < σ (σ c)
        rw [hσ]
        exact hic
      · show σ (σ c) < σ i
        rw [hσ]
        exact hci
  have hAB : A ∪ B = X := by
    ext p
    simp only [hA, hB, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      rcases ((hXmem p).mp hp).2.2.2.2.2 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hABdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [hA, Finset.mem_filter] at h1
    rw [hB, Finset.mem_filter] at h2
    have hlt := ((hXmem p).mp h1.1).2.2.1
    omega
  rw [← hAB, Finset.card_union_of_disjoint hABdisj, hAeq, hBeq,
    Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun a b h => hinj (Prod.mk.inj h).1),
    hTeq, Finset.card_union_of_disjoint hTdisj]

/-- The number of arcs of `σ` whose orientation is reversed by `e`. -/
def flipNum {n : ℕ} (e : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => i < σ i ∧ e (σ i) < e i)).card

/-- The inversion number of `e`, as a set of pairs. -/
def invNum {n : ℕ} (e : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ e p.2 < e p.1)).card

lemma sign_eq_neg_one_pow_invNum {n : ℕ} (hn : 2 ≤ n) (e : Equiv.Perm (Fin n)) :
    (e.sign : ℤ) = (-1) ^ invNum e := by
  set f : Fin n × Fin n → ℤ := fun p => if e p.1 < e p.2 then (1 : ℤ) else -1 with hf
  have h1 : (e.sign : ℤ) = ∏ j, ∏ i ∈ Finset.Iio j, f ⟨i, j⟩ := by
    have h := congrArg (fun u : ℤˣ => (u : ℤ)) e.sign_eq_prod_prod_Iio
    push_cast at h
    rw [h]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => by
      simp only [hf]
      by_cases h : e i < e j
      · rw [if_pos h, if_pos h]; norm_num
      · rw [if_neg h, if_neg h]; norm_num
  have h2 : ∏ j, ∏ i ∈ Finset.Iio j, f ⟨i, j⟩ =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), f p := by
    have hi : ∀ j : Fin n, Finset.Iio j = Finset.univ.filter (fun i : Fin n => i < j) :=
      fun j => by ext i; simp
    simp_rw [hi, Finset.prod_filter]
    rw [show ∏ p : Fin n × Fin n, (if p.1 < p.2 then f p else 1) =
        ∏ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          (if p.1 < p.2 then f p else 1) from by simp]
    rw [Finset.prod_product_right]
  have h3 : ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), f p =
      (-1) ^ invNum e := by
    set S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hS
    have h4 : ∏ p ∈ S, f p = ∏ p ∈ S.filter (fun p => ¬ e p.1 < e p.2), (-1 : ℤ) := by
      rw [show ∏ p ∈ S, f p = ∏ p ∈ S, (if ¬ e p.1 < e p.2 then (-1 : ℤ) else 1) from
        Finset.prod_congr rfl fun p _ => by
          simp only [hf]
          by_cases h : e p.1 < e p.2
          · rw [if_pos h, if_neg (not_not.mpr h)]
          · rw [if_neg h, if_pos h]]
      rw [← Finset.prod_filter (s := S) (p := fun p => ¬ e p.1 < e p.2) (f := fun _ => (-1 : ℤ))]
    have h5a : S.filter (fun p => ¬ e p.1 < e p.2) = S.filter (fun p => e p.2 < e p.1) := by
      apply Finset.filter_congr
      intro p hp
      have hlt : p.1 < p.2 := by
        have := hp
        rw [hS] at this
        simpa using this
      constructor
      · intro hnot
        have hne : e p.1 ≠ e p.2 := fun he => (ne_of_lt hlt) (e.injective he)
        exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)
      · intro hflip
        exact not_lt.mpr (le_of_lt hflip)
    have h5b : S.filter (fun p => e p.2 < e p.1) =
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ e p.2 < e p.1) := by
      rw [hS, Finset.filter_filter]
    rw [h4, h5a, h5b, Finset.prod_const, invNum]
  rw [h1, h2, h3]

/-- Removing the arc through `i` (i < σ i) lowers the crossing number by the number of
interior points of the arc that are paired outside it. -/
lemma crossNum_erase_arc {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i)
    (hfp : ∀ i, σ i ≠ i) (i : Fin n) (hi : i < σ i) :
    crossNum σ = crossNum (Equiv.swap i (σ i) * σ) +
      ((Finset.Ioo i (σ i)).filter (fun c => σ c ∉ Finset.Ioo i (σ i))).card := by
  rw [crossNum_eq_card, crossNum_eq_card]
  set s := Equiv.swap i (σ i) with hs
  set σ' := s * σ with hσ'
  have hτi : σ' i = i := by
    rw [hσ']
    show s (σ i) = i
    exact hs ▸ Equiv.swap_apply_right i (σ i)
  have hτσi : σ' (σ i) = σ i := by
    rw [hσ']
    show s (σ (σ i)) = σ i
    rw [show σ (σ i) = i from by simpa using hσ i]
    exact hs ▸ Equiv.swap_apply_left i (σ i)
  have hσfix : ∀ x, x ≠ i → x ≠ σ i → σ' x = σ x := by
    intro x h1 h2
    rw [hσ']
    show s (σ x) = σ x
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      apply h2
      have hx := congrArg σ h
      rw [hσ x] at hx
      exact hx
    · intro h
      exact h1 (σ.injective h)
  have hpair : ∀ p : Fin n × Fin n, p ∈ crossPairs σ' ↔
      p ∈ crossPairs σ ∧ p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ σ i ∧ p.2 ≠ σ i := by
    intro p
    rw [mem_crossPairs_iff, mem_crossPairs_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have e1 : p.1 ≠ i := by
        intro h
        have h1' : p.1 < σ' p.1 := h1
        rw [h, hτi] at h1'
        exact lt_irrefl _ h1'
      have e3 : p.2 ≠ i := by
        intro h
        have h2' : p.2 < σ' p.2 := h2
        rw [h, hτi] at h2'
        exact lt_irrefl _ h2'
      have e2 : p.1 ≠ σ i := by
        intro h
        have h1' : p.1 < σ' p.1 := h1
        rw [h, hτσi] at h1'
        exact lt_irrefl _ h1'
      have e4 : p.2 ≠ σ i := by
        intro h
        have h2' : p.2 < σ' p.2 := h2
        rw [h, hτσi] at h2'
        exact lt_irrefl _ h2'
      have g1 : p.1 < σ p.1 := by rw [← hσfix p.1 e1 e2]; exact h1
      have g2 : p.2 < σ p.2 := by rw [← hσfix p.2 e3 e4]; exact h2
      have g4 : p.2 < σ p.1 := by
        have := h4
        rwa [hσfix p.1 e1 e2] at this
      have g5 : σ p.1 < σ p.2 := by
        have := h5
        rwa [hσfix p.1 e1 e2, hσfix p.2 e3 e4] at this
      exact ⟨⟨g1, g2, h3, g4, g5⟩, e1, e3, e2, e4⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, e1, e3, e2, e4⟩
      have g1 : p.1 < σ' p.1 := by rw [hσfix p.1 e1 e2]; exact h1
      have g2 : p.2 < σ' p.2 := by rw [hσfix p.2 e3 e4]; exact h2
      have g4 : p.2 < σ' p.1 := by
        have h := hσfix p.1 e1 e2
        rw [h]
        exact h4
      have g5 : σ' p.1 < σ' p.2 := by
        have h := hσfix p.1 e1 e2
        have h' := hσfix p.2 e3 e4
        rw [h, h']
        exact h5
      exact ⟨g1, g2, h3, g4, g5⟩
  have hmeet : ((crossPairs σ).filter
      (fun p => ¬ (p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ σ i ∧ p.2 ≠ σ i))).card =
      ((Finset.Ioo i (σ i)).filter (fun c => σ c ∉ Finset.Ioo i (σ i))).card := by
    have h1 : ((crossPairs σ).filter
        (fun p => ¬ (p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ σ i ∧ p.2 ≠ σ i))).card =
        ((crossPairs σ).filter (fun p => p.1 = i ∨ p.2 = i)).card := by
      congr 1
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, hneg⟩
        by_contra hcon
        apply hneg
        push_neg at hcon
        have hc1 := hcon hp
        obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := (mem_crossPairs_iff (σ := σ)).mp hp
        refine ⟨hc1.1, hc1.2, ?_, ?_⟩
        · intro h
          rw [h, hσ i] at hp1
          exact absurd hi (not_lt.mpr (le_of_lt hp1))
        · intro h
          rw [h, hσ i] at hp2
          exact absurd hi (not_lt.mpr (le_of_lt hp2))
      · rintro ⟨hp, h | h⟩
        · exact ⟨hp, fun hneg => hneg.1 h⟩
        · exact ⟨hp, fun hneg => hneg.2.1 h⟩
    rw [h1]
    exact hrest σ hσ i hi
  have hsplit : (crossPairs σ).card =
      ((crossPairs σ).filter (fun p => p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ σ i ∧ p.2 ≠ σ i)).card +
      ((crossPairs σ).filter (fun p => ¬ (p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ σ i ∧ p.2 ≠ σ i))).card :=
    (Finset.filter_card_add_filter_neg_card_eq_card _).symm
  have hcard : (crossPairs σ').card =
      ((crossPairs σ).filter (fun p => p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ σ i ∧ p.2 ≠ σ i)).card := by
    rw [show (crossPairs σ).filter (fun p => p.1 ≠ i ∧ p.2 ≠ i ∧ p.1 ≠ σ i ∧ p.2 ≠ σ i) =
        crossPairs σ' from Finset.ext fun p => by
          rw [Finset.mem_filter]
          exact (hpair p).symm]
  rw [← hcard, hmeet] at hsplit
  exact hsplit

end Det


namespace Det
namespace Pfsign

open Finset Equiv Matrix

/-- The sign of the block swap `Fin m ⊕ Fin m` is `(-1)^m`. -/
lemma sign_sumComm_int (m : ℕ) :
    (Equiv.Perm.sign (Equiv.sumComm (Fin m) (Fin m)) : ℤ) = (-1) ^ m := by
  have h := @Det.Det.Pfsign.sign_fpf_involution (m + m) m (by omega)
    (finSumFinEquiv.permCongr (Equiv.sumComm (Fin m) (Fin m)))
    (fun i => by
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      have h2 : Equiv.sumComm (Fin m) (Fin m)
          (Equiv.sumComm (Fin m) (Fin m) (finSumFinEquiv.symm i)) = finSumFinEquiv.symm i := by
        rcases finSumFinEquiv.symm i with a | b <;> rfl
      rw [h2, Equiv.apply_symm_apply])
    (fun i hi => by
      rw [Equiv.permCongr_apply] at hi
      have h2 := congrArg finSumFinEquiv.symm hi
      rw [Equiv.symm_apply_apply] at h2
      rcases hx : finSumFinEquiv.symm i with a | b
      · simp only [hx, Equiv.sumComm_apply, Sum.swap_inl] at h2
        exact absurd h2.symm (Sum.inl_ne_inr ·)
      · simp only [hx, Equiv.sumComm_apply, Sum.swap_inr] at h2
        exact absurd h2.symm (Sum.inr_ne_inl ·))
  rwa [Equiv.Perm.sign_permCongr] at h

/-- `det [[0, I], [I, 0]] = (-1)^m`. -/
lemma det_swap_blocks (m : ℕ) :
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)
      (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin m) ℤ)).det = (-1) ^ m := by
  have hmat : Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)
      (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin m) ℤ) =
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin m) ℤ)
        (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)).submatrix
        (Equiv.sumComm (Fin m) (Fin m)) id := by
    ext i j
    rcases i with a | a <;> rcases j with b | b <;>
      simp [Matrix.submatrix_apply, Matrix.fromBlocks]
  rw [hmat, Matrix.det_permute]
  have hone : (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin m) ℤ)
      (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂]
    simp
  rw [hone, mul_one, sign_sumComm_int]
  push_cast
  ring

/-- `det J = 1` for `J = [[0, I], [-I, 0]]`. -/
lemma det_J (m : ℕ) :
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)
      (-1) (0 : Matrix (Fin m) (Fin m) ℤ)).det = 1 := by
  have hfact : Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)
      (-1) (0 : Matrix (Fin m) (Fin m) ℤ) =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin m) ℤ)
        (0 : Matrix (Fin m) (Fin m) ℤ) (-1) *
        Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)
          (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin m) ℤ) := by
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [hfact, Matrix.det_mul]
  have hE : (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin m) ℤ)
      (0 : Matrix (Fin m) (Fin m) ℤ) (-1)).det = (-1) ^ m := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_neg, Matrix.det_one,
      Fintype.card_fin]
    simp
  have hP : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin m) (Fin m) ℤ)
      (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin m) ℤ)).det = (-1) ^ m :=
    det_swap_blocks m
  rw [hE, hP, ← pow_add]
  exact Even.neg_one_pow ⟨m, by ring⟩

/-- `det S(A) = det A * det A` for the symplectic embedding `S(A) = [[0, A], [-Aᵀ, 0]]`. -/
theorem det_symplecticEmbedding {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    Det.det (m + m) (Det.symplecticEmbedding A) = Det.det m A * Det.det m A := by
  show detRec (m + m) (Det.symplecticEmbedding A) = detRec m A * detRec m A
  rw [Det.det_eq_mathlib]
  have h1 : (Det.symplecticEmbedding A).det =
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) A (-Aᵀ) 0).det := by
    rw [Det.symplecticEmbedding, Matrix.det_reindex_self]
  rw [h1]
  set P : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ := Matrix.fromBlocks 0 1 1 0 with hP
  have hMP : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) A (-Aᵀ) 0) * P =
      Matrix.fromBlocks A 0 0 (-Aᵀ) := by
    rw [hP, Matrix.fromBlocks_multiply]
    simp
  have hPdet : P.det = (-1) ^ m := by
    rw [hP]
    exact det_swap_blocks m
  have hdet : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) A (-Aᵀ) 0).det * P.det =
      A.det * (-Aᵀ).det := by
    rw [← Matrix.det_mul, hMP, Matrix.det_fromBlocks_zero₂₁]
  rw [hPdet] at hdet
  rw [Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin] at hdet
  have he : (-1 : ℤ) ^ m * ((-1) ^ m) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨m, by ring⟩
  set s := (-1 : ℤ) ^ m with hs
  have h2 : A.det * (s * A.det) = s * (A.det * A.det) := by ring
  rw [h2] at hdet
  have h3 : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) A (-Aᵀ) 0).det =
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) A (-Aᵀ) 0).det * s * s := by
    rw [mul_assoc, he, mul_one]
  rw [h3, hdet]
  ring_nf
  rw [show s ^ 2 = 1 by rw [pow_two]; exact he, one_mul]
  rw [Det.det_eq_mathlib]
namespace Det

namespace PfDetSq

variable {n : ℕ}

lemma transpose_E (p q : Fin n) (s : ℤ) : (E n p q s)ᵀ = E n q p s := by
  ext i j
  simp only [Matrix.transpose_apply, E, eq_comm, and_comm]

/-- After `E q p s * (A * E p q s)` the entries of the block `{p,q}` are
`[[0, A p q], [A q p + s A p p, A q q + s A p q + (s A q p + s² A p p)]]`. -/
private lemma block_entries (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (p q : Fin n) (hpq : p ≠ q) (s : ℤ) :
    (E n q p s * (A * E n p q s)) p q = A p q ∧
    (E n q p s * (A * E n p q s)) q p = A q p + s * A p p ∧
    (E n q p s * (A * E n p q s)) p p = 0 ∧
    (E n q p s * (A * E n p q s)) q q =
      A q q + s * A p q + (s * A q p + s * (s * A p p)) := by
  have h0 : E n q p s * A = fun i j => if i = q then A q j + s * A p j else A i j :=
    E_mul_row n A p q hpq s
  have h2 := mul_E_column n (E n q p s * A) p q hpq s
  have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
  rw [← hA', h2]
  have e1 : (E n q p s * A) p q = A p q := by rw [h0]; simp [hpq]
  have e2 : (E n q p s * A) p p = 0 := by rw [h0]; simp [hpq, hA.1 p]
  have e3 : (E n q p s * A) q p = A q p + s * A p p := by rw [h0]; simp
  have e4 : (E n q p s * A) q q = A q q + s * A p q := by rw [h0]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (if q = q then (E n q p s * A) p q + s * (E n q p s * A) p p else _) = A p q
    rw [if_pos rfl, e1, e2]; ring
  · show (if p = q then _ else (E n q p s * A) q p) = A q p + s * A p p
    rw [if_neg hpq, e3]
  · show (if p = q then _ else (E n q p s * A) p p) = 0
    rw [if_neg hpq, e2]
  · show (if q = q then (E n q p s * A) q q + s * (E n q p s * A) q p else _) = _
    rw [if_pos rfl, e4, e3]
    ring

/-- Off the block `{p, q}` the operation `E q p s * (A * E p q s)` leaves `A` unchanged. -/
private lemma block_off (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i j : Fin n) (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
    (E n q p s * (A * E n p q s)) i j = A i j := by
  have h0 : E n q p s * A = fun i j => if i = q then A q j + s * A p j else A i j :=
    E_mul_row n A p q hpq s
  have h2 := mul_E_column n (E n q p s * A) p q hpq s
  have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
  rw [← hA', h2]
  simp [h0, hip, hiq, hjp, hjq]

/-- One elimination step: there is `s` such that `B = E q p s * (A * E p q s)` has the
block `{p,q}` equal to `[[0, A p q], [-A p q, 0]]` and agrees with `A` off it. -/
private lemma exists_canon_block (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (p q : Fin n) (hpq : p ≠ q) :
    ∃ (s : ℤ) (B : Matrix (Fin n) (Fin n) ℤ), IsAntisymmetric n B ∧
      B = E n q p s * (A * E n p q s) ∧
      B p q = A p q ∧ B q p = -A p q ∧ B p p = 0 ∧ B q q = 0 ∧
      (∀ i j : Fin n, i ≠ p → i ≠ q → j ≠ p → j ≠ q → B i j = A i j) := by
  have hpp0 : A p p = 0 := hA.1 p
  have hqq0 : A q q = 0 := hA.1 q
  have hsum : A p q + A q p = 0 := by
    have := hA.2 p q
    linarith
  by_cases hpq0 : A p q = 0
  · have hqp0 : A q p = 0 := by linarith
    have hone : E n q p (0 : ℤ) * (A * E n p q 0) = A := by
      have h1 : E n p q (0 : ℤ) = 1 := by
        ext i j
        by_cases h : i = p ∧ j = q
        · rw [E, if_pos h]
          rw [Matrix.one_apply_ne (by rintro rfl; exact hpq (h.1.symm.trans h.2))]
        · rw [E, if_neg h]
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg hij, Matrix.one_apply_ne hij]
      have h2 : E n q p (0 : ℤ) = 1 := by
        ext i j
        by_cases h : i = q ∧ j = p
        · rw [E, if_pos h]
          rw [Matrix.one_apply_ne (by rintro rfl; exact hpq (h.2.symm.trans h.1))]
        · rw [E, if_neg h]
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg hij, Matrix.one_apply_ne hij]
      rw [h1, h2, Matrix.mul_one, Matrix.one_mul]
    exact ⟨0, A, hA, hone.symm, rfl, by rw [hqp0, hpq0, neg_zero], hpp0, hqq0,
      fun i j _ _ _ _ => rfl⟩
  · refine ⟨-A q p / A p q,
      E n q p (-A q p / A p q) * (A * E n p q (-A q p / A p q)),
      (antisymmetric_row_column_ops n A hA p q hpq _).1, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(block_entries A hA p q hpq _).1]
    · rw [(block_entries A hA p q hpq _).2.1, hpp0, mul_zero, add_zero]
      linarith
    · exact (block_entries A hA p q hpq _).2.2.1
    · rw [(block_entries A hA p q hpq _).2.2.2, hpp0, hqq0]
      have hqp : A q p = -A p q := by linarith
      rw [hqp]
      ring
    · exact fun i j hip hiq hjp hjq => block_off A p q hpq _ i j hip hiq hjp hjq

/-- Reindexing an antisymmetric matrix along an order isomorphism keeps it
antisymmetric. -/
private lemma antisym_reindex (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (m : ℕ) (e : Fin m ≃ Fin n) : IsAntisymmetric m (A.submatrix e e) := by
  constructor
  · intro i
    exact hA.1 (e i)
  · intro i j
    exact hA.2 (e i) (e j)

/-- The diagonal of `canonicalEntry` vanishes. -/
private lemma canonicalEntry_diag (m : ℕ) (b : ℕ → ℤ) (i : Fin m) :
    canonicalEntry m b i i = 0 := by
  simp [canonicalEntry]

/-- `canonicalEntry` is skew. -/
private lemma canonicalEntry_skew (m : ℕ) (b : ℕ → ℤ) (i j : Fin m) :
    canonicalEntry m b i j + canonicalEntry m b j i = 0 := by
  unfold canonicalEntry
  rcases eq_or_ne i j with rfl | hij
  · simp [canonicalEntry]
  · have hji : j ≠ i := hij.symm
    rw [if_neg hji, if_neg hij]
    rcases eq_or_ne ((i : ℕ) / 2) ((j : ℕ) / 2) with h | h
    · rw [if_pos h, if_pos h.symm]
      rcases Nat.even_or_odd (i : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
        rcases Nat.even_or_odd (j : ℕ) with ⟨l, hl⟩ | ⟨l, hl⟩
      · -- both even: i and j have the same half, so they are equal
        have hi : (i : ℕ) % 2 = 0 := by omega
        have hj : (j : ℕ) % 2 = 0 := by omega
        rw [if_pos hi, if_pos hj]
        have : (i : ℕ) / 2 = (j : ℕ) / 2 := by omega
        rw [this]
        exact absurd (Fin.ext (by omega : (i : ℕ) = (j : ℕ))) hij
      · have hi : (i : ℕ) % 2 = 0 := by omega
        have hj : (j : ℕ) % 2 = 1 := by omega
        rw [if_pos hi, if_neg (by omega : ¬(j : ℕ) % 2 = 0)]
        have : (i : ℕ) / 2 = (j : ℕ) / 2 := by omega
        rw [this]
        ring
      · have hi : (i : ℕ) % 2 = 1 := by omega
        have hj : (j : ℕ) % 2 = 0 := by omega
        rw [if_neg (by omega : ¬(i : ℕ) % 2 = 0), if_pos hj]
        have : (i : ℕ) / 2 = (j : ℕ) / 2 := by omega
        rw [this]
        ring
      · have hi : (i : ℕ) % 2 = 1 := by omega
        have hj : (j : ℕ) % 2 = 1 := by omega
        rw [if_neg (by omega : ¬(i : ℕ) % 2 = 0),
          if_neg (by omega : ¬(j : ℕ) % 2 = 0)]
        have : (i : ℕ) / 2 = (j : ℕ) / 2 := by omega
        rw [this]
        exact absurd (Fin.ext (by omega : (i : ℕ) = (j : ℕ))) hij
    · rw [if_neg h, if_neg (Ne.symm h)]
      ring

private lemma isAntisymmetric_canonicalEntry (m : ℕ) (b : ℕ → ℤ) :
    IsAntisymmetric m (canonicalEntry m b) :=
  ⟨canonicalEntry_diag m b, canonicalEntry_skew m b⟩
/-- `E n a c s` is the identity with column `c` replaced. -/
private lemma E_updateCol (a c : Fin n) (hac : a ≠ c) (s : ℤ) :
    E n a c s = (1 : Matrix (Fin n) (Fin n) ℤ).updateCol c
      (fun i => if i = a then s else if i = c then 1 else 0) := by
  ext r t
  by_cases ht : t = c
  · rw [ht, Matrix.updateCol_self]
    by_cases hr : r = a
    · rw [hr]
      simp [if_pos rfl, E, hac]
    · rw [if_neg hr]
      by_cases hrc : r = c
      · rw [hrc]
        show E n a c s c c = (if c = c then (1 : ℤ) else 0)
        rw [if_pos rfl]
        simp [E]
        intro h
        exact absurd h.symm hac
      · rw [if_neg hrc]
        simp [E, hr, hrc]
  · rw [Matrix.updateCol_ne ht]
    by_cases hr : r = t
    · rw [hr]
      simp [E, ht]
    · simp [E, hr, ht]

/-- Elementary matrices have determinant one. -/
private lemma det_E (a c : Fin n) (hac : a ≠ c) (s : ℤ) : (E n a c s).det = 1 := by
  rw [E_updateCol a c hac s]
  have h := Matrix.det_updateCol_sum (A := (1 : Matrix (Fin n) (Fin n) ℤ)) c
    (fun k => if k = a then s else if k = c then 1 else 0)
  have hu : (fun i => if i = a then s else if i = c then 1 else 0) =
      fun k => ∑ i, (if i = a then s else if i = c then 1 else 0) •
        (1 : Matrix (Fin n) (Fin n) ℤ) k i := by
    funext k
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      rw [Matrix.one_apply_ne hik.symm, smul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hu, h, Matrix.det_one, smul_eq_mul, mul_one]
  rw [if_neg (Ne.symm hac), if_pos rfl]

/-- Row and column operations by elementary matrices do not change the
determinant. -/
private lemma det_E_op (A B : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (hB : B = E n q p s * (A * E n p q s)) : B.det = A.det := by
  subst hB
  rw [Matrix.det_mul, Matrix.det_mul, det_E p q hpq s, det_E q p hpq.symm s, one_mul, mul_one]
/-- The determinant of `[[0, D], [-D, 0]]` is `(det D)^2`. -/
private lemma det_block_zero (D : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℤ) D (-D) 0).det = D.det * D.det := by
  set X := Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℤ) D (-D) 0 with hX
  set U := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) (0 : Matrix (Fin n) (Fin n) ℤ)
    (1 : Matrix (Fin n) (Fin n) ℤ) (1 : Matrix (Fin n) (Fin n) ℤ) with hU
  set Y := Matrix.fromBlocks D D (-D) 0 with hY
  set Z := Matrix.fromBlocks D D (0 : Matrix (Fin n) (Fin n) ℤ) D with hZ
  have hUd : U.det = 1 := by
    rw [hU, Matrix.det_fromBlocks_zero₁₂ (A := (1 : Matrix (Fin n) (Fin n) ℤ))
      (C := (1 : Matrix (Fin n) (Fin n) ℤ)) (D := (1 : Matrix (Fin n) (Fin n) ℤ)),
      Matrix.det_one, one_mul]
  have h1 : X * U = Y := by
    rw [hX, hU, hY, Matrix.fromBlocks_multiply]
    simp
  have h2 : U * Y = Z := by
    rw [hU, hY, hZ, Matrix.fromBlocks_multiply]
    simp
  have e1 : X.det = (X * U).det := by
    rw [Matrix.det_mul, hUd, mul_one]
  have e2 : (X * U).det = Y.det := by rw [h1]
  have e3 : Y.det = (U * Y).det := by
    rw [Matrix.det_mul, hUd, one_mul]
  have e4 : (U * Y).det = Z.det := by rw [h2]
  rw [e1, e2, e3, e4, hZ, Matrix.det_fromBlocks_zero₂₁]

/-- The determinant of the `b`-block matrix is `(∏ b)^2`. -/
private lemma det_blockAntisymmetric (m : ℕ) (b : Fin m → ℤ) :
    (blockAntisymmetric m b).det = (∏ i : Fin m, b i) ^ 2 := by
  rw [blockAntisymmetric, Matrix.det_reindex_self]
  rw [show Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal b)
      (-Matrix.diagonal b) (0 : Matrix (Fin m) (Fin m) ℤ) =
      Matrix.fromBlocks 0 (Matrix.diagonal b) (-(Matrix.diagonal b)) 0 from rfl]
  rw [det_block_zero, Matrix.det_diagonal]
  ring

end PfDetSq

end Det


namespace Det

open Finset Equiv Matrix

/-- The product over the arcs of `σ` reindexes along `e`, picking up the orientation
sign of the flipped arcs. -/
lemma prod_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (e : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i)
    (hfp : ∀ i, σ i ≠ i) :
    ∏ i ∈ Finset.univ.filter (fun i => i < σ i), A (e i) (e (σ i)) =
      (-1 : ℤ) ^ flipNum e σ *
        ∏ x ∈ Finset.univ.filter (fun x => x < (e * σ * e⁻¹) x), A x ((e * σ * e⁻¹) x) := by
  set τ := e * σ * e⁻¹ with hτ
  have hτapply : ∀ y, τ (e y) = e (σ y) := by
    intro y
    rw [hτ]
    show e (σ (e⁻¹ (e y))) = e (σ y)
    rw [show e⁻¹ (e y) = y from Equiv.symm_apply_apply e y]
  have hτinv : ∀ i, τ (τ i) = i := by
    intro i
    show (e * σ * e⁻¹) ((e * σ * e⁻¹) i) = i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [show e⁻¹ (e (σ (e⁻¹ i))) = σ (e⁻¹ i) from Equiv.symm_apply_apply e _]
    rw [hσ]
    exact Equiv.apply_symm_apply e i
  have hτfp : ∀ i, τ i ≠ i := by
    intro i hi
    rw [hτ] at hi
    apply hfp (e⁻¹ i)
    have h4 : (e * σ * e⁻¹) i = e (σ (e⁻¹ i)) := rfl
    rw [h4] at hi
    exact e.injective (hi.trans (Equiv.apply_symm_apply e i).symm)
  set S1 : Finset (Fin n) := Finset.univ.filter (fun x => e⁻¹ x < σ (e⁻¹ x)) with hS1
  set P : Finset (Fin n) := Finset.univ.filter (fun x => x < τ x) with hP
  set N : Finset (Fin n) := S1.filter (fun x => τ x < x) with hN
  -- step 1: reindex the source arcs by `e`
  have hbij : ∏ i ∈ Finset.univ.filter (fun i => i < σ i), A (e i) (e (σ i)) =
      ∏ x ∈ S1, A x (τ x) := by
    refine Finset.prod_bij' (fun i _ => e i) (fun x _ => e⁻¹ x) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [hS1, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [show e⁻¹ (e i) = i from Equiv.symm_apply_apply e i]
      exact hi.2
    · intro x hx
      rw [hS1, Finset.mem_filter] at hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hx.2⟩
    · intro i hi
      exact Equiv.symm_apply_apply e i
    · intro x hx
      exact Equiv.apply_symm_apply e x
    · intro i hi
      rw [hτapply]
  -- the two pieces of `S1`
  have hS1P : S1.filter (fun x => x < τ x) = P.filter (fun x => x ∈ S1) := by
    ext x
    simp only [Finset.mem_filter, hP, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint (S1.filter (fun x => x < τ x)) N := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact absurd h1.2 (not_lt.mpr h2.2.le)
  have hunion : S1.filter (fun x => x < τ x) ∪ N = S1 := by
    rw [hN]
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy x (τ x) with h' | h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact absurd h'.symm (hτfp x)
      · exact Or.inr ⟨h, h'⟩
  set Nτ : Finset (Fin n) := N.image τ with hNτ
  have hinjN : ∀ a ∈ N, ∀ b ∈ N, τ a = τ b → a = b := by
    intro a _ b _ h
    rw [← hτinv a, ← hτinv b, h]
  have hNinv : Nτ = P.filter (fun x => x ∉ S1) := by
    rw [hNτ]
    ext y
    constructor
    · intro hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hN, Finset.mem_filter] at hx
      obtain ⟨hxS, hxlt⟩ := hx
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hP, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hτinv]; exact hxlt⟩
      · intro h
        rw [hS1, Finset.mem_filter] at h hxS
        obtain ⟨-, hlt⟩ := h
        obtain ⟨-, hltS⟩ := hxS
        have h1 : e⁻¹ (τ x) = σ (e⁻¹ x) := by rw [hτ]; simp
        rw [h1, hσ] at hlt
        exact absurd hlt (not_lt.mpr (le_of_lt hltS))
    · intro hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hyP, hyS⟩ := hy
      have hy1 : y < τ y := by
        have h := hyP
        rw [hP, Finset.mem_filter] at h
        exact h.2
      rw [Finset.mem_image]
      refine ⟨τ y, ?_, hτinv y⟩
      rw [hN, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · -- τ y ∈ S1
        rw [hS1, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : e⁻¹ (τ y) = σ (e⁻¹ y) := by
          rw [hτ]
          simp
        rw [h1, hσ]
        have hnot : ¬ (e⁻¹ y < σ (e⁻¹ y)) := by
          intro h
          exact hyS (by rw [hS1, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)
        have hne : σ (e⁻¹ y) ≠ e⁻¹ y := fun h => hfp (e⁻¹ y) h
        exact lt_of_le_of_ne (not_lt.mp hnot) hne
      · rw [hτinv]
        exact hy1
  have hunionP : S1.filter (fun x => x < τ x) ∪ Nτ = P := by
    rw [hNinv, hS1P]
    exact Finset.filter_union_filter_neg_eq (fun x => x ∈ S1) P
  have hdisjP : Disjoint (S1.filter (fun x => x < τ x)) Nτ := by
    rw [hNinv, Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact h2.2 h1.1
  -- the sign flip on `N`
  have hNprod : ∏ x ∈ N, A x (τ x) = (-1 : ℤ) ^ N.card * ∏ y ∈ Nτ, A y (τ y) := by
    rw [hNτ, Finset.prod_image hinjN]
    have hterm : ∀ x ∈ N, A x (τ x) = (-1 : ℤ) * A (τ x) (τ (τ x)) := by
      intro x hx
      rw [hτinv]
      have h := hA.2 x (τ x)
      linarith
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
  -- the two pieces of the conjugated product
  have hprodP : ∏ y ∈ P, A y (τ y) =
      (∏ x ∈ S1.filter (fun x => x < τ x), A x (τ x)) * ∏ y ∈ Nτ, A y (τ y) := by
    rw [← hunionP, Finset.prod_union hdisjP]
  have hunionProd : ∏ x ∈ S1, A x (τ x) =
      (∏ x ∈ S1.filter (fun x => x < τ x), A x (τ x)) * ∏ x ∈ N, A x (τ x) := by
    have h := Finset.prod_union (f := fun x => A x (τ x)) hdisj
    rw [hunion] at h
    exact h
  -- `N` is the flipped set of arcs, so it has `flipNum` elements
  have hNFe : N = (Finset.univ.filter (fun i => i < σ i ∧ e (σ i) < e i)).image e := by
    ext x
    constructor
    · intro hx
      rw [hN, Finset.mem_filter] at hx
      obtain ⟨hxS, hxlt⟩ := hx
      rw [hS1, Finset.mem_filter] at hxS
      obtain ⟨-, hxS⟩ := hxS
      rw [Finset.mem_image]
      refine ⟨e⁻¹ x, ?_, Equiv.apply_symm_apply e x⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact hxS
      · have h1 : τ x = e (σ (e⁻¹ x)) := by rw [hτ]; simp
        rw [← h1]
        rw [show e (e⁻¹ x) = x from Equiv.apply_symm_apply e x]
        exact hxlt
    · intro hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_filter] at hi
      obtain ⟨-, hi1, hi2⟩ := hi
      rw [hN, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hS1, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa using hi1⟩
      · rw [hτapply]
        exact hi2
  have hflip : flipNum e σ = N.card := by
    rw [flipNum, hNFe, Finset.card_image_of_injective _ e.injective]
  show ∏ i ∈ Finset.univ.filter (fun i => i < σ i), A (e i) (e (σ i)) =
      (-1 : ℤ) ^ flipNum e σ *
        ∏ x ∈ Finset.univ.filter (fun x => x < (e * σ * e⁻¹) x), A x ((e * σ * e⁻¹) x)
  calc ∏ i ∈ Finset.univ.filter (fun i => i < σ i), A (e i) (e (σ i))
      = ∏ x ∈ S1, A x (τ x) := hbij
    _ = (∏ x ∈ S1.filter (fun x => x < τ x), A x (τ x)) * ∏ x ∈ N, A x (τ x) :=
        hunionProd
    _ = (∏ x ∈ S1.filter (fun x => x < τ x), A x (τ x)) *
          ((-1 : ℤ) ^ N.card * ∏ y ∈ Nτ, A y (τ y)) := by rw [hNprod]
    _ = (-1 : ℤ) ^ N.card * ((∏ x ∈ S1.filter (fun x => x < τ x), A x (τ x)) *
          ∏ y ∈ Nτ, A y (τ y)) := by ring
    _ = (-1 : ℤ) ^ N.card * ∏ y ∈ P, A y (τ y) := by rw [hprodP]
    _ = (-1 : ℤ) ^ flipNum e σ * ∏ x ∈ P, A x (τ x) := by rw [hflip]
    _ = (-1 : ℤ) ^ flipNum e σ *
          ∏ x ∈ Finset.univ.filter (fun x => x < (e * σ * e⁻¹) x), A x ((e * σ * e⁻¹) x) := by
        rw [hτ, hP]
namespace Det

namespace PfCanon

variable {n : ℕ}

lemma canonicalEntry_shift (m : ℕ) (b : ℕ → ℤ) (i j : Fin m) :
    canonicalEntry (m + 2) b ⟨i + 2, by omega⟩ ⟨j + 2, by omega⟩ =
      canonicalEntry m (fun k => b (k + 1)) i j := by
  unfold canonicalEntry
  have h2i : ((⟨i + 2, by omega⟩ : Fin (m + 2)) : ℕ) = (i : ℕ) + 2 := rfl
  have h2j : ((⟨j + 2, by omega⟩ : Fin (m + 2)) : ℕ) = (j : ℕ) + 2 := rfl
  rw [h2i, h2j]
  have hdiv : ∀ x : ℕ, (x + 2) / 2 = x / 2 + 1 := fun x => by omega
  have hmod : ∀ x : ℕ, (x + 2) % 2 = x % 2 := fun x => by omega
  rw [hdiv, hdiv]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg (show ¬ (⟨(i:ℕ)+2, _⟩ : Fin (m+2)) = ⟨(j:ℕ)+2, _⟩ from fun h => hij (Fin.ext (by simp at h; omega))),
      if_neg hij]
    by_cases h : (i : ℕ) / 2 = (j : ℕ) / 2
    · rw [if_pos (by omega : (i:ℕ)/2+1 = (j:ℕ)/2+1), if_pos h]
      by_cases hi : (i : ℕ) % 2 = 0
      · rw [hmod, if_pos hi]
      · rw [hmod, if_neg hi]
    · rw [if_neg (by omega : ¬ ((i:ℕ)/2+1) = ((j:ℕ)/2+1)), if_neg h]

lemma canonicalEntry_block (m : ℕ) (b : ℕ → ℤ) (j : ℕ) (hj : 2 * j + 1 < m) :
    (∀ h : 2 * j < m,
      canonicalEntry m b ⟨2 * j, h⟩ ⟨2 * j + 1, hj⟩ = b j) ∧
    (∀ h : 2 * j < m,
      canonicalEntry m b ⟨2 * j + 1, hj⟩ ⟨2 * j, h⟩ = -b j) := by
  constructor
  · intro h
    unfold canonicalEntry
    show (if (⟨2 * j, h⟩ : Fin m) = ⟨2 * j + 1, hj⟩ then 0
      else if (2 * j) / 2 = (2 * j + 1) / 2 then
        if (2 * j) % 2 = 0 then b ((2 * j) / 2) else -b ((2 * j) / 2) else 0) = b j
    rw [if_neg (by simp), if_pos (by omega : (2 * j) / 2 = (2 * j + 1) / 2)]
    rw [if_pos (by omega : (2 * j) % 2 = 0)]
    rw [show (2 * j) / 2 = j from by omega]
  · intro h
    unfold canonicalEntry
    show (if (⟨2 * j + 1, hj⟩ : Fin m) = ⟨2 * j, h⟩ then 0
      else if (2 * j + 1) / 2 = (2 * j) / 2 then
        if (2 * j + 1) % 2 = 0 then b ((2 * j + 1) / 2) else -b ((2 * j + 1) / 2) else 0) = -b j
    rw [if_neg (by simp), if_pos (by omega : (2 * j + 1) / 2 = (2 * j) / 2)]
    rw [if_neg (by omega : ¬ (2 * j + 1) % 2 = 0)]
    rw [show (2 * j + 1) / 2 = j from by omega]
namespace Det

namespace PfFin

/-- `finSumFinEquiv` on the left summand is `Fin.castAdd`. -/
lemma finSumFinEquiv_inl {m t : ℕ} (a : Fin m) :
    finSumFinEquiv (Sum.inl a) = Fin.castAdd t a := rfl

/-- `finSumFinEquiv` on the right summand is `Fin.natAdd`. -/
lemma finSumFinEquiv_inr {m t : ℕ} (b : Fin t) :
    finSumFinEquiv (Sum.inr b) = Fin.natAdd m b := rfl

end PfFin

end Det

end PfCanon

end Det

end Det

end Pfsign
end Det

open Det Matrix
namespace Det
namespace Pfsign

variable {m n : ℕ}

lemma inl_val (a : Fin (m+1)) : ((finSumFinEquiv (Sum.inl a) : Fin ((m+1)+(m+1))) : ℕ) = a := by
  rw [finSumFinEquiv_apply_left]
  exact Fin.coe_castAdd (m+1) a
lemma inr_val (b : Fin (m+1)) : ((finSumFinEquiv (Sum.inr b) : Fin ((m+1)+(m+1))) : ℕ) = (m+1) + b := by
  rw [finSumFinEquiv_apply_right]
  exact Fin.coe_natAdd (m+1) b
lemma inr_ne_zero (b : Fin (m+1)) : ((finSumFinEquiv (Sum.inr b) : Fin ((m+1)+(m+1))) : ℕ) ≠ 0 := by
  rw [inr_val]; omega
lemma inl_ne_zero (a : Fin (m+1)) (ha : a ≠ 0) : ((finSumFinEquiv (Sum.inl a) : Fin ((m+1)+(m+1))) : ℕ) ≠ 0 := by
  rw [inl_val]; exact fun h => ha (Fin.ext h)
lemma inl_zero : (finSumFinEquiv (Sum.inl (0 : Fin (m+1))) : Fin ((m+1)+(m+1))) = 0 := rfl

lemma row0_inl (A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (a : Fin (m+1)) :
    (Det.symplecticEmbedding A) (0 : Fin ((m+1)+(m+1))) (finSumFinEquiv (Sum.inl a)) = 0 := by
  rw [show (0 : Fin ((m+1)+(m+1))) = finSumFinEquiv (Sum.inl (0 : Fin (m+1))) from rfl]
  rw [← Det.Pfsign.symBlock_eq_symplecticEmbedding, Det.Pfsign.symBlock_apply]
  rfl
lemma row0_inr (A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (b : Fin (m+1)) :
    (Det.symplecticEmbedding A) (0 : Fin ((m+1)+(m+1))) (finSumFinEquiv (Sum.inr b)) = A 0 b := by
  rw [show (0 : Fin ((m+1)+(m+1))) = finSumFinEquiv (Sum.inl (0 : Fin (m+1))) from rfl]
  rw [← Det.Pfsign.symBlock_eq_symplecticEmbedding, Det.Pfsign.symBlock_apply]
  rfl

lemma sum_univ_fin_add {a b : ℕ} (f : Fin (a + b) → ℤ) :
    ∑ j : Fin (a + b), f j = ∑ x : Fin a ⊕ Fin b, f (finSumFinEquiv x) := by
  rw [← finSumFinEquiv.sum_comp]

/-- Sum over `Fin ((m+1)+(m+1))` of a function vanishing on the `inl` block. -/
lemma sum_inr_of_zero_inl (m : ℕ) (F : Fin ((m+1)+(m+1)) → ℤ)
    (h : ∀ a : Fin (m+1), F (finSumFinEquiv (Sum.inl a)) = 0) :
    ∑ j : Fin ((m+1)+(m+1)), F j = ∑ b : Fin (m+1), F (finSumFinEquiv (Sum.inr b)) := by
  rw [sum_univ_fin_add (a := m+1) (b := m+1) F]
  rw [Fintype.sum_sum_type]
  have hleft : (∑ a : Fin (m+1), F (finSumFinEquiv (Sum.inl a))) = 0 := by
    apply Finset.sum_eq_zero; intro a _; exact h a
  rw [hleft, zero_add]

end Pfsign
end Det

namespace Det
namespace Pfsign

/-- Row-`0` expansion of `pf(S A)`, with only the `inr` terms surviving. -/
lemma pf_symplectic_row0 (m : ℕ) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) :
    Det.pfaffian ((m+1) + (m+1)) (Det.symplecticEmbedding A) =
      - ∑ b : Fin (m+1),
        (-1 : ℤ) ^ ((m+1) + b : ℕ) * A 0 b *
          Det.pfaffian ((m+1) + (m+1) - 2) (Det.deleteIJ (Det.symplecticEmbedding A) (0 : Fin ((m+1)+(m+1))) (finSumFinEquiv (Sum.inr b)) (by
            intro h
            have h1 := congrArg Fin.val h
            have h2 : ((finSumFinEquiv (Sum.inr b) : Fin ((m+1)+(m+1))) : ℕ) = (m+1) + b := by
              rw [finSumFinEquiv_apply_right]; exact Fin.coe_natAdd (m+1) b
            rw [h2] at h1
            simp only [Fin.val_zero] at h1
            have hb := b.isLt
            omega)) := by
  have hA : Det.IsAntisymmetric ((m+1) + (m+1)) (Det.symplecticEmbedding A) := by
    rw [← Det.Pfsign.symBlock_eq_symplecticEmbedding]
    exact Det.Pfsign.symBlock_antisym A
  rw [Det.Pfsign.pfaffian_row_zero (by omega) _ hA]
  congr 1
  let F : Fin ((m+1)+(m+1)) → ℤ := fun j =>
    if h : (j : ℕ) = 0 then 0
    else (-1 : ℤ) ^ (j : ℕ) * (Det.symplecticEmbedding A) (0 : Fin ((m+1)+(m+1))) j *
      Det.pfaffian ((m+1) + (m+1) - 2) (Det.deleteIJ (Det.symplecticEmbedding A) (0 : Fin ((m+1)+(m+1))) j (by
        intro h
        have h1 := congrArg Fin.val h
        simp only [Fin.val_zero] at h1
        have hb := j.isLt
        omega))
  have hgoal : ∑ j : Fin ((m+1)+(m+1)), F j = ∑ b : Fin (m+1),
      (-1 : ℤ) ^ ((m+1) + b : ℕ) * A 0 b *
        Det.pfaffian ((m+1) + (m+1) - 2) (Det.deleteIJ (Det.symplecticEmbedding A) (0 : Fin ((m+1)+(m+1))) (finSumFinEquiv (Sum.inr b)) (by
          intro h
          have h1 := congrArg Fin.val h
          have h2 : ((finSumFinEquiv (Sum.inr b) : Fin ((m+1)+(m+1))) : ℕ) = (m+1) + b := by
            rw [finSumFinEquiv_apply_right]; exact Fin.coe_natAdd (m+1) b
          rw [h2] at h1
          simp only [Fin.val_zero] at h1
          have hb := b.isLt
          omega)) := by
    have hside : ∀ a : Fin (m+1), F (finSumFinEquiv (Sum.inl a)) = 0 := by
      intro a
      show (if h : ((finSumFinEquiv (Sum.inl a) : Fin ((m+1)+(m+1))) : ℕ) = 0 then 0
      else (-1 : ℤ) ^ ((finSumFinEquiv (Sum.inl a) : Fin ((m+1)+(m+1))) : ℕ) *
        (Det.symplecticEmbedding A) (0 : Fin ((m+1)+(m+1))) (finSumFinEquiv (Sum.inl a)) *
        Det.pfaffian ((m+1) + (m+1) - 2) (Det.deleteIJ (Det.symplecticEmbedding A) (0 : Fin ((m+1)+(m+1))) (finSumFinEquiv (Sum.inl a)) (by
          intro h
          have h1 := congrArg Fin.val h
          have h2 : ((finSumFinEquiv (Sum.inl a) : Fin ((m+1)+(m+1))) : ℕ) = a := by
            rw [finSumFinEquiv_apply_left]; exact Fin.coe_castAdd (m+1) a
          rw [h2] at h1
          simp only [Fin.val_zero] at h1
          omega))) = 0
      by_cases ha : ((finSumFinEquiv (Sum.inl a) : Fin ((m+1)+(m+1))) : ℕ) = 0
      · rw [dif_pos ha]
      · rw [dif_neg ha, row0_inl]
        ring
    rw [sum_inr_of_zero_inl m F hside]
    apply Finset.sum_congr rfl
    intro b _
    show (if h : ((finSumFinEquiv (Sum.inr b) : Fin ((m+1)+(m+1))) : ℕ) = 0 then 0
      else (-1 : ℤ) ^ ((finSumFinEquiv (Sum.inr b) : Fin ((m+1)+(m+1))) : ℕ) *
        (Det.symplecticEmbedding A) (0 : Fin ((m+1)+(m+1))) (finSumFinEquiv (Sum.inr b)) *
        Det.pfaffian ((m+1) + (m+1) - 2) (Det.deleteIJ (Det.symplecticEmbedding A) (0 : Fin ((m+1)+(m+1))) (finSumFinEquiv (Sum.inr b)) (by
          intro h
          have h1 := congrArg Fin.val h
          have h2 : ((finSumFinEquiv (Sum.inr b) : Fin ((m+1)+(m+1))) : ℕ) = (m+1) + b := by
            rw [finSumFinEquiv_apply_right]; exact Fin.coe_natAdd (m+1) b
          rw [h2] at h1
          simp only [Fin.val_zero] at h1
          have hb := b.isLt
          omega))) = _
    rw [dif_neg (inr_ne_zero b), row0_inr]
    have hexp : ((finSumFinEquiv (Sum.inr b) : Fin ((m+1)+(m+1))) : ℕ) = (m+1) + (b : ℕ) := inr_val b
    rw [show (-1 : ℤ) ^ ((finSumFinEquiv (Sum.inr b) : Fin ((m+1)+(m+1))) : ℕ) = (-1 : ℤ) ^ ((m+1) + (b : ℕ)) from by rw [hexp]]
  exact hgoal

end Pfsign
end Det

namespace Det
open Finset Matrix
namespace Pfsign
variable {m : ℕ}


lemma val_succAbove {n : ℕ} (p : Fin (n+1)) (i : Fin n) :
    ((p.succAbove i : Fin (n+1)) : ℕ) =
      if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rw [Fin.succAbove]
  by_cases h : (i : ℕ) < (p : ℕ)
  · rw [if_pos (Fin.lt_def.mpr h), if_pos h]
    rfl
  · rw [if_neg (fun hh => h (Fin.lt_def.mp hh)), if_neg h]
    simp only [Fin.val_succ]

lemma val_succAbove_zero (m : ℕ) (y : Fin ((m+1)+m)) :
    ((Fin.succAbove (0 : Fin ((m+1)+(m+1))) y : Fin ((m+1)+(m+1))) : ℕ) = (y : ℕ) + 1 := by
  have h := val_succAbove (p := (0 : Fin ((m+1)+(m+1)))) (i := y)
  simp only [Fin.val_zero] at h
  rw [h, if_neg (by omega)]

lemma predAbove_zero_inr_val (m : ℕ) (b : Fin (m+1)) :
    ((Fin.predAbove (0 : Fin ((m+1)+m)) (finSumFinEquiv (m := m+1) (n := m+1) (Sum.inr b) : Fin ((m+1)+m+1)) : Fin ((m+1)+m)) : ℕ) = m + b := by
  haveI : NeZero ((m+1) + m) := ⟨by omega⟩
  have hne : (finSumFinEquiv (m := m+1) (n := m+1) (Sum.inr b) : Fin ((m+1)+m+1)) ≠ 0 := by
    intro h
    have h1 : ((finSumFinEquiv (m := m+1) (n := m+1) (Sum.inr b) : Fin ((m+1)+m+1)) : ℕ) = (m+1) + b := by
      simp only [finSumFinEquiv_apply_right, Fin.coe_natAdd]
    have h2 : ((0 : Fin ((m+1)+m+1)) : ℕ) = 0 := rfl
    rw [h, h2] at h1
    omega
  rw [Fin.predAbove_zero_of_ne_zero hne, Fin.coe_pred]
  have h1 : ((finSumFinEquiv (m := m+1) (n := m+1) (Sum.inr b) : Fin ((m+1)+m+1)) : ℕ) = (m+1) + b := by
    simp only [finSumFinEquiv_apply_right, Fin.coe_natAdd]
  omega

lemma finSumFinEquiv_symm_val {a b : ℕ} (z : Fin (a+b)) :
    (finSumFinEquiv (m := a) (n := b)).symm z =
      if h : (z : ℕ) < a then Sum.inl (⟨z, h⟩ : Fin a)
      else Sum.inr (⟨z - a, by omega⟩ : Fin b) := by
  induction z using Fin.addCases with
  | left y =>
    have hy : ((Fin.castAdd b y : Fin (a+b)) : ℕ) < a := y.isLt
    rw [dif_pos hy, finSumFinEquiv_symm_apply_castAdd]
    congr 1
  | right y =>
    have hy : ¬ (((Fin.natAdd a y : Fin (a+b))) : ℕ) < a := by
      simp only [Fin.coe_natAdd]; omega
    rw [dif_neg hy, finSumFinEquiv_symm_apply_natAdd]
    congr 1
    exact Fin.ext (by simp only [Fin.val_mk, Fin.coe_natAdd]; omega)

-- LHS value computation
lemma lhs_val (M : ℕ) (b : Fin (M+2)) (x : Fin ((M+2)+(M+2)-2)) :
    ((delIdx (0 : Fin ((M+2)+(M+2)))
      (finSumFinEquiv (m := M+2) (n := M+2) (Sum.inr b)) x : Fin ((M+2)+(M+2))) : ℕ) =
      (if (x : ℕ) < (M+1) + (b : ℕ) then (x : ℕ) else (x : ℕ) + 1) + 1 := by
  have hjv : ((finSumFinEquiv (m := M+2) (n := M+2) (Sum.inr b) : Fin ((M+2)+(M+2))) : ℕ) = (M+2) + b := by
    rw [finSumFinEquiv_apply_right]; exact Fin.coe_natAdd (M+2) b
  have hp : ((delQ (0 : Fin ((M+2)+(M+2)))
      (finSumFinEquiv (m := M+2) (n := M+2) (Sum.inr b))).val) = M + 1 + (b : ℕ) := by
    rw [delQ_val]
    simp only [Fin.val_zero]
    split_ifs <;> omega
  show ((Fin.succAbove (0 : Fin ((M+2)+(M+2)))
    ((delQ (0 : Fin ((M+2)+(M+2))) (finSumFinEquiv (m := M+2) (n := M+2) (Sum.inr b))).succAbove x) : Fin ((M+2)+(M+2))) : ℕ) = _
  rw [val_succAbove_zero (m := M+1)]
  rw [val_succAbove (p := delQ (0 : Fin ((M+2)+(M+2)))
    (finSumFinEquiv (m := M+2) (n := M+2) (Sum.inr b))) (i := x), hp]

-- RHS value computation
lemma rhs_val (M : ℕ) (b : Fin (M+2)) (x : Fin ((M+2)+(M+2)-2)) :
    ((finSumFinEquiv (m := M+2) (n := M+2)
        (Sum.map (Fin.succAbove (0 : Fin (M+2))) (Fin.succAbove b)
          (finSumFinEquiv (m := M+1) (n := M+1).symm
            (finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1)) x))) : Fin ((M+2)+(M+2))) : ℕ) =
      (if (x : ℕ) < (M+1) + (b : ℕ) then (x : ℕ) else (x : ℕ) + 1) + 1 := by
  have hval : ((finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1)) x : Fin ((M+1)+(M+1))) : ℕ) = (x : ℕ) := by
    simp only [finCongr_apply, Fin.coe_cast]
  have hsplit := finSumFinEquiv_symm_val (a := M+1) (b := M+1) (finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1)) x)
  rw [hsplit]
  have hxlt := x.isLt
  by_cases h1 : (x : ℕ) < M + 1
  · rw [dif_pos (by omega), Sum.map_inl, finSumFinEquiv_apply_left, Fin.coe_castAdd]
    show ((Fin.succAbove (0 : Fin (M+2)) ⟨_, by omega⟩ : Fin (M+2)) : ℕ) = _
    rw [val_succAbove, Fin.val_zero, if_neg (by omega)]
    rw [if_pos (by omega : (x:ℕ) < (M+1) + (b:ℕ))]
    simp only [Fin.val_mk]
    rw [hval]
  · rw [dif_neg (by omega), Sum.map_inr, finSumFinEquiv_apply_right, Fin.coe_natAdd]
    show ((M+2) + ((Fin.succAbove b ⟨_, by omega⟩ : Fin (M+2)) : ℕ)) = _
    rw [val_succAbove]
    simp only [Fin.val_mk]
    rw [hval]
    by_cases h2 : (x : ℕ) - (M+1) < (b : ℕ)
    · rw [if_pos h2, if_pos (by omega : (x:ℕ) < (M+1) + (b:ℕ))]
      omega
    · rw [if_neg h2, if_neg (by omega : ¬ (x:ℕ) < (M+1) + (b:ℕ))]
      omega

lemma delEmbI_val (M : ℕ) (b : Fin (M+2)) (x : Fin ((M+2)+(M+2)-2)) :
    ((delIdx (0 : Fin ((M+2)+(M+2)))
      (finSumFinEquiv (m := M+2) (n := M+2) (Sum.inr b)) x : Fin ((M+2)+(M+2))) : ℕ) =
    ((finSumFinEquiv (m := M+2) (n := M+2)
        (Sum.map (Fin.succAbove (0 : Fin (M+2))) (Fin.succAbove b)
          (finSumFinEquiv (m := M+1) (n := M+1).symm
            (finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1)) x)))) : ℕ) := by
  rw [lhs_val, rhs_val]

lemma delEmbI_eq (M : ℕ) (b : Fin (M+2)) (x : Fin ((M+2)+(M+2)-2)) :
    delIdx (0 : Fin ((M+2)+(M+2)))
      (finSumFinEquiv (m := M+2) (n := M+2) (Sum.inr b)) x =
    finSumFinEquiv (m := M+2) (n := M+2)
        (Sum.map (Fin.succAbove (0 : Fin (M+2))) (Fin.succAbove b)
          (finSumFinEquiv (m := M+1) (n := M+1).symm
            (finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1)) x))) := by
  apply Fin.ext
  rw [delEmbI_val]

end Pfsign
end Det

namespace Det
open Finset Matrix
namespace Pfsign
variable {m : ℕ}

lemma deleteIJ_symplectic (M : ℕ) (A : Matrix (Fin (M+2)) (Fin (M+2)) ℤ) (b : Fin (M+2)) :
    Det.deleteIJ (Det.symplecticEmbedding A) (0 : Fin ((M+2)+(M+2))) (finSumFinEquiv (Sum.inr b))
      (fun h => by
        have h1 := congrArg Fin.val h
        have h2 : ((finSumFinEquiv (Sum.inr b) : Fin ((M+2)+(M+2))) : ℕ) = (M+2) + b := by
          rw [finSumFinEquiv_apply_right]; exact Fin.coe_natAdd (M+2) b
        rw [h2] at h1
        simp only [Fin.val_zero] at h1
        have hb := b.isLt
        omega) =
    (Det.symplecticEmbedding (A.submatrix (Fin.succAbove (0 : Fin (M+2))) (Fin.succAbove b))).submatrix
      (finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1)))
      (finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1))) := by
  rw [Det.deleteIJ.eq_def]
  simp only [Fin.val_zero]
  rw [Matrix.submatrix_submatrix]
  ext x y
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
  show Det.symplecticEmbedding A
    (delIdx (0 : Fin ((M+2)+(M+2))) (finSumFinEquiv (m := M+2) (n := M+2) (Sum.inr b)) x)
    (delIdx (0 : Fin ((M+2)+(M+2))) (finSumFinEquiv (m := M+2) (n := M+2) (Sum.inr b)) y) =
    Det.symplecticEmbedding (A.submatrix (Fin.succAbove (0 : Fin (M+2))) (Fin.succAbove b)) ((finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1))) x) ((finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1))) y)
  rw [delEmbI_eq M b x, delEmbI_eq M b y]
  set u := finSumFinEquiv.symm (finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1)) x)
  set v := finSumFinEquiv.symm (finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1)) y)
  have hx : finSumFinEquiv (m := M+1) (n := M+1) u = finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1)) x :=
    Equiv.apply_symm_apply _ _
  have hy : finSumFinEquiv (m := M+1) (n := M+1) v = finCongr (by omega : (M+2)+(M+2)-2 = (M+1) + (M+1)) y :=
    Equiv.apply_symm_apply _ _
  rw [← hx, ← hy]
  rw [← Det.Pfsign.symBlock_eq_symplecticEmbedding, ← Det.Pfsign.symBlock_eq_symplecticEmbedding]
  rw [Det.Pfsign.symBlock_apply, Det.Pfsign.symBlock_apply]
  rcases u with a | c <;> rcases v with a' | c' <;>
    simp only [Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply,
      Matrix.zero_apply, Matrix.transpose_apply, Matrix.neg_apply]

end Pfsign
end Det

namespace Det
open Finset Matrix
namespace Pfsign
variable {m : ℕ}

lemma pfaffian_submatrix_finCongr {n m : ℕ} (h : n = m) (A : Matrix (Fin m) (Fin m) ℤ) :
    Det.pfaffian m A = Det.pfaffian n (A.submatrix (finCongr h) (finCongr h)) := by
  cases h
  simp [finCongr, Matrix.submatrix_id_id]

lemma detRec_succ_row_zero (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) :
    Det.det (n+1) A = ∑ j : Fin (n+1), (-1 : ℤ) ^ (j : ℕ) * A 0 j *
      Det.det n (A.submatrix (Fin.succ (n := n)) (Fin.succAbove j)) := by
  show Det.detRec (n+1) A = _
  rw [Det.det_eq_mathlib, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact (Det.det_eq_mathlib n (A.submatrix Fin.succ j.succAbove)).symm

lemma hid (M : ℕ) : M + M * (M - 1) / 2 = (M + 1) * M / 2 := by
  rcases M with _ | k
  · rfl
  · rw [show (k+1) * ((k+1) - 1) = (k+1) * k from rfl]
    rw [show (k+1) * k = k * (k+1) from by ring]
    have h : (k+1+1) * (k+1) = k * (k+1) + (k+1) * 2 := by ring
    rw [h, Nat.add_mul_div_right (k * (k+1)) (k+1) (by norm_num : 0 < 2)]
    omega

lemma sign_id (M b : ℕ) :
    -(-1 : ℤ) ^ (M + 1 + b) * (-1 : ℤ) ^ (M * (M - 1) / 2) = (-1 : ℤ) ^ ((M+1) * M / 2) * (-1 : ℤ) ^ b := by
  have h1 : (-1 : ℤ) ^ (M + 1 + b) = (-1 : ℤ) ^ (M + b + 1) := by ring_nf
  rw [h1, pow_succ]
  have h2 : (-1 : ℤ) ^ ((M+1) * M / 2) = (-1 : ℤ) ^ (M + M * (M - 1) / 2) := by rw [hid]
  rw [h2, pow_add]
  ring

end Pfsign
end Det

namespace Det
open Finset Matrix
namespace Pfsign
variable {m : ℕ}

lemma detRec_row0' (M : ℕ) (A : Matrix (Fin (M+2)) (Fin (M+2)) ℤ) :
    Det.det (M+2) A = ∑ j : Fin (M+2), (-1 : ℤ) ^ (j : ℕ) * A 0 j *
      Det.det (M+1) (A.submatrix (Fin.succAbove 0) (Fin.succAbove j)) := by
  rw [detRec_succ_row_zero (M+1) A]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (Fin.succ (n := M+1)) = (Fin.succAbove (0 : Fin (M+2))) from by
    rw [Fin.succAbove_zero]]

lemma sign_t (M : ℕ) :
    (-1 : ℤ) ^ ((M+2) * (M+1) / 2) = (-1 : ℤ) ^ (M+1) * (-1 : ℤ) ^ ((M+1) * M / 2) := by
  rw [← hid (M+1)]
  rw [show (M+1) - 1 = M from rfl, pow_add]

theorem pf_symplecticEmbedding (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) :
    Det.pfaffian (m + m) (Det.symplecticEmbedding A) = (-1 : ℤ) ^ (m * (m - 1) / 2) * Det.det m A := by
  revert A
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A
    rcases m with _ | _ | M
    · rw [Det.pfaffian]
      show (1 : ℤ) = _
      rw [show Det.det 0 A = 1 from rfl]
      norm_num
    · rw [Det.pfaffian]
      rw [show Det.det 1 A = A 0 0 from by
        show Det.detRec 1 A = A 0 0
        rw [Det.detRec]
        rw [Fin.sum_univ_one]
        norm_num
        rw [Det.detRec_zero]
        ring]
      norm_num
      show Det.symplecticEmbedding A 0 1 = A 0 0
      rw [show Det.symplecticEmbedding A 0 1 = A 0 0 from by
        rw [Det.symplecticEmbedding, Matrix.reindex_apply]
        simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
        have h0 : finSumFinEquiv.symm (0 : Fin (1+1)) = Sum.inl 0 := rfl
        have h1 : finSumFinEquiv.symm (1 : Fin (1+1)) = Sum.inr 0 := rfl
        rw [h0, h1, Matrix.fromBlocks_apply₁₂]]
    · have hrow := pf_symplectic_row0 (M+1) A
      rw [hrow]
      have hdel : ∀ b : Fin (M+2),
          Det.pfaffian ((M+2)+(M+2)-2) (Det.deleteIJ (Det.symplecticEmbedding A) (0 : Fin ((M+2)+(M+2))) (finSumFinEquiv (Sum.inr b)) (by
            intro h
            have h1 := congrArg Fin.val h
            have h2 : ((finSumFinEquiv (Sum.inr b) : Fin ((M+2)+(M+2))) : ℕ) = (M+2) + b := by
              rw [finSumFinEquiv_apply_right]; exact Fin.coe_natAdd (M+2) b
            rw [h2] at h1
            simp only [Fin.val_zero] at h1
            have hb := b.isLt
            omega)) =
          (-1 : ℤ) ^ ((M+1) * M / 2) * Det.det (M+1) ((A.submatrix (Fin.succAbove (0 : Fin (M+2))) (Fin.succAbove b))) := by
        intro b
        rw [deleteIJ_symplectic M A b]
        rw [(pfaffian_submatrix_finCongr (n := (M+2)+(M+2)-2) (m := (M+1)+(M+1)) (by omega) _).symm]
        exact ih (M+1) (by omega) _
      rw [Finset.sum_congr rfl (fun b _ => by rw [hdel b])]
      rw [← Finset.sum_neg_distrib]
      rw [show (∑ b : Fin (M+2), -((-1 : ℤ) ^ ((M+2) + (b:ℕ)) * A 0 b *
            ((-1 : ℤ) ^ ((M+1) * M / 2) * Det.det (M+1) (A.submatrix (Fin.succAbove 0) (Fin.succAbove b))))) =
          ∑ b : Fin (M+2), (-1 : ℤ) ^ ((M+2) * (M+1) / 2) *
            ((-1 : ℤ) ^ (b:ℕ) * A 0 b * Det.det (M+1) (A.submatrix (Fin.succAbove 0) (Fin.succAbove b))) from by
        apply Finset.sum_congr rfl
        intro b _
        rw [sign_t M]
        rw [show M + 2 + (b:ℕ) = (M+1) + (1 + (b:ℕ)) from by ring, pow_add, pow_add]
        rw [show (-1 : ℤ) ^ 1 = -1 from by norm_num]
        ring]
      rw [← Finset.mul_sum]
      rw [← detRec_row0' M A]
      rfl

/-- 26. Example: for `S(A) = [[0, A], [-Aᵀ, 0]]` (`A` `m`-square), induction on
`m` gives `pf(S(A)) = (-1)^{m(m-1)/2} det(A)`, and `det(S(A)) = (pf(S(A)))^2`. -/
theorem pfaffian_symplecticEmbedding (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) :
    pfaffian (m + m) (symplecticEmbedding A) = (-1 : ℤ) ^ (m * (m - 1) / 2) * det m A ∧
      det (m + m) (symplecticEmbedding A) = (pfaffian (m + m) (symplecticEmbedding A)) ^ 2 := by
  have h1 : pfaffian (m + m) (symplecticEmbedding A) = (-1 : ℤ) ^ (m * (m - 1) / 2) * det m A :=
    Det.Pfsign.pf_symplecticEmbedding m A
  have h2 : Det.det (m + m) (symplecticEmbedding A) = Det.det m A * Det.det m A :=
    Det.Pfsign.det_symplecticEmbedding A
  refine ⟨h1, ?_⟩
  show Det.det (m + m) (symplecticEmbedding A) = (pfaffian (m + m) (symplecticEmbedding A)) ^ 2
  rw [h2, h1]
  have hs : ((-1 : ℤ) ^ (m * (m - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨_, by ring⟩
  rw [mul_pow, hs, one_mul, pow_two]

namespace Det
namespace PfProd

variable {m t : ℕ}

/-- A finset of `Fin (m+t)` maps back to a finset of `Fin m ⊕ Fin t`, and its product
reindexes along `finSumFinEquiv`. -/
lemma prod_comp_sumEquiv (A : Matrix (Fin (m + t)) (Fin (m + t)) ℤ)
    (σ : Equiv.Perm (Fin (m + t))) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (m + t) => i < σ i), A i (σ i)) =
      ∏ x ∈ (Finset.univ.filter (fun i : Fin (m + t) => i < σ i)).map
        finSumFinEquiv.symm.toEmbedding,
        A (finSumFinEquiv x) (σ (finSumFinEquiv x)) := by
  have h := Finset.prod_map (s := Finset.univ.filter (fun i : Fin (m + t) => i < σ i))
    (e := finSumFinEquiv.symm.toEmbedding)
    (f := fun x : Fin m ⊕ Fin t => A (finSumFinEquiv x) (σ (finSumFinEquiv x)))
  rw [h]
  refine Finset.prod_congr rfl (fun x _ => ?_)
  have hx : finSumFinEquiv (finSumFinEquiv.symm x) = x := Equiv.apply_symm_apply _ _
  have hx' : finSumFinEquiv (finSumFinEquiv.symm.toEmbedding x) = x := hx
  simp only [hx']

/-- The filtered set reindexes: `x ∈ mapped ↔ finSumFinEquiv x < σ (finSumFinEquiv x)`. -/
lemma mem_map_filter {σ : Equiv.Perm (Fin (m + t))} {x : Fin m ⊕ Fin t} :
    x ∈ (Finset.univ.filter (fun i : Fin (m + t) => i < σ i)).map
        finSumFinEquiv.symm.toEmbedding ↔
      finSumFinEquiv x < σ (finSumFinEquiv x) := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_filter] at hy
    have h : finSumFinEquiv (finSumFinEquiv.symm y) = y := Equiv.apply_symm_apply _ _
    have h' : finSumFinEquiv (finSumFinEquiv.symm.toEmbedding y) = y := h
    rw [h']
    exact hy.2
  · intro h
    refine ⟨finSumFinEquiv x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
    exact (Equiv.symm_apply_apply finSumFinEquiv x).symm ▸ rfl

end PfProd

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The first two indices of a matrix of order `n+2` are the indices `0`, `1` of the block,
and the rest are the indices shifted by two. -/
lemma fin_two_cases (x : Fin (n + 2)) :
    x = (0 : Fin (n + 2)) ∨ x = (1 : Fin (n + 2)) ∨ ∃ a : Fin n, x = ⟨a + 2, by omega⟩ := by
  rcases Nat.eq_zero_or_pos (x : ℕ) with h | h
  · exact Or.inl (Fin.ext (by simp [h]))
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h1 | h1
    · exact Or.inr (Or.inl (Fin.ext (by simp [← h1])))
    · refine Or.inr (Or.inr ⟨⟨(x : ℕ) - 2, by omega⟩, Fin.ext (by simp; omega)⟩)

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The entries of `E n p q s` away from column `q`. -/
lemma E_apply_of_ne (p q : Fin n) (s : ℤ) (i j : Fin n) (hj : j ≠ q) :
    E n p q s i j = if i = j then 1 else 0 := by
  simp [E, hj]

/-- The entries of `E n p q s` in column `q`. -/
lemma E_apply_col (p q : Fin n) (s : ℤ) (i : Fin n) :
    E n p q s i q = if i = p then s else if i = q then 1 else 0 := by
  simp [E]

end PfCanon2

namespace Det
namespace PfCanon2

/-- The 2x2 canonical block is the antisymmetric matrix with `b` above the diagonal. -/
lemma canonicalEntry_two_eq (b : ℕ → ℤ) :
    canonicalEntry 2 b = !![0, b 0; -b 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [canonicalEntry]

end PfCanon2

namespace Det
namespace PfCanon2

/-- `canonicalEntry` is the identity matrix in the case `b = 0` off the diagonal. -/
lemma canonicalEntry_zero (m : ℕ) (i j : Fin m) :
    canonicalEntry m (fun _ => 0) i j = 0 := by
  unfold canonicalEntry
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl]
  · rw [if_neg hij]
    rcases eq_or_ne ((i : ℕ) / 2) ((j : ℕ) / 2) with h | h
    · rw [if_pos h]
      rcases Nat.even_or_odd (i : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [if_pos (by omega : (i:ℕ) % 2 = 0)]
      · rw [if_neg (by omega : ¬ (i:ℕ) % 2 = 0)]
        simp
    · rw [if_neg h]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The `(i, q)` entry after the elementary operation `E q p s * (A * E p q s)`
is `A i q + s * A i p`. -/
lemma E_op_apply_col (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i : Fin n) (hi : i ≠ q) :
    (E n q p s * (A * E n p q s)) i q = A i q + s * A i p := by
  have h1 : E n q p s * A = fun i j => if i = q then A q j + s * A p j else A i j :=
    E_mul_row n A p q hpq s
  have h2 := mul_E_column n (E n q p s * A) p q hpq s
  have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
  rw [← hA', h2]
  have hqi : q ≠ i := hi.symm
  simp only [hqi, if_false, h1, if_neg hi, if_neg hpq.symm]
  simp

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The `(q, j)` entry after the elementary operation `E q p s * (A * E p q s)`
is `A q j + s * A p j`. -/
lemma E_op_apply_row (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (j : Fin n) (hj : j ≠ q) :
    (E n q p s * (A * E n p q s)) q j = A q j + s * A p j := by
  have h1 : E n q p s * A = fun i j => if i = q then A q j + s * A p j else A i j :=
    E_mul_row n A p q hpq s
  have h2 := mul_E_column n (E n q p s * A) p q hpq s
  have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
  rw [← hA', h2]
  simp only [if_pos rfl, h1, hj]
  simp

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The `(p, j)` entry (j ≠ p, q) after the elementary operation
`E q p s * (A * E p q s)` is `A p j`. -/
lemma E_op_apply_p_row (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (j : Fin n) (hj : j ≠ q) :
    (E n q p s * (A * E n p q s)) p j = A p j := by
  have h1 : E n q p s * A = fun i j => if i = q then A q j + s * A p j else A i j :=
    E_mul_row n A p q hpq s
  have h2 := mul_E_column n (E n q p s * A) p q hpq s
  have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
  rw [← hA', h2]
  simp only [hj, if_false, h1, if_neg hpq]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The `(i, p)` entry (i ≠ p, q) after the elementary operation
`E q p s * (A * E p q s)` is `A i p`. -/
lemma E_op_apply_col_p (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i : Fin n) (hi : i ≠ q) :
    (E n q p s * (A * E n p q s)) i p = A i p := by
  have h1 : E n q p s * A = fun i j => if i = q then A q j + s * A p j else A i j :=
    E_mul_row n A p q hpq s
  have h2 := mul_E_column n (E n q p s * A) p q hpq s
  have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
  rw [← hA', h2]
  simp only [h1, if_neg hi, if_neg hpq]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The `(i, q)` entry of `A * E p q s` is `A i q + s * A i p`. -/
lemma mul_E_apply (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i : Fin n) :
    (A * E n p q s) i q = A i q + s * A i p := by
  rw [mul_E_column _ _ _ _ hpq]
  simp

/-- The `(i, j)` entry of `A * E p q s` for `j ≠ q` is `A i j`. -/
lemma mul_E_apply_ne (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i j : Fin n) (hj : j ≠ q) :
    (A * E n p q s) i j = A i j := by
  rw [mul_E_column _ _ _ _ hpq]
  simp [hj]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- Left multiplication by `E q p s` adds `s` times row `p` to row `q` and fixes the
other rows. -/
lemma E_mul_apply (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i j : Fin n) (hi : i ≠ q) :
    (E n q p s * A) i j = A i j := by
  have h := E_mul_row n A p q hpq s
  rw [h]
  simp [hi]

/-- Left multiplication by `E q p s` adds `s` times row `p` to row `q`. -/
lemma E_mul_apply_q (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (j : Fin n) :
    (E n q p s * A) q j = A q j + s * A p j := by
  have h := E_mul_row n A p q hpq s
  rw [h]
  simp

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The first `2 × 2` block of the canonical form is the `2 × 2` canonical block. -/
lemma canonicalEntry_first (b : ℕ → ℤ) (i j : Fin 2) :
    canonicalEntry (n + 2) b ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩ =
      canonicalEntry 2 b i j := by
  fin_cases i <;> fin_cases j <;> simp [canonicalEntry]

/-- Entries of the canonical form with one index in the first block and one in the
tail vanish. -/
lemma canonicalEntry_mixed (b : ℕ → ℤ) (i : Fin 2) (j : Fin n) :
    canonicalEntry (n + 2) b ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ) + 2, by omega⟩ = 0 := by
  unfold canonicalEntry
  have hne : (⟨(i : ℕ), by omega⟩ : Fin (n + 2)) ≠ ⟨(j : ℕ) + 2, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    have := i.isLt
    omega
  rw [if_neg hne]
  have hdiv : ¬ (i : ℕ) / 2 = ((j : ℕ) + 2) / 2 := by
    have := i.isLt
    omega
  rw [if_neg hdiv]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- Off the first two indices, the canonical form of order `n+2` is the shifted
canonical form of order `n`. -/
lemma canonicalEntry_tail (b : ℕ → ℤ) (i j : Fin n) :
    canonicalEntry (n + 2) b ⟨(i : ℕ) + 2, by omega⟩ ⟨(j : ℕ) + 2, by omega⟩ =
      canonicalEntry n (fun k => b (k + 1)) i j := by
  unfold canonicalEntry
  have h2i : ((⟨(i : ℕ) + 2, by omega⟩ : Fin (n + 2)) : ℕ) = (i : ℕ) + 2 := rfl
  have h2j : ((⟨(j : ℕ) + 2, by omega⟩ : Fin (n + 2)) : ℕ) = (j : ℕ) + 2 := rfl
  rw [h2i, h2j]
  have hdiv : ∀ x : ℕ, (x + 2) / 2 = x / 2 + 1 := fun x => by omega
  have hmod : ∀ x : ℕ, (x + 2) % 2 = x % 2 := fun x => by omega
  rw [hdiv, hdiv]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg (show ¬ (⟨(i:ℕ)+2, _⟩ : Fin (n+2)) = ⟨(j:ℕ)+2, _⟩ from fun h => hij (Fin.ext (by simp at h; omega))),
      if_neg hij]
    by_cases h : (i : ℕ) / 2 = (j : ℕ) / 2
    · rw [if_pos (by omega : (i:ℕ)/2+1 = (j:ℕ)/2+1), if_pos h]
      by_cases hi : (i : ℕ) % 2 = 0
      · rw [hmod, if_pos hi]
      · rw [hmod, if_neg hi]
    · rw [if_neg (by omega : ¬ ((i:ℕ)/2+1) = ((j:ℕ)/2+1)), if_neg h]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

lemma canonicalEntry_first (b : ℕ → ℤ) (i j : Fin (n + 2)) (hi : (i : ℕ) < 2) (hj : (j : ℕ) < 2) :
    canonicalEntry (n + 2) b i j = canonicalEntry 2 b ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨c, hc⟩
  simp only at hi hj
  interval_cases a <;> interval_cases c <;> simp [canonicalEntry]

lemma canonicalEntry_tail (b : ℕ → ℤ) (i j : Fin n) :
    canonicalEntry (n + 2) b ⟨(i : ℕ) + 2, Nat.add_lt_add_right i.isLt 2⟩
        ⟨(j : ℕ) + 2, Nat.add_lt_add_right j.isLt 2⟩ =
      canonicalEntry n (fun k => b (k + 1)) i j := by
  unfold canonicalEntry
  have h2i : ((⟨(i : ℕ) + 2, by omega⟩ : Fin (n + 2)) : ℕ) = (i : ℕ) + 2 := rfl
  have h2j : ((⟨(j : ℕ) + 2, by omega⟩ : Fin (n + 2)) : ℕ) = (j : ℕ) + 2 := rfl
  rw [h2i, h2j]
  have hdiv : ∀ x : ℕ, (x + 2) / 2 = x / 2 + 1 := fun x => by omega
  have hmod : ∀ x : ℕ, (x + 2) % 2 = x % 2 := fun x => by omega
  rw [hdiv, hdiv]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg (show ¬ (⟨(i:ℕ)+2, _⟩ : Fin (n+2)) = ⟨(j:ℕ)+2, _⟩ from fun h => hij (Fin.ext (by simp at h; omega))),
      if_neg hij]
    by_cases h : (i : ℕ) / 2 = (j : ℕ) / 2
    · rw [if_pos (by omega : (i:ℕ)/2+1 = (j:ℕ)/2+1), if_pos h]
      by_cases hi : (i : ℕ) % 2 = 0
      · rw [hmod, if_pos hi]
      · rw [hmod, if_neg hi]
    · rw [if_neg (by omega : ¬ ((i:ℕ)/2+1) = ((j:ℕ)/2+1)), if_neg h]

/-- Entries with one index in the first block and the other in the tail vanish. -/
lemma canonicalEntry_mixed (b : ℕ → ℤ) (i j : Fin (n + 2)) (hi : (i : ℕ) < 2) (hj : 2 ≤ (j : ℕ)) :
    canonicalEntry (n + 2) b i j = 0 := by
  rcases i with ⟨a, ha⟩
  rcases j with ⟨c, hc⟩
  simp only at hi hj
  unfold canonicalEntry
  have hne : ¬ (⟨a, ha⟩ : Fin (n + 2)) = ⟨c, hc⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  rw [if_neg hne]
  have hdiv : ¬ a / 2 = c / 2 := by omega
  rw [if_neg hdiv]

/-- The canonical form of order `n+2` splits into its first block and its tail. -/
lemma canonicalEntry_split (b : ℕ → ℤ) (i j : Fin (n + 2)) :
    canonicalEntry (n + 2) b i j =
      (if h : (i : ℕ) < 2 ∧ (j : ℕ) < 2 then
        canonicalEntry 2 b ⟨(i : ℕ), h.1⟩ ⟨(j : ℕ), h.2⟩ else 0) +
      (if h : 2 ≤ (i : ℕ) ∧ 2 ≤ (j : ℕ) then
        canonicalEntry n (fun k => b (k + 1)) ⟨(i : ℕ) - 2, by have := i.isLt; omega⟩
          ⟨(j : ℕ) - 2, by have := j.isLt; omega⟩
        else 0) := by
  by_cases hi : (i : ℕ) < 2
  · by_cases hj : (j : ℕ) < 2
    · rw [dif_pos ⟨hi, hj⟩, dif_neg (by omega), add_zero]
      exact canonicalEntry_first b i j hi hj
    · rw [dif_neg (by omega), dif_neg (by omega), zero_add]
      exact canonicalEntry_mixed b i j hi (by omega)
  · by_cases hj : (j : ℕ) < 2
    · rw [dif_neg (by omega), dif_neg (by omega), zero_add]
      rw [show canonicalEntry (n + 2) b i j = -canonicalEntry (n + 2) b j i from
        eq_neg_of_add_eq_zero_left (PfDetSq.canonicalEntry_skew (n + 2) b i j)]
      rw [canonicalEntry_mixed b j i hj (by omega)]
      ring
    · rw [dif_neg (by omega), dif_pos ⟨by omega, by omega⟩, zero_add]
      have hi2 : 2 ≤ (i : ℕ) := by omega
      have hj2 : 2 ≤ (j : ℕ) := by omega
      have hi' : (i : ℕ) - 2 < n := by have := i.isLt; omega
      have hj' : (j : ℕ) - 2 < n := by have := j.isLt; omega
      have h := canonicalEntry_tail b ⟨(i : ℕ) - 2, hi'⟩ ⟨(j : ℕ) - 2, hj'⟩
      convert h using 2
      · ext
        simp
        omega
      · ext
        simp
        omega

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- Reindexing the entries of a matrix along `finSumFinEquiv`: the block form of
`Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` reindexed is described by the sum split. -/
lemma reindex_fromBlocks_apply (A₁₁ : Matrix (Fin 1) (Fin 1) ℤ) (A₁₂ : Matrix (Fin 1) (Fin n) ℤ)
    (A₂₁ : Matrix (Fin n) (Fin 1) ℤ) (A₂₂ : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin (1 + n)) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)) i j =
      match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
      | Sum.inl a, Sum.inl c => A₁₁ a c
      | Sum.inl a, Sum.inr c => A₁₂ a c
      | Sum.inr a, Sum.inl c => A₂₁ a c
      | Sum.inr a, Sum.inr c => A₂₂ a c := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with c | c <;> rfl

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- Reindexing along `finSumFinEquiv` is invertible: the reindexed matrix
recovers the block matrix. -/
lemma reindex_symm_fromBlocks (A₁₁ : Matrix (Fin 1) (Fin 1) ℤ) (A₁₂ : Matrix (Fin 1) (Fin n) ℤ)
    (A₂₁ : Matrix (Fin n) (Fin 1) ℤ) (A₂₂ : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)).submatrix
        (finSumFinEquiv : Fin 1 ⊕ Fin n → Fin (1 + n)) (finSumFinEquiv : Fin 1 ⊕ Fin n → Fin (1 + n)) =
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
  rw [Matrix.reindex_apply, Matrix.submatrix_submatrix]
  rw [show finSumFinEquiv.symm ∘ finSumFinEquiv = id from funext fun x => finSumFinEquiv.symm_apply_apply x]
  rw [Matrix.submatrix_id_id]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- `canonicalEntry` is the zero matrix when the block index exceeds the size. -/
lemma canonicalEntry_eq_zero_of (b : ℕ → ℤ) (i j : Fin n)
    (h : ((i : ℕ) / 2 ≠ (j : ℕ) / 2) ∨ (i ≠ j ∧ (i : ℕ) / 2 ≠ (j : ℕ) / 2)) :
    canonicalEntry n b i j = 0 := by
  unfold canonicalEntry
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl]
  · rw [if_neg hij]
    rcases h with h | ⟨_, h⟩
    · rw [if_neg h]
    · rw [if_neg h]

/-- Two indices in the same block with the lower one odd and the upper one even cannot
happen. -/
lemma same_block_parity (i j : Fin n) (hij : i < j) (h : (i : ℕ) / 2 = (j : ℕ) / 2) :
    (i : ℕ) % 2 = 0 ∧ (j : ℕ) % 2 = 1 := by
  have hi := i.isLt
  have hj := j.isLt
  have hlt : (i : ℕ) < (j : ℕ) := hij
  omega

end PfCanon2

namespace Det

open Finset Equiv

/-- Conjugating a fixed-point-free involution by `e` stays one, and the map is a bijection. -/
def conjFpf {n : ℕ} (e : Equiv.Perm (Fin n)) : FpfInvol n ≃ FpfInvol n where
  toFun σ := ⟨e * σ.1 * e⁻¹, by
    obtain ⟨hσ, hfp⟩ := σ.2
    have h2 : σ.1 * σ.1 = 1 := by
      ext x
      exact congrArg Fin.val (hσ x)
    constructor
    · intro i
      have h3 : (e * σ.1 * e⁻¹) * (e * σ.1 * e⁻¹) = 1 := by
        have := congrArg (fun p => e * p * e⁻¹) h2
        simpa [mul_assoc] using this
      exact congrArg (fun p => p i) h3
    · intro i hi
      apply hfp (e⁻¹ i)
      have h4 : (e * σ.1 * e⁻¹) i = e (σ.1 (e⁻¹ i)) := rfl
      rw [h4] at hi
      exact e.injective (hi.trans (e.apply_symm_apply i).symm)⟩
  invFun σ := ⟨e⁻¹ * σ.1 * e, by
    obtain ⟨hσ, hfp⟩ := σ.2
    have h2 : σ.1 * σ.1 = 1 := by
      ext x
      exact congrArg Fin.val (hσ x)
    constructor
    · intro i
      have h3 : (e⁻¹ * σ.1 * e) * (e⁻¹ * σ.1 * e) = 1 := by
        have := congrArg (fun p => e⁻¹ * p * e) h2
        simpa [mul_assoc] using this
      exact congrArg (fun p => p i) h3
    · intro i hi
      apply hfp (e i)
      have h4 : (e⁻¹ * σ.1 * e) i = e⁻¹ (σ.1 (e i)) := rfl
      rw [h4] at hi
      have h5 : σ.1 (e i) = e i := by
        have h6 := congrArg e hi
        rw [show e (e⁻¹ (σ.1 (e i))) = σ.1 (e i) from e.apply_symm_apply _] at h6
        exact h6
      exact h5⟩
  left_inv σ := by
    apply Subtype.ext
    show e⁻¹ * (e * σ.1 * e⁻¹) * e = σ.1
    group
  right_inv σ := by
    apply Subtype.ext
    show e * (e⁻¹ * σ.1 * e) * e⁻¹ = σ.1
    group

end Det

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- A block matrix `[[M, 0], [0, N]]` in sum form. -/
lemma fromBlocks_zero_off (M : Matrix (Fin 1) (Fin 1) ℤ) (N : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks M 0 0 N)).submatrix
      (finSumFinEquiv : Fin 1 ⊕ Fin n → Fin (1 + n))
      (finSumFinEquiv : Fin 1 ⊕ Fin n → Fin (1 + n)) =
    Matrix.fromBlocks M 0 0 N := by
  rw [Matrix.reindex_apply, Matrix.submatrix_submatrix]
  rw [show finSumFinEquiv.symm ∘ finSumFinEquiv = id from funext fun x => finSumFinEquiv.symm_apply_apply x]
  rw [Matrix.submatrix_id_id]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- For odd size `2m+1`, the last index `2m` has no partner, so its row of the
canonical form is zero. -/
lemma canonicalEntry_odd_last (m : ℕ) (b : ℕ → ℤ) (j : Fin (2 * m + 1)) :
    canonicalEntry (2 * m + 1) b ⟨2 * m, by omega⟩ j = 0 := by
  unfold canonicalEntry
  by_cases h : (⟨2 * m, by omega⟩ : Fin (2*m+1)) = j
  · rw [if_pos h]
  · rw [if_neg h]
    have hdiv : ¬ (2 * m) / 2 = (j : ℕ) / 2 := by
      intro hd
      apply h
      ext
      have := j.isLt
      simp only [Fin.val_mk]
      omega
    rw [if_neg hdiv]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- For even size `2m`, an interior index of a block `2j, 2j+1` is exactly one of the
two indices of the block. -/
lemma block_pair (m : ℕ) (x : Fin (2 * m)) :
    ∃ j : ℕ, j < m ∧ ((x : ℕ) = 2 * j ∨ (x : ℕ) = 2 * j + 1) := by
  have hx := x.isLt
  refine ⟨(x : ℕ) / 2, by omega, ?_⟩
  omega

end PfCanon2

open Det Finset Equiv Matrix

namespace Det
namespace Pfsign
namespace Item31

variable {n : ℕ}

/-- The antisymmetry half of item 31. -/
theorem pfaffian_swap_antisym (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (p q : Fin n) :
    IsAntisymmetric n (A.submatrix (Equiv.swap p q) (Equiv.swap p q)) :=
  IsAntisymmetric.submatrix A hA _

/-- For odd order both sides of the swap identity vanish. -/
theorem pfaffian_swap_odd (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (hn : Odd n) (p q : Fin n) :
    pfaffian n (A.submatrix (Equiv.swap p q) (Equiv.swap p q)) = -pfaffian n A := by
  have hA' := pfaffian_swap_antisym A hA p q
  rw [pfaffian_odd n _ hA' hn, pfaffian_odd n A hA hn, neg_zero]

/-- Order `0`: trivial. -/
theorem pfaffian_swap_zero (A : Matrix (Fin 0) (Fin 0) ℤ) (p q : Fin 0) :
    pfaffian 0 (A.submatrix (Equiv.swap p q) (Equiv.swap p q)) = -pfaffian 0 A := by
  exact absurd p.2 (by omega)

/-- Order `1`: trivial. -/
theorem pfaffian_swap_one (A : Matrix (Fin 1) (Fin 1) ℤ) (p q : Fin 1) :
    pfaffian 1 (A.submatrix (Equiv.swap p q) (Equiv.swap p q)) = -pfaffian 1 A := by
  have h : ∀ B : Matrix (Fin 1) (Fin 1) ℤ, pfaffian 1 B = 0 := fun B => by
    show pfaffian (0 + 1) B = 0
    rw [pfaffian.eq_2]
  rw [h, h, neg_zero]

/-- Order `2`: the only swap is `0 1`, and `pf` is the `(0,1)` entry, which
changes sign under the swap. -/
theorem pfaffian_swap_two (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : IsAntisymmetric 2 A)
    (p q : Fin 2) (hpq : p ≠ q) :
    pfaffian 2 (A.submatrix (Equiv.swap p q) (Equiv.swap p q)) = -pfaffian 2 A := by
  have hA' := pfaffian_swap_antisym A hA p q
  rw [(pfaffian_two A hA).1, (pfaffian_two _ hA').1]
  have hpq' : (p, q) = (0, 1) ∨ (p, q) = (1, 0) := by
    clear hA hA'
    revert hpq
    revert p q
    decide
  have h01 : A 0 1 + A 1 0 = 0 := hA.2 0 1
  rcases hpq' with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [Matrix.submatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    linarith
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [Matrix.submatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    linarith

/-- Order `4`, by the explicit formula `pfaffian_four`. -/
theorem pfaffian_swap_four (A : Matrix (Fin 4) (Fin 4) ℤ) (hA : IsAntisymmetric 4 A)
    (p q : Fin 4) (hpq : p ≠ q) :
    pfaffian 4 (A.submatrix (Equiv.swap p q) (Equiv.swap p q)) = -pfaffian 4 A := by
  have h01 : A 0 1 + A 1 0 = 0 := hA.2 0 1
  have h02 : A 0 2 + A 2 0 = 0 := hA.2 0 2
  have h03 : A 0 3 + A 3 0 = 0 := hA.2 0 3
  have h12 : A 1 2 + A 2 1 = 0 := hA.2 1 2
  have h13 : A 1 3 + A 3 1 = 0 := hA.2 1 3
  have h23 : A 2 3 + A 3 2 = 0 := hA.2 2 3
  have k01 : A 1 0 = -A 0 1 := by linarith
  have k02 : A 2 0 = -A 0 2 := by linarith
  have k03 : A 3 0 = -A 0 3 := by linarith
  have k12 : A 2 1 = -A 1 2 := by linarith
  have k13 : A 3 1 = -A 1 3 := by linarith
  have k23 : A 3 2 = -A 2 3 := by linarith
  have hpq' : (p, q) = (0, 1) ∨ (p, q) = (0, 2) ∨ (p, q) = (0, 3) ∨ (p, q) = (1, 0) ∨
      (p, q) = (1, 2) ∨ (p, q) = (1, 3) ∨ (p, q) = (2, 0) ∨ (p, q) = (2, 1) ∨
      (p, q) = (2, 3) ∨ (p, q) = (3, 0) ∨ (p, q) = (3, 1) ∨ (p, q) = (3, 2) := by
    clear h01 h02 h03 h12 h13 h23 k01 k02 k03 k12 k13 k23 hA
    revert hpq
    revert p q
    decide
  rcases hpq' with h | h | h | h | h | h | h | h | h | h | h | h <;>
    (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h)
  all_goals
    rw [(pfaffian_four A hA).1,
      (pfaffian_four _ (IsAntisymmetric.submatrix A hA _)).1]
    simp only [Matrix.submatrix_apply, Fin.isValue, Equiv.swap_apply_def, Fin.reduceEq, reduceIte]
  · ring_nf; linear_combination h01 * A 2 3
  · rw [k01, k02, k12]; ring
  · rw [k13, k02, k23, k01, k03]; ring
  · ring_nf; linear_combination h01 * A 2 3
  · rw [k12]; ring
  · rw [k12, k13, k23]; ring
  · rw [k01, k02, k12]; ring
  · rw [k12]; ring
  · rw [k23]; ring
  · rw [k13, k02, k23, k01, k03]; ring
  · rw [k12, k13, k23]; ring
  · rw [k23]; ring

/-! ## The remaining general case

For even `n ≥ 6` the cleanest route is the general reindexing lemma

`pf(A.submatrix e e) = (e.sign : ℤ) * pf A`   (`e : Equiv.Perm (Fin n)`),

from which `e = Equiv.swap p q` (with `sign = -1`) gives the result.  Reducing to
`pfPerm` (`∑ over fixed-point-free involutions σ of (-1)^crossNum σ · ∏_{i<σi} A i (σ i)`)
and using the file's `prod_conj` and `sign_eq_neg_one_pow_invNum`, this needs only
the parity identity, for fixed-point-free involutions `σ`,

`crossNum (e * σ * e⁻¹) + crossNum σ + flipNum e σ ≡ invNum e   (mod 2)`,

which is exactly `crossNum (e * σ * e⁻¹) + crossNum σ ≡ invNum e (mod 2)` together
with `(-1)^flipNum e σ = (-1)^invNum e`.  Both are combinatorial counting lemmas
about the crossing/inversion sets that are not yet proved. -/

end Item31
end Pfsign
end Det

/-- 27. Theorem: (1) `pf [[A, 0], [0, D]] = pf(A) pf(D)` for antisymmetric `A`,
`D`; (2) `pf [[0, A], [-Aᵀ, 0]] = (-1)^{m(m-1)/2} det(A)`, in particular
`pf(K_m) = (-1)^{m(m-1)/2}`; (3) the pfaffian of the `2m`-square matrix with
interleaved `2 × 2` blocks `[[0, b_i], [-b_i, 0]]` is `b_1 b_2 ⋯ b_m`. -/
theorem pfaffian_blocks (m : ℕ) :
    (∀ (n t : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (D : Matrix (Fin t) (Fin t) ℤ),
      IsAntisymmetric n A → IsAntisymmetric t D →
      pfaffian (n + t) (blockDiagonalSum A D) = pfaffian n A * pfaffian t D) ∧
    (∀ A : Matrix (Fin m) (Fin m) ℤ,
      pfaffian (m + m) (symplecticEmbedding A) = (-1 : ℤ) ^ (m * (m - 1) / 2) * det m A) ∧
    (pfaffian (m + m) (K m) = (-1 : ℤ) ^ (m * (m - 1) / 2)) ∧
    (∀ b : Fin m → ℤ, pfaffian (m + m) (Det.Det.interleavedBlock m b) = ∏ i : Fin m, b i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n t A D hA hD
    exact Det.Det.pfaffian_blockDiagonalSum n t A D
  · intro A
    exact Det.Det.Pfsign.pf_symplecticEmbedding m A
  · have hK : Det.symplecticEmbedding (1 : Matrix (Fin m) (Fin m) ℤ) = K m := by
      rw [symplecticEmbedding, K, Matrix.transpose_one]
    rw [← hK]
    rw [Det.Det.Pfsign.pf_symplecticEmbedding m (1 : Matrix (Fin m) (Fin m) ℤ)]
    have hdet1 : Det.det m (1 : Matrix (Fin m) (Fin m) ℤ) = 1 := by
      show detRec m (1 : Matrix (Fin m) (Fin m) ℤ) = 1
      rw [det_eq_mathlib, Matrix.det_one]
    rw [hdet1, mul_one]
  · intro b
    exact (Det.Det.pfaffian_interleavedBlock_pair m b).1


namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The canonical form of odd order restricted to the first `n` indices is the canonical
form of even order (dropping the last row and column, which vanish). -/
lemma canonicalEntry_odd_castSucc (m : ℕ) (b : ℕ → ℤ) (i j : Fin (2 * m)) :
    canonicalEntry (2 * m + 1) b ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩ =
      canonicalEntry (2 * m) b i j := by
  unfold canonicalEntry
  simp only [Fin.mk_eq_mk]
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg (fun hc => h (Fin.ext hc))]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- An even and an odd index: the canonical form is `b k` when they lie in the same
block and vanishes otherwise. -/
lemma canonicalEntry_even_odd (b : ℕ → ℤ) (k l : ℕ)
    (h1 : 2 * k < n) (h2 : 2 * l + 1 < n) :
    canonicalEntry n b ⟨2 * k, h1⟩ ⟨2 * l + 1, h2⟩ = if k = l then b k else 0 := by
  unfold canonicalEntry
  by_cases hkl : k = l
  · subst hkl
    rw [if_neg (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
    rw [if_pos (by omega : 2 * k / 2 = (2 * k + 1) / 2)]
    rw [if_pos (by omega : 2 * k % 2 = 0)]
    have hk : ((⟨2 * k, h1⟩ : Fin n) : ℕ) / 2 = k := by
      simp only [Fin.val_mk]
      omega
    rw [hk, if_pos rfl]
  · rw [if_neg (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
    rw [if_neg (by omega : ¬ 2 * k / 2 = (2 * l + 1) / 2), if_neg hkl]

/-- An odd and an even index: the canonical form is `-b k` when they lie in the same
block and vanishes otherwise. -/
lemma canonicalEntry_odd_even (b : ℕ → ℤ) (k l : ℕ)
    (h1 : 2 * k + 1 < n) (h2 : 2 * l < n) :
    canonicalEntry n b ⟨2 * k + 1, h1⟩ ⟨2 * l, h2⟩ = if k = l then -b k else 0 := by
  unfold canonicalEntry
  by_cases hkl : k = l
  · subst hkl
    rw [if_neg (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
    rw [if_pos (by omega : (2 * k + 1) / 2 = 2 * k / 2)]
    rw [if_neg (by omega : ¬ (2 * k + 1) % 2 = 0)]
    have hk : ((⟨2 * k + 1, h1⟩ : Fin n) : ℕ) / 2 = k := by
      simp only [Fin.val_mk]
      omega
    rw [hk]
    rw [if_pos rfl]
  · rw [if_neg (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
    rw [if_neg (by omega : ¬ (2 * k + 1) / 2 = 2 * l / 2), if_neg hkl]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- A `2 × 2` block of the canonical form: the four entries of `{2j, 2j+1}`. -/
lemma block_four (b : ℕ → ℤ) (j : ℕ) (hj : 2 * j + 1 < n) :
    canonicalEntry n b ⟨2 * j, by omega⟩ ⟨2 * j + 1, hj⟩ = b j ∧
    canonicalEntry n b ⟨2 * j + 1, hj⟩ ⟨2 * j, by omega⟩ = -b j ∧
    canonicalEntry n b ⟨2 * j, by omega⟩ ⟨2 * j, by omega⟩ = 0 ∧
    canonicalEntry n b ⟨2 * j + 1, hj⟩ ⟨2 * j + 1, hj⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold canonicalEntry
    rw [if_neg (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
    rw [if_pos (by omega : 2 * j / 2 = (2 * j + 1) / 2)]
    rw [if_pos (by omega : 2 * j % 2 = 0)]
    have hk : ((⟨2 * j, by omega⟩ : Fin n) : ℕ) / 2 = j := by
      simp only [Fin.val_mk]
      omega
    rw [hk]
  · unfold canonicalEntry
    rw [if_neg (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
    rw [if_pos (by omega : (2 * j + 1) / 2 = 2 * j / 2)]
    rw [if_neg (by omega : ¬ (2 * j + 1) % 2 = 0)]
    have hk : ((⟨2 * j + 1, hj⟩ : Fin n) : ℕ) / 2 = j := by
      simp only [Fin.val_mk]
      omega
    rw [hk]
  · unfold canonicalEntry
    rw [if_pos rfl]
  · unfold canonicalEntry
    rw [if_pos rfl]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- Two `2 × 2` blocks far apart: the canonical form at `(2j, 2l+1)` with `j ≠ l` vanishes. -/
lemma block_off (b : ℕ → ℤ) (j l : ℕ) (hjl : j ≠ l)
    (hj : 2 * j + 1 < n) (hl : 2 * l + 1 < n) :
    canonicalEntry n b ⟨2 * j, by omega⟩ ⟨2 * l + 1, hl⟩ = 0 := by
  unfold canonicalEntry
  rw [if_neg (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
  have h : ¬ (2 * j) / 2 = (2 * l + 1) / 2 := by omega
  rw [if_neg h]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The canonical form is antisymmetric and is described blockwise: this packages
`block_four` and `block_off` into the statement that `canonicalEntry n b` is the
block matrix `blockAntisymmetric` read through the interleaving of blocks. -/
lemma canonicalEntry_eq_block (m : ℕ) (b : ℕ → ℤ) :
    (∀ j : Fin m,
      canonicalEntry (m + m) b ⟨2 * (j : ℕ), by omega⟩ ⟨2 * (j : ℕ) + 1, by omega⟩ = b j) ∧
    (∀ j : Fin m,
      canonicalEntry (m + m) b ⟨2 * (j : ℕ) + 1, by omega⟩ ⟨2 * (j : ℕ), by omega⟩ = -b j) := by
  constructor
  · intro j
    unfold canonicalEntry
    rw [if_neg (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
    rw [if_pos (by omega : 2 * (j:ℕ) / 2 = (2 * (j:ℕ) + 1) / 2)]
    rw [if_pos (by omega : 2 * (j:ℕ) % 2 = 0)]
    have hk : ((⟨2 * (j : ℕ), by omega⟩ : Fin (m + m)) : ℕ) / 2 = (j : ℕ) := by
      simp only [Fin.val_mk]
      omega
    rw [hk]
  · intro j
    unfold canonicalEntry
    rw [if_neg (by intro h; have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega)]
    rw [if_pos (by omega : (2 * (j:ℕ) + 1) / 2 = 2 * (j:ℕ) / 2)]
    rw [if_neg (by omega : ¬ (2 * (j:ℕ) + 1) % 2 = 0)]
    have hk : ((⟨2 * (j : ℕ), by omega⟩ : Fin (m + m)) : ℕ) / 2 = (j : ℕ) := by
      simp only [Fin.val_mk]
      omega
    have hk2 : ((⟨2 * (j : ℕ) + 1, by omega⟩ : Fin (m + m)) : ℕ) / 2 = (j : ℕ) := by
      simp only [Fin.val_mk]
      omega
    rw [hk2]

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The canonical form is antisymmetric. -/
lemma canonicalEntry_antisym (m : ℕ) (b : ℕ → ℤ) :
    IsAntisymmetric m (canonicalEntry m b) := by
  constructor
  · intro i
    unfold canonicalEntry
    rw [if_pos rfl]
  · intro i j
    unfold canonicalEntry
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      ring
    · rw [if_neg hij, if_neg (Ne.symm hij)]
      by_cases h : (i : ℕ) / 2 = (j : ℕ) / 2
      · rw [if_pos h, if_pos h.symm]
        by_cases hi : (i : ℕ) % 2 = 0
        · rw [if_pos hi, if_neg (by omega : ¬ (j : ℕ) % 2 = 0)]
          have hb : b ((i:ℕ)/2) = b ((j:ℕ)/2) := by rw [h]
          rw [hb]
          ring
        · rw [if_neg hi, if_pos (by omega : (j : ℕ) % 2 = 0)]
          have hb : b ((i:ℕ)/2) = b ((j:ℕ)/2) := by rw [h]
          rw [hb]
          ring
      · rw [if_neg h, if_neg (Ne.symm h)]
        ring

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The permutation matrix of `σ`: column `j` is the unit vector at `σ j`. -/
def permMat (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if σ j = i then 1 else 0

/-- Conjugating by the permutation matrix is reindexing: `eᵀ A e = A.submatrix σ σ`. -/
lemma permMat_transpose_mul (A : Matrix (Fin n) (Fin n) ℤ) (σ : Equiv.Perm (Fin n)) :
    (permMat σ)ᵀ * A * permMat σ = A.submatrix σ σ := by
  ext i j
  simp only [Matrix.submatrix_apply, permMat, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  have hinner : ∀ x : Fin n, (∑ x_1, (if σ i = x_1 then (1:ℤ) else 0) * A x_1 x) =
      A (σ i) x := by
    intro x
    rw [Finset.sum_eq_single (σ i)]
    · rw [if_pos rfl, one_mul]
    · intro y _ hy
      rw [if_neg (fun h => hy h.symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hstep : ∀ x : Fin n, (∑ x_1, (if σ i = x_1 then (1:ℤ) else 0) * A x_1 x) *
      (if σ j = x then (1:ℤ) else 0) = A (σ i) x * (if σ j = x then (1:ℤ) else 0) :=
    fun x => by rw [hinner x]
  rw [Finset.sum_congr rfl (fun x _ => hstep x)]
  rw [Finset.sum_eq_single (σ j)]
  · rw [if_pos (σ.injective rfl)]
    ring
  · intro x _ hx
    rw [if_neg (fun h => hx h.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The permutation matrix of `σ`: column `j` is the unit vector at `σ j`. -/
def permMat (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if σ j = i then 1 else 0

/-- Transposition of the permutation matrix: `(permMat σ)ᵀ = permMat σ⁻¹`. -/
lemma permMat_transpose (σ : Equiv.Perm (Fin n)) :
    (permMat σ)ᵀ = permMat σ⁻¹ := by
  ext i j
  simp only [permMat, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : σ i = j
  · rw [if_pos h]
    rw [if_pos]
    rw [← h]
    simp
  · rw [if_neg h]
    rw [if_neg]
    intro h'
    apply h
    rw [← h']
    simp

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- The block matrix `[[0, D], [-Dᵀ, 0]]` is antisymmetric for every `D`. -/
lemma isAntisymmetric_block_zero (D : Matrix (Fin n) (Fin n) ℤ) :
    IsAntisymmetric (n + n)
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℤ) D (-Dᵀ) 0)) := by
  have hbase : IsAntisymmetric (n + n)
      ((Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℤ) D (-Dᵀ) 0).submatrix
        (finSumFinEquiv.symm : Fin (n + n) → Fin n ⊕ Fin n)
        (finSumFinEquiv.symm : Fin (n + n) → Fin n ⊕ Fin n)) := by
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · rcases hx : finSumFinEquiv.symm x with a | a
      · simp only [Matrix.submatrix_apply, hx, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
      · simp only [Matrix.submatrix_apply, hx, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · rcases hx : finSumFinEquiv.symm x with a | a <;> rcases hy : finSumFinEquiv.symm y with c | c
      · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₁,
          Matrix.zero_apply]
        ring
      · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply]
        ring
      · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply]
        ring
      · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply]
        ring
  exact hbase

end PfCanon2

namespace Det
namespace PfCanon2

variable {n : ℕ}

/-- A block-diagonal matrix of antisymmetric integer matrices is antisymmetric. -/
lemma isAntisymmetric_blockDiagonal {m t : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (D : Matrix (Fin t) (Fin t) ℤ) (hA : IsAntisymmetric m A) (hD : IsAntisymmetric t D) :
    IsAntisymmetric (m + t) (blockDiagonalSum A D) := by
  have hbase : IsAntisymmetric (m + t)
      ((Matrix.fromBlocks A 0 0 D).submatrix
        (finSumFinEquiv.symm : Fin (m + t) → Fin m ⊕ Fin t)
        (finSumFinEquiv.symm : Fin (m + t) → Fin m ⊕ Fin t)) := by
    refine ⟨?_, ?_⟩
    · intro x
      rcases hx : finSumFinEquiv.symm x with a | a
      · rw [Matrix.submatrix_apply, hx, Matrix.fromBlocks_apply₁₁]
        exact hA.1 a
      · rw [Matrix.submatrix_apply, hx, Matrix.fromBlocks_apply₂₂]
        exact hD.1 a
    · rintro x y
      rcases hx : finSumFinEquiv.symm x with a | a <;> rcases hy : finSumFinEquiv.symm y with c | c
      · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₁]
        exact hA.2 a c
      · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        ring
      · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        ring
      · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₂₂]
        exact hD.2 a c
  show IsAntisymmetric (m + t) (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D))
  exact hbase

end PfCanon2

namespace Det
namespace PfE

variable {n : ℕ}

/-- The diagonal of an elementary matrix is `1`. -/
lemma E_apply_self (p q : Fin n) (hpq : p ≠ q) (s : ℤ) (i : Fin n) :
    E n p q s i i = 1 := by
  rw [E]
  by_cases h : i = p ∧ i = q
  · exact absurd (h.1.symm.trans h.2) hpq
  · rw [if_neg h, if_pos rfl]

end PfE

namespace Det
namespace PfCanon3

variable {n : ℕ}

/-- The canonical form only reads the block values `b k` with `k` below the size. -/
lemma canonicalEntry_congr (b b' : ℕ → ℤ)
    (h : ∀ k, k < n / 2 + 1 → b k = b' k) (i j : Fin n) :
    canonicalEntry n b i j = canonicalEntry n b' i j := by
  unfold canonicalEntry
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
  · rw [if_neg hij, if_neg hij]
    by_cases hd : (i : ℕ) / 2 = (j : ℕ) / 2
    · rw [if_pos hd, if_pos hd]
      by_cases hi : (i : ℕ) % 2 = 0
      · rw [if_pos hi, if_pos hi]
        congr 1
        apply h
        omega
      · rw [if_neg hi, if_neg hi]
        congr 1
        apply h
        omega
    · rw [if_neg hd, if_neg hd]

end PfCanon3

namespace Det

open Finset Equiv

/-! ## List inversion helpers for the crossing parity -/

/-- The number of inversions of a list. -/
def listInv {α : Type} [LinearOrder α] : List α → ℕ
  | [] => 0
  | a :: l => (l.filter (fun b => b < a)).length + listInv l

lemma listInv_cons {α : Type} [LinearOrder α] (a : α) (l : List α) :
    listInv (a :: l) = (l.filter (fun b => b < a)).length + listInv l := rfl

lemma listInv_one {α : Type} [LinearOrder α] (a : α) : listInv [a] = 0 := rfl

lemma listInv_pair {α : Type} [LinearOrder α] (a b : α) :
    listInv [a, b] = if b < a then 1 else 0 := by
  rw [listInv_cons, listInv_one, List.filter_cons, List.filter_nil, add_zero]
  by_cases h : b < a <;> simp [h]

/-- Mapping an order embedding preserves the inversion count. -/
lemma listInv_map {α β : Type} [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    (l : List α) : listInv (l.map f) = listInv l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, listInv_cons, ih, listInv_cons]
    congr 1
    rw [List.filter_map, List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro b _
    simp only [Function.comp_apply, decide_eq_decide]
    exact f.lt_iff_lt

/-- Inserting an element at the end adds the pairs it inverts. -/
lemma listInv_append_singleton {α : Type} [LinearOrder α] (l : List α) (a : α) :
    listInv (l ++ [a]) = listInv l + (l.filter (fun b => a < b)).length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [List.cons_append, listInv_cons, ih, listInv_cons]
    have h1 : ((t ++ [a]).filter (fun c => c < b)).length =
        (t.filter (fun c => c < b)).length + (if a < b then 1 else 0) := by
      rw [List.filter_append, List.filter_cons, List.filter_nil, List.length_append]
      by_cases h : a < b <;> simp [h]
    have h2 : ((b :: t).filter (fun c => a < c)).length =
        (t.filter (fun c => a < c)).length + (if a < b then 1 else 0) := by
      rw [List.filter_cons]
      by_cases h : a < b <;> simp [h]
    rw [h1, h2]
    omega

/-! ## List inversions for the crossing parity -/

/-- Cross inversions between two lists: pairs `(x, y)` with `x` in the first list,
`y` in the second and `y < x`. -/
def pcCrossInv {α : Type} [LinearOrder α] (l₁ l₂ : List α) : ℕ :=
  (l₁.map fun x => (l₂.filter fun y => y < x).length).sum

lemma pcCrossInv_nil_left {α : Type} [LinearOrder α] (l : List α) : pcCrossInv [] l = 0 := rfl

lemma pcCrossInv_cons {α : Type} [LinearOrder α] (a : α) (l₁ l₂ : List α) :
    pcCrossInv (a :: l₁) l₂ = (l₂.filter fun y => y < a).length + pcCrossInv l₁ l₂ := by
  simp [pcCrossInv]

/-- The inversion count of a concatenation splits into the inversions of the two
parts and the cross inversions between them. -/
lemma pcListInv_append {α : Type} [LinearOrder α] (l₁ l₂ : List α) :
    listInv (l₁ ++ l₂) = listInv l₁ + listInv l₂ + pcCrossInv l₁ l₂ := by
  induction l₁ with
  | nil => simp [listInv, pcCrossInv]
  | cons a t ih =>
    rw [List.cons_append, listInv_cons, ih, listInv_cons, pcCrossInv_cons, List.filter_append,
      List.length_append]
    omega


/-- Inversions contributed by a single adjacent pair `[a, b]` against the tail. -/
lemma pcListInv_pair_append {α : Type} [LinearOrder α] (a b : α) (t : List α) :
    listInv ((a :: b :: []) ++ t) = (t.filter (fun x => x < a)).length +
      (t.filter (fun x => x < b)).length + (if b < a then 1 else 0) + listInv t := by
  rw [pcListInv_append]
  simp only [listInv_cons, listInv, List.filter_cons, List.filter_nil, List.length_nil,
    Nat.add_zero]
  rw [pcCrossInv_cons, pcCrossInv_cons]
  simp only [pcCrossInv_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  have h : ([b].filter (fun x => x < a)).length = if b < a then 1 else 0 := by
    rw [List.filter_cons, List.filter_nil]
    by_cases hb : b < a <;> simp [hb]
  simp only [List.filter_cons, List.filter_nil, List.length_nil, Nat.add_zero] at *
  rw [h]
  omega

/-- Splitting the flattened arc word at an adjacent pair. -/
lemma pcFlatMap_cons {α : Type} (p : α × α) (l : List (α × α)) :
    List.flatMap (fun p => [p.1, p.2]) (p :: l) =
      (p.1 :: p.2 :: []) ++ List.flatMap (fun p => [p.1, p.2]) l := rfl

/-- The sub-word of the arcs strictly after `p` in a list. -/
def pcTail {α : Type} [DecidableEq α] : List (α × α) → α × α → List (α × α)
  | [], _ => []
  | q :: l, p => if q = p then l else pcTail l p

lemma pcTail_cons_self {α : Type} [DecidableEq α] (p : α × α) (l : List (α × α)) :
    pcTail (p :: l) p = l := by
  simp [pcTail]

lemma pcTail_cons_of_ne {α : Type} [DecidableEq α] (q p : α × α) (h : q ≠ p)
    (l : List (α × α)) : pcTail (q :: l) p = pcTail l p := by
  have h' : (q = p) = False := propext ⟨h, False.elim⟩
  simp [pcTail, h']

/-- Inversions of the flattened word of a list of adjacent pairs: the pairs
themselves, plus, for each pair, the elements of the remaining word below each
of its entries. -/
lemma pcListInv_flatMap {α : Type} [LinearOrder α] [DecidableEq α] :
    ∀ (l : List (α × α)), l.Nodup →
      listInv (List.flatMap (fun p => [p.1, p.2]) l) =
        (l.map (fun p => if p.2 < p.1 then 1 else 0)).sum +
        (l.map (fun p =>
          ((List.flatMap (fun q => [q.1, q.2]) (pcTail l p)).filter
            (fun x => x < p.1)).length +
          ((List.flatMap (fun q => [q.1, q.2]) (pcTail l p)).filter
            (fun x => x < p.2)).length)).sum
  | [], _ => rfl
  | p :: l, hl => by
    rw [pcFlatMap_cons, pcListInv_pair_append, pcListInv_flatMap l hl.tail]
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    have htail : ∀ q ∈ l, pcTail (p :: l) q = pcTail l q := fun q hq => by
      have hqp : q ≠ p := fun h => by
        rw [h] at hq
        exact hl.notMem hq
      show (if p = q then l else pcTail l q) = pcTail l q
      rw [if_neg (fun h => hqp h.symm)]
    rw [show (List.map (fun q => ((List.flatMap (fun q => [q.1, q.2]) (pcTail (p :: l) q)).filter
            (fun x => x < q.1)).length +
          ((List.flatMap (fun q => [q.1, q.2]) (pcTail (p :: l) q)).filter
            (fun x => x < q.2)).length) l) = List.map (fun q => ((List.flatMap (fun q => [q.1, q.2]) (pcTail l q)).filter
            (fun x => x < q.1)).length +
          ((List.flatMap (fun q => [q.1, q.2]) (pcTail l q)).filter
            (fun x => x < q.2)).length) l from by
      apply List.map_congr_left
      intro q hq
      rw [htail q hq]]
    rw [pcTail_cons_self]
    omega

/-- The crossing number of an arc list: pairs `p` before `q` with
`p.1 < q.1 < p.2 < q.2`. -/
def pcCrossList {n : ℕ} (l : List (Fin n × Fin n)) : ℕ :=
  (l.map fun p => (pcTail l p).filter (fun q => p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) |>.length).sum

lemma pcCrossList_nil {n : ℕ} : pcCrossList ([] : List (Fin n × Fin n)) = 0 := rfl

lemma pcCrossList_cons {n : ℕ} (p : Fin n × Fin n) (l : List (Fin n × Fin n)) (hl : p ∉ l) :
    pcCrossList (p :: l) =
      (l.filter (fun q => p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)).length +
      pcCrossList l := by
  rw [pcCrossList, List.map_cons, List.sum_cons, pcTail_cons_self]
  congr 1
  rw [pcCrossList, List.map_congr_left]
  intro q hq
  rw [show pcTail (p :: l) q = pcTail l q from by
    have hqp : q ≠ p := fun h => by
      rw [h] at hq
      exact hl hq
    show (if p = q then l else pcTail l q) = pcTail l q
    rw [if_neg (fun h => hqp h.symm)]]



/-- For two arcs `(a, b)`, `(c, d)` with `a < b`, `c < d`, `a < c` and `d ≠ b`, the
inversions of `[a, b, c, d]` are `1` when the arcs cross and `2` when the second is
nested in the first. -/
lemma pc_pair_inv {n : ℕ} (a b c d : Fin n) (h1 : a < c) (h2 : a < b) (h3 : c < d)
    (hne : d ≠ b) :
    listInv [a, b, c, d] =
      (if c < b ∧ b < d then 1 else if d < b then 2 else 0) := by
  have hfa : ([b, c, d] : List (Fin n)).filter (fun x => x < a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · rw [hx]; simpa using (by omega : ¬ b < a)
    · rw [hx]; simpa using (by omega : ¬ c < a)
    · rw [hx]; simpa using (by omega : ¬ d < a)
  rw [listInv_cons, listInv_cons, listInv_cons, listInv_cons, listInv, hfa]
  have h3' : ¬ d < c := by omega
  by_cases hcb : c < b
  · by_cases hbd : b < d
    · have hfb : ([c, d] : List (Fin n)).filter (fun x => x < b) = [c] := by
        rw [List.filter_cons]
        have hdb : ¬ d < b := by omega
        simp [hcb, hdb]
      have hfc : ([d] : List (Fin n)).filter (fun x => x < c) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_singleton] at hx
        rw [hx]
        simpa using (by omega : ¬ d < c)
      rw [if_pos ⟨hcb, hbd⟩, hfb, hfc]
      simp
    · have hbd' : ¬ b < d := hbd
      have hdb : d < b := lt_of_le_of_ne (by omega) hne
      have hfb : ([c, d] : List (Fin n)).filter (fun x => x < b) = [c, d] := by
        rw [List.filter_cons]
        simp [hcb, hdb]
      have hfc : ([d] : List (Fin n)).filter (fun x => x < c) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_singleton] at hx
        rw [hx]
        simpa using (by omega : ¬ d < c)
      have hif : (if c < b ∧ b < d then (1 : ℕ) else if d < b then 2 else 0) = 2 := by
        rw [if_neg (by rintro ⟨-, h⟩; exact absurd h hbd'), if_pos hdb]
      rw [hif, hfb, hfc]
      simp
  · have hcb' : ¬ c < b := hcb
    have hfb : ([c, d] : List (Fin n)).filter (fun x => x < b) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · rw [hx]; simpa using (by omega : ¬ c < b)
      · rw [hx]; simpa using (by omega : ¬ d < b)
    have hfc : ([d] : List (Fin n)).filter (fun x => x < c) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]
      simpa using (by omega : ¬ d < c)
    have hndb : ¬ d < b := by omega
    have hif : (if c < b ∧ b < d then (1 : ℕ) else if d < b then 2 else 0) = 0 := by
      rw [if_neg (by rintro ⟨h, -⟩; exact absurd h hcb'), if_neg hndb]
    rw [hif, hfb, hfc]
    simp


/-- Per-arc-pair: the inversions contributed by an earlier arc `(a,b)` against a later
arc `(c,d)` are `1` for a crossing and `2` for a nesting. -/
lemma pc_pair_block {n : ℕ} (a b c d : Fin n) (h1 : a < c) (h2 : a < b) (h3 : c < d)
    (hne : d ≠ b) :
    (([c, d] : List (Fin n)).filter (fun x => x < a)).length +
      (([c, d] : List (Fin n)).filter (fun x => x < b)).length =
      (if c < b ∧ b < d then 1 else 0) + 2 * (if d < b then 1 else 0) := by
  have e1 : ([c, d] : List (Fin n)).filter (fun x => x < a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · rw [hx]; simpa using (by omega : ¬ c < a)
    · rw [hx]; simpa using (by omega : ¬ d < a)
  rw [e1, List.length_nil, Nat.zero_add]
  have e2 : ([c, d] : List (Fin n)).filter (fun x => x < b) =
      if d < b then [c, d] else if c < b then [c] else [] := by
    rw [List.filter_cons]
    by_cases hd : d < b
    · have hc : c < b := lt_trans h3 hd
      simp [hd, hc]
    · by_cases hc : c < b
      · simp [hd, hc]
      · simp [hd, hc]
  rw [e2]
  by_cases hd : d < b
  · rw [if_pos hd, if_pos hd]
    have hnb : ¬ (c < b ∧ b < d) := by omega
    rw [if_neg hnb]
    simp
  · rw [if_neg hd, if_neg hd]
    by_cases hc : c < b
    · rw [if_pos hc, if_pos ⟨hc, by omega⟩]
      simp
    · rw [if_neg hc, if_neg (by omega)]
      simp

/-- Splitting a filter of a flattened arc list. -/
lemma pcFilter_flatMap {α : Type} [LinearOrder α] (p : α) (l : List (α × α)) :
    ((List.flatMap (fun q => [q.1, q.2]) l).filter (fun x => x < p)) =
      List.flatMap (fun q => ([q.1, q.2] : List α).filter (fun x => x < p)) l := by
  rw [List.filter_flatMap]

/-- Two entries contribute their indicator sum to a filter count. -/
lemma pcPairFilterLen {n : ℕ} (q : Fin n × Fin n) (a : Fin n) :
    (([q.1, q.2] : List (Fin n)).filter (fun x => x < a)).length =
      (if q.1 < a then 1 else 0) + (if q.2 < a then 1 else 0) := by
  rw [List.filter_cons, List.filter_cons, List.filter_nil]
  by_cases h1 : q.1 < a <;> by_cases h2 : q.2 < a <;> simp [h1, h2]

/-- The filtered length of a flattened tail is the sum of the indicator blocks. -/
lemma pcTailFilterLen {n : ℕ} (l : List (Fin n × Fin n)) (p : Fin n × Fin n) (a : Fin n) :
    ((List.flatMap (fun q => [q.1, q.2]) (pcTail l p)).filter (fun x => x < a)).length =
      ((pcTail l p).map (fun q =>
        (if q.1 < a then 1 else 0) + (if q.2 < a then 1 else 0))).sum := by
  rw [pcFilter_flatMap, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  exact pcPairFilterLen q a

/-- The tail sum of the flattened arc word, split per arc pair. -/
lemma pcTailSum_eq_block {n : ℕ} (l : List (Fin n × Fin n)) (a : Fin n) :
    (l.map (fun p => ((List.flatMap (fun q => [q.1, q.2]) (pcTail l p)).filter
        (fun x => x < a)).length)).sum =
      (l.map (fun p => ((pcTail l p).map (fun q =>
        (([q.1, q.2] : List (Fin n)).filter (fun x => x < a)).length)).sum)).sum := by
  congr 1
  apply List.map_congr_left
  intro p _
  rw [pcFilter_flatMap, List.length_flatMap]


/-- A list of pairs, summed entrywise against an indicator, as a double sum. -/
lemma pcSum_map_pair {n : ℕ} (l : List (Fin n × Fin n)) (f g : Fin n → ℕ) :
    (l.map (fun q => f q.1 + g q.2)).sum = (l.map (fun q => f q.1)).sum +
      (l.map (fun q => g q.2)).sum := by
  induction l with
  | nil => simp
  | cons q t ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
      List.sum_cons, ih]
    omega

/-- The indicator sum over a tail is the number of tail arcs below `a` in the first
coordinate plus the number below `a` in the second. -/
lemma pcTailBlock {n : ℕ} (l : List (Fin n × Fin n)) (p : Fin n × Fin n) (a : Fin n) :
    ((pcTail l p).map (fun q =>
        (if q.1 < a then 1 else 0) + (if q.2 < a then 1 else 0))).sum =
      ((pcTail l p).filter (fun q => q.1 < a)).length +
        ((pcTail l p).filter (fun q => q.2 < a)).length := by
  induction pcTail l p with
  | nil => simp
  | cons q t ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons, List.filter_cons, ih]
    by_cases h1 : q.1 < a <;> by_cases h2 : q.2 < a <;> simp [h1, h2] <;> omega

/-- The indicator sum of a map over a list equals the length of the filter. -/
private lemma pc_sum_if {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map (fun q => if P q then (1 : ℕ) else 0)).sum = (l.filter (fun q => P q)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases h : P a <;> simp [h] <;> omega

/-- A member of a tail is a member of the list. -/
private lemma pcTail_mem {α : Type} [DecidableEq α] :
    ∀ (l : List (α × α)) (p q : α × α), q ∈ pcTail l p → q ∈ l
  | [], p, q, h => by simp [pcTail] at h
  | r :: t, p, q, h => by
    rw [show pcTail (r :: t) p = if r = p then t else pcTail t p from rfl] at h
    by_cases hr : r = p
    · rw [if_pos hr] at h
      exact List.mem_cons_of_mem _ h
    · rw [if_neg hr] at h
      exact List.mem_cons_of_mem _ (pcTail_mem t p q h)

/-- A nodup list does not occur in its own tail. -/
private lemma pcTail_not_mem_self {α : Type} [DecidableEq α] :
    ∀ (l : List (α × α)) (p : α × α), l.Nodup → p ∉ pcTail l p
  | [], p, _ => by simp [pcTail]
  | r :: t, p, hl => by
    rw [show pcTail (r :: t) p = if r = p then t else pcTail t p from rfl]
    have h1 : r ∉ t := (List.nodup_cons.mp hl).1
    have h2 : t.Nodup := (List.nodup_cons.mp hl).2
    by_cases hr : r = p
    · rw [if_pos hr, ← hr]
      exact h1
    · rw [if_neg hr]
      exact pcTail_not_mem_self t p h2

/-- A pairwise relation on a list holds between an element and anything in its
tail. -/
private lemma pcTail_pairwise {α : Type} [DecidableEq α] :
    ∀ (l : List (α × α)) (p q : α × α) (R : α × α → α × α → Prop),
      l.Pairwise R → p ∈ l → q ∈ pcTail l p → R p q
  | [], p, q, R, _, hp, _ => by simp at hp
  | r :: t, p, q, R, hs, hp, hq => by
    rw [List.pairwise_cons] at hs
    rw [show pcTail (r :: t) p = if r = p then t else pcTail t p from rfl] at hq
    by_cases hr : r = p
    · rw [if_pos hr] at hq
      rw [← hr]
      exact hs.1 q hq
    · rw [if_neg hr] at hq
      have hp' : p ∈ t := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm hr
        · exact h
      exact pcTail_pairwise t p q R hs.2 hp' hq

/-- For an arc list with distinct coordinates, the tail-term sum of the flattened
word is the crossing count plus twice the nesting count. -/
lemma pcTailTerm_eq {n : ℕ} (l : List (Fin n × Fin n)) (hl : l.Nodup)
    (hs : l.Pairwise (fun p q => p.1 ≤ q.1))
    (hlt : ∀ p ∈ l, p.1 < p.2)
    (hinj : ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p = q)
    (hinj2 : ∀ p ∈ l, ∀ q ∈ l, p.2 = q.2 → p = q) :
    (l.map (fun p =>
      ((List.flatMap (fun q => [q.1, q.2]) (pcTail l p)).filter (fun x => x < p.1)).length +
      ((List.flatMap (fun q => [q.1, q.2]) (pcTail l p)).filter (fun x => x < p.2)).length)).sum =
  pcCrossList l + 2 * (l.map (fun p => (pcTail l p).filter
      (fun q => p.1 < q.1 ∧ q.2 < p.2) |>.length)).sum := by
  have hper : ∀ p ∈ l,
      ((List.flatMap (fun q => [q.1, q.2]) (pcTail l p)).filter (fun x => x < p.1)).length +
      ((List.flatMap (fun q => [q.1, q.2]) (pcTail l p)).filter (fun x => x < p.2)).length =
      ((pcTail l p).filter (fun q => p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)).length +
      2 * ((pcTail l p).filter (fun q => p.1 < q.1 ∧ q.2 < p.2)).length := by
    intro p hp
    rw [pcTailFilterLen, pcTailFilterLen, ← List.sum_map_add]
    have hcongr : ∀ q ∈ pcTail l p,
        ((if q.1 < p.1 then 1 else 0) + (if q.2 < p.1 then 1 else 0)) +
          ((if q.1 < p.2 then 1 else 0) + (if q.2 < p.2 then 1 else 0)) =
        (if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then 1 else 0) +
          2 * (if p.1 < q.1 ∧ q.2 < p.2 then 1 else 0) := by
      intro q hq
      have hql : q ∈ l := pcTail_mem l p q hq
      have hqp : q ≠ p := fun h => pcTail_not_mem_self l p hl (h ▸ hq)
      have hle : p.1 ≤ q.1 := pcTail_pairwise l p q (fun p q => p.1 ≤ q.1) hs hp hq
      have h1 : p.1 < q.1 := by
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd (hinj p hp q hql h).symm hqp
      have h2 : p.1 < p.2 := hlt p hp
      have h3 : q.1 < q.2 := hlt q hql
      have hne : q.2 ≠ p.2 := fun h => hqp (hinj2 p hp q hql h.symm).symm
      rw [← pcPairFilterLen q p.1, ← pcPairFilterLen q p.2]
      rw [show (if p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2 then (1 : ℕ) else 0) =
            (if q.1 < p.2 ∧ p.2 < q.2 then 1 else 0) from by
          by_cases h : q.1 < p.2 ∧ p.2 < q.2
          · rw [if_pos ⟨h1, h.1, h.2⟩, if_pos h]
          · rw [if_neg h, if_neg (fun hh => h ⟨hh.2.1, hh.2.2⟩)],
          show (if p.1 < q.1 ∧ q.2 < p.2 then (1 : ℕ) else 0) =
            (if q.2 < p.2 then 1 else 0) from by
          by_cases h : q.2 < p.2
          · rw [if_pos ⟨h1, h⟩, if_pos h]
          · rw [if_neg h, if_neg (fun hh => h hh.2)]]
      exact pc_pair_block p.1 p.2 q.1 q.2 h1 h2 h3 hne
    rw [List.map_congr_left hcongr, List.sum_map_add, List.sum_map_mul_left,
      pc_sum_if, pc_sum_if]
  rw [List.map_congr_left hper, List.sum_map_add, List.sum_map_mul_left]
  rfl

/-! ### Parity of the inversion count under a permutation -/

/-- A filtered length as a sum of indicators. -/
lemma length_filter_eq_sum {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases h : p a <;> simp [h, Nat.add_comm]

lemma even_sum_map {β : Type} (l : List β) (f : β → ℕ) (h : ∀ x ∈ l, Even (f x)) :
    Even (l.map f).sum := by
  induction l with
  | nil => exact Even.zero
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact Even.add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

lemma key_even {n : ℕ} (e : Equiv.Perm (Fin n)) (a x : Fin n) :
    Even ((if e x < e a then 1 else 0) + (if x < a then 1 else 0) +
      (if x < a ∧ e a < e x then 1 else 0) + (if a < x ∧ e x < e a then 1 else 0)) := by
  rcases lt_trichotomy x a with h | h | h
  · have h1 : ¬ a < x := by omega
    by_cases hex : e x < e a
    · have h2 : ¬ e a < e x := by omega
      rw [if_pos hex, if_pos h, if_neg (by omega : ¬ (x < a ∧ e a < e x)),
        if_neg (by omega : ¬ (a < x ∧ e x < e a))]
      norm_num
    · by_cases hea : e a < e x
      · rw [if_neg hex, if_pos h, if_pos (by omega : x < a ∧ e a < e x),
          if_neg (by omega : ¬ (a < x ∧ e x < e a))]
        norm_num
      · exfalso
        have heq : e x = e a := le_antisymm (le_of_not_gt hea) (le_of_not_gt hex)
        exact absurd (e.injective heq) (ne_of_lt h)
  · subst h
    simp
  · have h1 : ¬ x < a := by omega
    by_cases hex : e x < e a
    · have h2 : ¬ e a < e x := by omega
      rw [if_pos hex, if_neg h1, if_neg (by omega : ¬ (x < a ∧ e a < e x)),
        if_pos (by omega : a < x ∧ e x < e a)]
      norm_num
    · by_cases hea : e a < e x
      · rw [if_neg hex, if_neg h1, if_neg (by omega : ¬ (x < a ∧ e a < e x)),
          if_neg (by omega : ¬ (a < x ∧ e x < e a))]
        norm_num
      · exfalso
        have heq : e x = e a := le_antisymm (le_of_not_gt hea) (le_of_not_gt hex)
        exact absurd (e.injective heq) (ne_of_gt h)

lemma step_parity {n : ℕ} (e : Equiv.Perm (Fin n)) (a : Fin n) (l : List (Fin n)) :
    Even (((l.map e).filter (fun b => b < e a)).length + (l.filter (fun b => b < a)).length +
      (l.filter (fun x => x < a ∧ e a < e x)).length +
      (l.filter (fun x => a < x ∧ e x < e a)).length) := by
  rw [length_filter_eq_sum (l.map e) (fun b => b < e a),
    length_filter_eq_sum l (fun b => b < a),
    length_filter_eq_sum l (fun x => x < a ∧ e a < e x),
    length_filter_eq_sum l (fun x => a < x ∧ e x < e a)]
  simp only [List.map_map, Function.comp_apply]
  rw [← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_add]
  apply even_sum_map
  intro x _
  exact key_even e a x

def crossInv {n : ℕ} (e : Equiv.Perm (Fin n)) (w : List (Fin n)) : ℕ :=
  (w.map fun x => (w.filter (fun y => y < x ∧ e x < e y)).length).sum

lemma crossInv_nil {n : ℕ} (e : Equiv.Perm (Fin n)) : crossInv e [] = 0 := rfl

lemma filter_cons_length {α : Type} (a : α) (l : List α) (p : α → Bool) :
    ((a :: l).filter p).length = (if p a then 1 else 0) + (l.filter p).length := by
  rw [List.filter_cons]
  by_cases h : p a <;> simp [h, Nat.add_comm]

lemma crossInv_cons {n : ℕ} (e : Equiv.Perm (Fin n)) (a : Fin n) (l : List (Fin n)) :
    crossInv e (a :: l) = (l.filter (fun y => y < a ∧ e a < e y)).length +
      ((l.map (fun x => if a < x ∧ e x < e a then 1 else 0)).sum + crossInv e l) := by
  unfold crossInv
  rw [List.map_cons, List.sum_cons]
  have h0 : ((a :: l).filter (fun y => y < a ∧ e a < e y)).length =
      (l.filter (fun y => y < a ∧ e a < e y)).length := by
    rw [List.filter_cons]; simp
  rw [h0, show (l.map (fun x => ((a :: l).filter (fun y => y < x ∧ e x < e y)).length)).sum =
      (l.map (fun x => (if a < x ∧ e x < e a then 1 else 0) +
        (l.filter (fun y => y < x ∧ e x < e y)).length)).sum from by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [filter_cons_length]
    simp only [decide_eq_true_eq]]
  rw [List.sum_map_add]

lemma sum_filter_toFinset {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ l.toFinset, if p x then 1 else 0) = (l.filter p).length := by
  rw [List.sum_toFinset _ hl, length_filter_eq_sum]

lemma crossInv_eq_sum_finset {n : ℕ} (e : Equiv.Perm (Fin n)) (w : List (Fin n))
    (hw : w.Nodup) :
    crossInv e w = ∑ x ∈ w.toFinset, ∑ y ∈ w.toFinset, if y < x ∧ e x < e y then 1 else 0 := by
  unfold crossInv
  rw [← List.sum_toFinset _ hw]
  apply Finset.sum_congr rfl
  intro x _
  exact (sum_filter_toFinset w hw (fun y => y < x ∧ e x < e y)).symm

lemma invNum_eq_sum {n : ℕ} (e : Equiv.Perm (Fin n)) :
    invNum e = ∑ p : Fin n × Fin n, if p.1 < p.2 ∧ e p.2 < e p.1 then 1 else 0 := by
  rw [invNum, Finset.card_filter]

lemma crossInv_eq_invNum {n : ℕ} (e : Equiv.Perm (Fin n)) (w : List (Fin n)) (hw : w.Nodup)
    (hfull : ∀ x, x ∈ w) : crossInv e w = invNum e := by
  rw [crossInv_eq_sum_finset e w hw]
  have hwuniv : w.toFinset = Finset.univ := by
    ext x
    simp [hfull x]
  rw [hwuniv]
  have h1 : (∑ x : Fin n, ∑ y : Fin n, if y < x ∧ e x < e y then (1:ℕ) else 0) =
      ∑ p : Fin n × Fin n, (if p.2 < p.1 ∧ e p.1 < e p.2 then (1:ℕ) else 0) := by
    rw [← Finset.sum_product (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (fun p : Fin n × Fin n => if p.2 < p.1 ∧ e p.1 < e p.2 then (1:ℕ) else 0)]
    rfl
  rw [h1, invNum_eq_sum]
  exact Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))
    (fun p : Fin n × Fin n => if p.1 < p.2 ∧ e p.2 < e p.1 then (1:ℕ) else 0)

lemma even_listInv_map {n : ℕ} (e : Equiv.Perm (Fin n)) (w : List (Fin n)) :
    Even (listInv (w.map e) + listInv w + crossInv e w) := by
  induction w with
  | nil => rw [List.map_nil, crossInv_nil]; exact Even.zero
  | cons a l ih =>
    rw [List.map_cons, listInv_cons, listInv_cons, crossInv_cons]
    have h4 : (l.map (fun x => if a < x ∧ e x < e a then 1 else 0)).sum =
        (l.filter (fun x => a < x ∧ e x < e a)).length :=
      (length_filter_eq_sum l (fun x => a < x ∧ e x < e a)).symm
    rw [h4]
    have hstep := step_parity e a l
    have hsum : Even ((((l.map e).filter (fun b => b < e a)).length +
        (l.filter (fun b => b < a)).length +
        (l.filter (fun x => x < a ∧ e a < e x)).length +
        (l.filter (fun x => a < x ∧ e x < e a)).length) +
        (listInv (l.map e) + listInv l + crossInv e l)) := Even.add hstep ih
    convert hsum using 1
    omega

lemma mod_two_eq_of_even_add {A B C : ℕ} (h : Even (A + B + C)) : A % 2 = (B + C) % 2 := by
  have h' : Even (A + (B + C)) := by rwa [Nat.add_assoc] at h
  have hiff : Even A ↔ Even (B + C) := Nat.even_add.mp h'
  rcases Nat.mod_two_eq_zero_or_one A with hA | hA
  · rcases Nat.mod_two_eq_zero_or_one (B + C) with hBC | hBC
    · rw [hA, hBC]
    · exfalso
      have h2 : Even (B + C) := hiff.mp (by rw [Nat.even_iff]; exact hA)
      rw [Nat.even_iff, hBC] at h2
      exact absurd h2 (by norm_num)
  · rcases Nat.mod_two_eq_zero_or_one (B + C) with hBC | hBC
    · exfalso
      have h2 : Even A := hiff.mpr (by rw [Nat.even_iff]; exact hBC)
      rw [Nat.even_iff, hA] at h2
      exact absurd h2 (by norm_num)
    · rw [hA, hBC]

lemma listInv_map_mod {n : ℕ} (e : Equiv.Perm (Fin n)) :
    ∀ (w : List (Fin n)), w.Nodup → (∀ x, x ∈ w) →
      listInv (w.map e) % 2 = (listInv w + invNum e) % 2 := by
  intro w hw hfull
  have h := even_listInv_map e w
  rw [crossInv_eq_invNum e w hw hfull] at h
  exact mod_two_eq_of_even_add h

lemma neg_one_pow_invNum_eq_sign {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (-1 : ℤ) ^ invNum e = (e.sign : ℤ) := by
  rcases n with _ | _ | m
  · have he : e = 1 := Equiv.ext (fun i => i.elim0)
    subst he
    decide
  · haveI : Subsingleton (Fin (0 + 1)) := ⟨fun a b => Fin.ext (by omega)⟩
    have he : e = 1 := Subsingleton.elim e 1
    subst he
    decide
  · exact (sign_eq_neg_one_pow_invNum (by omega) e).symm


end Det

end Det

namespace Det
namespace PfCanon3

variable {n : ℕ}

/-- The canonical form is congruent to the matrix with the block values
reversed: `canonicalEntry n b` and `canonicalEntry n b'` agree at `(i,j)` when
`b` and `b'` agree on every block index up to `n/2`. -/
lemma canonicalEntry_eq_of_blocks (b : ℕ → ℤ) (B : Matrix (Fin n) (Fin n) ℤ)
    (hB : ∀ k, k < n / 2 + 1 → ∀ i j : Fin n, (i : ℕ) / 2 = k → (j : ℕ) / 2 = k →
      B i j = canonicalEntry n b i j)
    (hzero : ∀ i j : Fin n, (i : ℕ) / 2 ≠ (j : ℕ) / 2 → B i j = 0) :
    B = canonicalEntry n b := by
  ext i j
  by_cases h : (i : ℕ) / 2 = (j : ℕ) / 2
  · exact hB ((i : ℕ) / 2) (by have := i.isLt; omega) i j rfl h.symm
  · rw [hzero i j h]
    unfold canonicalEntry
    by_cases hij : i = j
    · rw [if_pos hij]
    · rw [if_neg hij, if_neg h]

end PfCanon3

namespace Det
namespace PfCanon3

variable {n : ℕ}

/-- The complementary index map of the first two indices: `Fin m → Fin (m+2)`
avoiding `0` and `1`. -/
def tailEmb (m : ℕ) : Fin m → Fin (m + 2) :=
  fun a => ⟨(a : ℕ) + 2, by have := a.isLt; omega⟩

lemma tailEmb_val (m : ℕ) (a : Fin m) : (tailEmb m a : ℕ) = (a : ℕ) + 2 := rfl

lemma tailEmb_strictMono (m : ℕ) : StrictMono (tailEmb m) :=
  fun a b h => by
    show (a : ℕ) + 2 < (b : ℕ) + 2
    omega

lemma tailEmb_mem (m : ℕ) (a : Fin m) :
    tailEmb m a ∈ (Finset.univ \ {(0 : Fin (m + 2)), 1} : Finset (Fin (m + 2))) := by
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨Finset.mem_univ _, ?_⟩
  rintro (h | h)
  · have := congrArg Fin.val h
    simp only [tailEmb_val, Fin.val_zero] at this
    omega
  · have := congrArg Fin.val h
    simp only [tailEmb_val, Fin.val_one] at this
    omega

/-- The enumeration of the complement of `{0,1}` is the shift by two. -/
lemma orderEmb_tail (m : ℕ) :
    (fun a : Fin m => (Finset.univ \ {(0 : Fin (m + 2)), 1}).orderEmbOfFin (by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have h : ({0, 1} : Finset (Fin (m + 2))).card = 2 := by
        rw [Finset.card_pair]
        intro h
        exact absurd (congrArg Fin.val h) (by simp)
      omega) a) = tailEmb m :=
  (Finset.orderEmbOfFin_unique _ (fun a => tailEmb_mem m a) (tailEmb_strictMono m)).symm

end PfCanon3

namespace Det
namespace PfCanon3

variable {n : ℕ}

/-- The entries of `E n p q s` away from `(p, q)` and the diagonal are zero. -/
lemma E_apply_eq_zero (p q : Fin n) (s : ℤ) (i j : Fin n) (hij : i ≠ j) (h : ¬ (i = p ∧ j = q)) :
    E n p q s i j = 0 := by
  rw [E]
  rw [if_neg h, if_neg hij]

/-- The entries of `E n p q s` at `(p, q)` are `s`. -/
lemma E_apply_pq (p q : Fin n) (s : ℤ) : E n p q s p q = s := by
  rw [E, if_pos ⟨rfl, rfl⟩]

/-- The diagonal entries of `E n p q s` are `1`. -/
lemma E_apply_diag (p q : Fin n) (hpq : p ≠ q) (s : ℤ) (i : Fin n) : E n p q s i i = 1 := by
  rw [E]
  by_cases h : i = p ∧ i = q
  · exact absurd (h.1.symm.trans h.2) hpq
  · rw [if_neg h, if_pos rfl]

end PfCanon3

namespace Det
namespace PfCanon3

variable {n : ℕ}

/-- Left multiplication by `E q p s` only changes row `q`. -/
lemma E_mul_apply_of_ne (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i j : Fin n) (hi : i ≠ q) :
    (E n q p s * A) i j = A i j := by
  rw [E_mul_row n A p q hpq s]
  simp [hi]

/-- Left multiplication by `E q p s` adds `s` times row `p` to row `q`. -/
lemma E_mul_apply_q (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (j : Fin n) :
    (E n q p s * A) q j = A q j + s * A p j := by
  rw [E_mul_row n A p q hpq s]
  simp

/-- Right multiplication by `E p q s` adds `s` times column `p` to column `q`. -/
lemma mul_E_apply_q (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i : Fin n) :
    (A * E n p q s) i q = A i q + s * A i p := by
  rw [mul_E_column n A p q hpq s]
  simp

/-- Right multiplication by `E p q s` only changes column `q`. -/
lemma mul_E_apply_of_ne (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i j : Fin n) (hj : j ≠ q) :
    (A * E n p q s) i j = A i j := by
  rw [mul_E_column n A p q hpq s]
  simp [hj]

end PfCanon3

namespace Det
namespace PfCanon3

variable {n : ℕ}

/-- The two-row/column operation `E q p s * (A * E p q s)` is `A` with the
`{p,q}` block replaced by `[[0, c], [d, f]]` and all other entries unchanged. -/
lemma E_op_eq_update (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ) :
    E n q p s * (A * E n p q s) =
      fun i j =>
        if i = q ∧ j = q then A q q + s * A p q + (s * A q p + s * (s * A p p))
        else if i = q then A q j + s * A p j
        else if j = q then A i q + s * A i p
        else A i j := by
  ext i j
  by_cases hi : i = q <;> by_cases hj : j = q
  · rw [if_pos ⟨hi, hj⟩]
    have h1 := E_mul_row n A p q hpq s
    have h2 := mul_E_column n (E n q p s * A) p q hpq s
    have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
    rw [← hA', h2, h1]
    rw [hi, hj]
    simp
    ring
  · rw [if_neg (by tauto), if_pos hi]
    have h1 := E_mul_row n A p q hpq s
    have h2 := mul_E_column n (E n q p s * A) p q hpq s
    have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
    rw [← hA', h2, h1]
    rw [hi]
    simp [hj]
  · rw [if_neg (by tauto), if_neg hi]
    have h1 := E_mul_row n A p q hpq s
    have h2 := mul_E_column n (E n q p s * A) p q hpq s
    have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
    rw [← hA', h2, h1]
    rw [hj]
    simp [hi]
  · rw [if_neg (by tauto), if_neg hi, if_neg hj]
    have h1 := E_mul_row n A p q hpq s
    have h2 := mul_E_column n (E n q p s * A) p q hpq s
    have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
    rw [← hA', h2, h1]
    simp [hi, hj]

end PfCanon3

namespace Det
namespace PfCanon3

variable {n : ℕ}

/-- The operation `E q p s * (A * E p q s)` leaves entries with both indices
outside `{p, q}` unchanged. -/
lemma E_op_off (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i j : Fin n) (hiq : i ≠ q) (hjq : j ≠ q) :
    (E n q p s * (A * E n p q s)) i j = A i j := by
  have h1 := E_mul_row n A p q hpq s
  have h2 := mul_E_column n (E n q p s * A) p q hpq s
  have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
  rw [← hA', h2, h1]
  simp [hiq, hjq]

/-- The `(p,p)` entry of the operation is `0` for antisymmetric `A`. -/
lemma E_op_pp (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A) (p q : Fin n)
    (hpq : p ≠ q) (s : ℤ) :
    (E n q p s * (A * E n p q s)) p p = 0 := by
  have h1 := E_mul_row n A p q hpq s
  have h2 := mul_E_column n (E n q p s * A) p q hpq s
  have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
  rw [← hA', h2, h1]
  simp [hpq, hpq.symm, hA.1 p]

/-- The `(q,q)` entry of the operation. -/
lemma E_op_qq (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ) :
    (E n q p s * (A * E n p q s)) q q =
      A q q + s * A p q + (s * A q p + s * (s * A p p)) := by
  have h1 := E_mul_row n A p q hpq s
  have h2 := mul_E_column n (E n q p s * A) p q hpq s
  have hA' : E n q p s * A * E n p q s = E n q p s * (A * E n p q s) := Matrix.mul_assoc _ _ _
  rw [← hA', h2, h1]
  simp
  ring

end PfCanon3

namespace Det
namespace PfCanon3

variable {n : ℕ}

/-- After the operation on the block `{p,q}` of an antisymmetric matrix the block
is canonical: `[[0, A p q], [-A p q, 0]]`. -/
lemma canon_block_step (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (p q : Fin n) (hpq : p ≠ q) :
    ∃ (s : ℤ) (B : Matrix (Fin n) (Fin n) ℤ), IsAntisymmetric n B ∧
      B = E n q p s * (A * E n p q s) ∧
      B p q = A p q ∧ B q p = -A p q ∧ B p p = 0 ∧ B q q = 0 ∧
      (∀ i j : Fin n, i ≠ p → i ≠ q → j ≠ p → j ≠ q → B i j = A i j) := by
  have hpp0 : A p p = 0 := hA.1 p
  have hqq0 : A q q = 0 := hA.1 q
  have hsum : A p q + A q p = 0 := by
    have := hA.2 p q
    linarith
  by_cases hpq0 : A p q = 0
  · have hqp0 : A q p = 0 := by linarith
    have hone : E n q p (0 : ℤ) * (A * E n p q 0) = A := by
      have h1 : E n p q (0 : ℤ) = 1 := by
        ext i j
        by_cases h : i = p ∧ j = q
        · rw [E, if_pos h]
          rw [Matrix.one_apply_ne (by rintro rfl; exact hpq (h.1.symm.trans h.2))]
        · rw [E, if_neg h]
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg hij, Matrix.one_apply_ne hij]
      have h2 : E n q p (0 : ℤ) = 1 := by
        ext i j
        by_cases h : i = q ∧ j = p
        · rw [E, if_pos h]
          rw [Matrix.one_apply_ne (by rintro rfl; exact hpq (h.2.symm.trans h.1))]
        · rw [E, if_neg h]
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg hij, Matrix.one_apply_ne hij]
      rw [h1, h2, Matrix.mul_one, Matrix.one_mul]
    exact ⟨0, A, hA, hone.symm, rfl, by rw [hqp0, hpq0, neg_zero], hpp0, hqq0,
      fun i j _ _ _ _ => rfl⟩
  · have hqp : A q p = -A p q := by linarith
    have hdm : A p q ∣ -A q p := by
      rw [show -A q p = A p q from by rw [hqp]; ring]
    have hdiveq : -A q p / A p q * A p q = -A q p := Int.ediv_mul_cancel hdm
    refine ⟨-A q p / A p q,
      E n q p (-A q p / A p q) * (A * E n p q (-A q p / A p q)),
      (antisymmetric_row_column_ops n A hA p q hpq _).1, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := E_mul_row n A p q hpq (-A q p / A p q)
      have h2 := mul_E_column n (E n q p (-A q p / A p q) * A) p q hpq (-A q p / A p q)
      have hA' : E n q p (-A q p / A p q) * A * E n p q (-A q p / A p q) =
          E n q p (-A q p / A p q) * (A * E n p q (-A q p / A p q)) := Matrix.mul_assoc _ _ _
      rw [← hA', h2, h1]
      simp [hpq, hpp0]
    · have h1 := E_mul_row n A p q hpq (-A q p / A p q)
      have h2 := mul_E_column n (E n q p (-A q p / A p q) * A) p q hpq (-A q p / A p q)
      have hA' : E n q p (-A q p / A p q) * A * E n p q (-A q p / A p q) =
          E n q p (-A q p / A p q) * (A * E n p q (-A q p / A p q)) := Matrix.mul_assoc _ _ _
      rw [← hA', h2, h1]
      have hd : -A q p / A p q * A p q = -A q p := hdiveq
      simp only [if_neg hpq]
      rw [hpp0, mul_zero, add_zero]
      rw [hqp]
      simp
    · have h1 := E_mul_row n A p q hpq (-A q p / A p q)
      have h2 := mul_E_column n (E n q p (-A q p / A p q) * A) p q hpq (-A q p / A p q)
      have hA' : E n q p (-A q p / A p q) * A * E n p q (-A q p / A p q) =
          E n q p (-A q p / A p q) * (A * E n p q (-A q p / A p q)) := Matrix.mul_assoc _ _ _
      rw [← hA', h2, h1]
      simp [hpq, hpp0]
    · have h1 := E_mul_row n A p q hpq (-A q p / A p q)
      have h2 := mul_E_column n (E n q p (-A q p / A p q) * A) p q hpq (-A q p / A p q)
      have hA' : E n q p (-A q p / A p q) * A * E n p q (-A q p / A p q) =
          E n q p (-A q p / A p q) * (A * E n p q (-A q p / A p q)) := Matrix.mul_assoc _ _ _
      rw [← hA', h2, h1]
      simp [hqq0, hpp0, hqp, hdiveq]
      
    · intro i j hip hiq hjp hjq
      have h1 := E_mul_row n A p q hpq (-A q p / A p q)
      have h2 := mul_E_column n (E n q p (-A q p / A p q) * A) p q hpq (-A q p / A p q)
      have hA' : E n q p (-A q p / A p q) * A * E n p q (-A q p / A p q) =
          E n q p (-A q p / A p q) * (A * E n p q (-A q p / A p q)) := Matrix.mul_assoc _ _ _
      rw [← hA', h2, h1]
      simp [hiq, hjq]

end PfCanon3

namespace Det
namespace PfCanonInd

/-- An antisymmetric matrix has zero off-diagonal entries unless some entry is
nonzero. -/
lemma exists_ne_zero_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (h : A ≠ 0) : ∃ i j : Fin n, i ≠ j ∧ A i j ≠ 0 := by
  by_contra hc
  apply h
  ext i j
  by_cases hij : i = j
  · subst hij
    exact hA.1 i
  · exact not_not.mp (fun hne => hc ⟨i, j, hij, hne⟩)

end PfCanonInd

namespace Det
namespace PfCanonInd

/-- Padding an antisymmetric matrix by a zero first block stays antisymmetric. -/
lemma isAntisymmetric_pad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A) :
    IsAntisymmetric (2 + n)
      (Matrix.reindex (m := Fin 2 ⊕ Fin n) (n := Fin 2 ⊕ Fin n) finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℤ) (0 : Matrix (Fin 2) (Fin n) ℤ)
          (0 : Matrix (Fin n) (Fin 2) ℤ) A)) := by
  rw [Matrix.reindex_apply]
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rcases hx : finSumFinEquiv.symm x with a | a
    · rw [Matrix.submatrix_apply, hx, Matrix.fromBlocks_apply₁₁]
      simp
    · rw [Matrix.submatrix_apply, hx, Matrix.fromBlocks_apply₂₂]
      exact hA.1 a
  · rcases hx : finSumFinEquiv.symm x with a | a <;> rcases hy : finSumFinEquiv.symm y with c | c
    · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₁,
        Matrix.zero_apply]
      ring
    · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      ring
    · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      ring
    · simp only [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₂₂]
      exact hA.2 a c

end PfCanonInd

namespace Det
namespace PfCanonInd

/-- The complement embedding of a block `{p,q}`: the increasing enumeration of
`Fin n \ {p, q}`. -/
noncomputable def complEmb {n : ℕ} (p q : Fin n) (hpq : p ≠ q) : Fin (n - 2) → Fin n :=
  fun a => (Finset.orderEmbOfFin (Finset.univ \ {p, q}) (by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hpq])) a

/-- The complement embedding avoids `p` and `q`. -/
lemma complEmb_mem {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (a : Fin (n - 2)) :
    complEmb p q hpq a ∈ (Finset.univ \ {p, q} : Finset (Fin n)) :=
  Finset.orderEmbOfFin_mem _ _ _

lemma complEmb_ne_p {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (a : Fin (n - 2)) :
    complEmb p q hpq a ≠ p := by
  have h := complEmb_mem p q hpq a
  rw [Finset.mem_sdiff, Finset.mem_insert] at h
  exact fun hh => h.2 (Or.inl hh)

lemma complEmb_ne_q {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (a : Fin (n - 2)) :
    complEmb p q hpq a ≠ q := by
  have h := complEmb_mem p q hpq a
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at h
  exact fun hh => h.2 (Or.inr hh)

/-- The complement embedding is strictly monotone. -/
lemma complEmb_strictMono {n : ℕ} (p q : Fin n) (hpq : p ≠ q) :
    StrictMono (complEmb p q hpq) :=
  (Finset.orderEmbOfFin (Finset.univ \ {p, q}) _).strictMono

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- Splitting a matrix along the sum decomposition: the two diagonal blocks and
the cross blocks. -/
lemma submatrix_sum_split (M : Matrix (Fin (2 + n)) (Fin (2 + n)) ℤ) :
    M = Matrix.reindex (m := Fin 2 ⊕ Fin n) (n := Fin 2 ⊕ Fin n) (finSumFinEquiv (m := 2) (n := n)) (finSumFinEquiv (m := 2) (n := n))
      (Matrix.fromBlocks
        (M.submatrix (fun a : Fin 2 => (finSumFinEquiv (m := 2) (n := n)) ((Sum.inl a : Fin 2 ⊕ Fin n)))
          (fun a : Fin 2 => (finSumFinEquiv (m := 2) (n := n)) ((Sum.inl a : Fin 2 ⊕ Fin n))))
        (M.submatrix (fun a : Fin 2 => (finSumFinEquiv (m := 2) (n := n)) ((Sum.inl a : Fin 2 ⊕ Fin n)))
          (fun a : Fin n => (finSumFinEquiv (m := 2) (n := n)) ((Sum.inr a : Fin 2 ⊕ Fin n))))
        (M.submatrix (fun a : Fin n => (finSumFinEquiv (m := 2) (n := n)) ((Sum.inr a : Fin 2 ⊕ Fin n)))
          (fun a : Fin 2 => (finSumFinEquiv (m := 2) (n := n)) ((Sum.inl a : Fin 2 ⊕ Fin n))))
        (M.submatrix (fun a : Fin n => (finSumFinEquiv (m := 2) (n := n)) ((Sum.inr a : Fin 2 ⊕ Fin n)))
          (fun a : Fin n => (finSumFinEquiv (m := 2) (n := n)) ((Sum.inr a : Fin 2 ⊕ Fin n))))) := by
  rw [Matrix.reindex_apply]
  ext i j
  rcases hx : finSumFinEquiv.symm i with a | a <;> rcases hy : finSumFinEquiv.symm j with c | c
  · rw [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₁]
    congr 2
    · exact (Eq.trans (congrArg _ hx.symm) (Equiv.apply_symm_apply finSumFinEquiv _)).symm
    · exact (Eq.trans (congrArg _ hy.symm) (Equiv.apply_symm_apply finSumFinEquiv _)).symm
  · rw [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₁₂]
    congr 2
    · exact (Eq.trans (congrArg _ hx.symm) (Equiv.apply_symm_apply finSumFinEquiv _)).symm
    · exact (Eq.trans (congrArg _ hy.symm) (Equiv.apply_symm_apply finSumFinEquiv _)).symm
  · rw [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₂₁]
    congr 2
    · exact (Eq.trans (congrArg _ hx.symm) (Equiv.apply_symm_apply finSumFinEquiv _)).symm
    · exact (Eq.trans (congrArg _ hy.symm) (Equiv.apply_symm_apply finSumFinEquiv _)).symm
  · rw [Matrix.submatrix_apply, hx, hy, Matrix.fromBlocks_apply₂₂]
    congr 2
    · exact (Eq.trans (congrArg _ hx.symm) (Equiv.apply_symm_apply finSumFinEquiv _)).symm
    · exact (Eq.trans (congrArg _ hy.symm) (Equiv.apply_symm_apply finSumFinEquiv _)).symm

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- A matrix `M` with `M i j = ∑ k, P k i * D k k * Q k j` for diagonal `D` factors
as `Pᵀ * D * Q`. -/
lemma eq_transpose_mul_diag_mul {m : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (P Q : Matrix (Fin m) (Fin n) ℤ) (D : Matrix (Fin m) (Fin m) ℤ) (hD : ∀ k l, k ≠ l → D k l = 0)
    (h : ∀ i j, M i j = ∑ k, P k i * D k k * Q k j) :
    M = Pᵀ * D * Q := by
  ext i j
  rw [h i j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hinner : ∀ k : Fin m, (∑ l, P l i * D l k) = P k i * D k k := by
    intro k
    rw [Finset.sum_eq_single k]
    · intro l _ hl
      rw [hD l k hl, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hstep : ∀ k : Fin m, (∑ l, P l i * D l k) * Q k j = P k i * D k k * Q k j :=
    fun k => by rw [hinner k]
  rw [Finset.sum_congr rfl (fun k _ => hstep k)]

end PfCanonInd

namespace Det
namespace PfCanonInd

/-- A nonzero integer vector has a nonzero entry. -/
lemma exists_ne_zero_coord {m : ℕ} (v : Fin m → ℤ) (h : v ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra hc
  apply h
  funext i
  exact not_not.mp (fun hi => hc ⟨i, hi⟩)

/-- A nonzero matrix has a nonzero entry. -/
lemma exists_ne_zero_matrix_entry {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (h : M ≠ 0) :
    ∃ i j, M i j ≠ 0 := by
  by_contra hc
  apply h
  ext i j
  exact not_not.mp (fun hi => hc ⟨i, j, hi⟩)

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- Congruence is compatible with reindexing:
`(eᵀ X e)ᵀ * (eᵀ M e) * (eᵀ Y e) = eᵀ (Xᵀ M Y) e`. -/
lemma reindex_congruence {m : ℕ} (e : Fin n ≃ Fin m)
    (X M Y : Matrix (Fin n) (Fin n) ℤ) :
    ((Matrix.reindex e e X)ᵀ * (Matrix.reindex e e M) * (Matrix.reindex e e Y)) =
      Matrix.reindex e e (Xᵀ * M * Y) := by
  rw [Matrix.reindex_apply] at *
  rw [Matrix.transpose_submatrix]
  rw [show (reindex e e) M = M.submatrix (⇑e.symm) (⇑e.symm) from rfl,
    show (reindex e e) Y = Y.submatrix (⇑e.symm) (⇑e.symm) from rfl]
  rw [← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective]
  rw [← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective]
  congr 1

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

lemma canonicalEntry_shift2 (d : ℕ → ℤ) (a c : Fin n) :
    canonicalEntry (2 + n) (fun k => if k = 0 then (0 : ℤ) else d (k - 1))
      (⟨2 + (a : ℕ), by omega⟩ : Fin (2 + n))
      (⟨2 + (c : ℕ), by omega⟩ : Fin (2 + n)) = canonicalEntry n d a c := by
  unfold canonicalEntry
  have hdiv : ∀ x : ℕ, (2 + x) / 2 = x / 2 + 1 := fun x => by omega
  have hmod : ∀ x : ℕ, (2 + x) % 2 = x % 2 := fun x => by omega
  have hb : ∀ k : ℕ, (fun k => if k = 0 then (0 : ℤ) else d (k - 1)) (k + 1) = d k := by
    intro k
    show (if k + 1 = 0 then (0 : ℤ) else d (k + 1 - 1)) = d k
    rw [if_neg (by omega)]
    congr 1
  rw [hdiv, hdiv, hmod]
  by_cases hac : a = c
  · rw [if_pos (by
      have : (a : ℕ) = (c : ℕ) := congrArg Fin.val hac
      exact Fin.ext (by simp [this])), if_pos hac]
  · rw [if_neg (by
      intro h
      exact hac (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))), if_neg hac]
    by_cases h : (a : ℕ) / 2 = (c : ℕ) / 2
    · rw [if_pos (by omega : (a : ℕ) / 2 + 1 = (c : ℕ) / 2 + 1), if_pos h]
      by_cases ha2 : (a : ℕ) % 2 = 0
      · rw [if_pos ha2, if_pos ha2]
        exact hb ((a : ℕ) / 2)
      · rw [if_neg ha2, if_neg ha2]
        exact congrArg Neg.neg (hb ((a : ℕ) / 2))
    · rw [if_neg (by omega), if_neg h]

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

lemma canonicalEntry_shift2 (d : ℕ → ℤ) (a c : Fin n) :
    canonicalEntry (2 + n) (fun k => if k = 0 then (0 : ℤ) else d (k - 1))
      (⟨2 + (a : ℕ), by omega⟩ : Fin (2 + n))
      (⟨2 + (c : ℕ), by omega⟩ : Fin (2 + n)) = canonicalEntry n d a c := by
  unfold canonicalEntry
  have hdiv : ∀ x : ℕ, (2 + x) / 2 = x / 2 + 1 := fun x => by omega
  have hmod : ∀ x : ℕ, (2 + x) % 2 = x % 2 := fun x => by omega
  have hb : ∀ k : ℕ, (fun k => if k = 0 then (0 : ℤ) else d (k - 1)) (k + 1) = d k := by
    intro k
    show (if k + 1 = 0 then (0 : ℤ) else d (k + 1 - 1)) = d k
    rw [if_neg (by omega)]
    congr 1
  rw [hdiv, hdiv, hmod]
  by_cases hac : a = c
  · rw [if_pos (by
      have : (a : ℕ) = (c : ℕ) := congrArg Fin.val hac
      exact Fin.ext (by simp [this])), if_pos hac]
  · rw [if_neg (by
      intro h
      exact hac (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))), if_neg hac]
    by_cases h : (a : ℕ) / 2 = (c : ℕ) / 2
    · rw [if_pos (by omega : (a : ℕ) / 2 + 1 = (c : ℕ) / 2 + 1), if_pos h]
      by_cases ha2 : (a : ℕ) % 2 = 0
      · rw [if_pos ha2, if_pos ha2]
        exact hb ((a : ℕ) / 2)
      · rw [if_neg ha2, if_neg ha2]
        exact congrArg Neg.neg (hb ((a : ℕ) / 2))
    · rw [if_neg (by omega), if_neg h]


/-- The first block of the padded canonical form vanishes. -/
lemma canonicalEntry_pad_first (d : ℕ → ℤ) (a c : Fin 2) :
    (Matrix.reindex (m := Fin 2 ⊕ Fin n) (n := Fin 2 ⊕ Fin n)
        (finSumFinEquiv (m := 2) (n := n)) (finSumFinEquiv (m := 2) (n := n))
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℤ) (0 : Matrix (Fin 2) (Fin n) ℤ)
          (0 : Matrix (Fin n) (Fin 2) ℤ) (canonicalEntry n d)))
      (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl c)) = 0 := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]

/-- The tail of the padded canonical form is the canonical form. -/
lemma canonicalEntry_pad_tail (d : ℕ → ℤ) (a c : Fin n) :
    (Matrix.reindex (m := Fin 2 ⊕ Fin n) (n := Fin 2 ⊕ Fin n)
        (finSumFinEquiv (m := 2) (n := n)) (finSumFinEquiv (m := 2) (n := n))
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℤ) (0 : Matrix (Fin 2) (Fin n) ℤ)
          (0 : Matrix (Fin n) (Fin 2) ℤ) (canonicalEntry n d)))
      (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr c)) = canonicalEntry n d a c := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

/-- The mixed entries of the padded canonical form vanish. -/
lemma canonicalEntry_pad_mixed₁₂ (d : ℕ → ℤ) (a : Fin 2) (c : Fin n) :
    (Matrix.reindex (m := Fin 2 ⊕ Fin n) (n := Fin 2 ⊕ Fin n)
        (finSumFinEquiv (m := 2) (n := n)) (finSumFinEquiv (m := 2) (n := n))
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℤ) (0 : Matrix (Fin 2) (Fin n) ℤ)
          (0 : Matrix (Fin n) (Fin 2) ℤ) (canonicalEntry n d)))
      (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr c)) = 0 := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

/-- The mixed entries of the padded canonical form vanish. -/
lemma canonicalEntry_pad_mixed₂₁ (d : ℕ → ℤ) (a : Fin n) (c : Fin 2) :
    (Matrix.reindex (m := Fin 2 ⊕ Fin n) (n := Fin 2 ⊕ Fin n)
        (finSumFinEquiv (m := 2) (n := n)) (finSumFinEquiv (m := 2) (n := n))
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℤ) (0 : Matrix (Fin 2) (Fin n) ℤ)
          (0 : Matrix (Fin n) (Fin 2) ℤ) (canonicalEntry n d)))
      (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl c)) = 0 := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- The canonical form of order `n+2` with the first block value `0` and the rest
`d` is the padding of the canonical form of order `n` with block values `d`. -/
lemma canonicalEntry_pad (d : ℕ → ℤ) :
    canonicalEntry (2 + n) (fun k => if k = 0 then 0 else d (k - 1)) =
      Matrix.reindex (m := Fin 2 ⊕ Fin n) (n := Fin 2 ⊕ Fin n)
        (finSumFinEquiv (m := 2) (n := n)) (finSumFinEquiv (m := 2) (n := n))
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℤ) (0 : Matrix (Fin 2) (Fin n) ℤ)
          (0 : Matrix (Fin n) (Fin 2) ℤ) (canonicalEntry n d)) := by
  ext i j
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · have hi : i = finSumFinEquiv (Sum.inl a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inl c) := by rw [← hy]; simp
    rw [hi, hj, canonicalEntry_pad_first]
    fin_cases a <;> fin_cases c <;> simp [canonicalEntry]
  · have hi : i = finSumFinEquiv (Sum.inl a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inr c) := by rw [← hy]; simp
    rw [hi, hj, canonicalEntry_pad_mixed₁₂]
    fin_cases a <;> simp [canonicalEntry]
  · have hi : i = finSumFinEquiv (Sum.inr a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inl c) := by rw [← hy]; simp
    rw [hi, hj, canonicalEntry_pad_mixed₂₁]
    fin_cases c <;> simp [canonicalEntry]
  · have hi : i = finSumFinEquiv (Sum.inr a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inr c) := by rw [← hy]; simp
    rw [hi, hj, canonicalEntry_pad_tail]
    exact canonicalEntry_shift2 d a c

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

lemma canonicalEntry_tail2 (b : ℕ → ℤ) (a c : Fin n) :
    canonicalEntry (2 + n) b
      (⟨2 + (a : ℕ), by omega⟩ : Fin (2 + n))
      (⟨2 + (c : ℕ), by omega⟩ : Fin (2 + n)) = canonicalEntry n (fun k => b (k + 1)) a c := by
  unfold canonicalEntry
  have hdiv : ∀ x : ℕ, (2 + x) / 2 = x / 2 + 1 := fun x => by omega
  have hmod : ∀ x : ℕ, (2 + x) % 2 = x % 2 := fun x => by omega
  rw [hdiv, hdiv, hmod]
  by_cases hac : a = c
  · rw [if_pos (by
      have : (a : ℕ) = (c : ℕ) := congrArg Fin.val hac
      exact Fin.ext (by simp [this])), if_pos hac]
  · rw [if_neg (by
      intro h
      exact hac (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))), if_neg hac]
    by_cases h : (a : ℕ) / 2 = (c : ℕ) / 2
    · rw [if_pos (by omega : (a : ℕ) / 2 + 1 = (c : ℕ) / 2 + 1), if_pos h]
    · rw [if_neg (by omega), if_neg h]

/-- The first `2 × 2` block of a canonical form with block values `b`. -/
def firstBlock (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, c; -c, 0]

lemma canonicalEntry_block_split (b : ℕ → ℤ) :
    canonicalEntry (2 + n) b =
      Matrix.reindex (m := Fin 2 ⊕ Fin n) (n := Fin 2 ⊕ Fin n)
        (finSumFinEquiv (m := 2) (n := n)) (finSumFinEquiv (m := 2) (n := n))
        (Matrix.fromBlocks (firstBlock (b 0)) (0 : Matrix (Fin 2) (Fin n) ℤ)
          (0 : Matrix (Fin n) (Fin 2) ℤ) (canonicalEntry n (fun k => b (k + 1)))) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [Matrix.fromBlocks_apply₁₁]
    have hi : i = finSumFinEquiv (Sum.inl a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inl c) := by rw [← hy]; simp
    rw [hi, hj]
    have hiv : (finSumFinEquiv (m := 2) (n := n) (Sum.inl a) : Fin (2 + n)) = ⟨(a : ℕ), by omega⟩ := rfl
    have hjv : (finSumFinEquiv (m := 2) (n := n) (Sum.inl c) : Fin (2 + n)) = ⟨(c : ℕ), by omega⟩ := rfl
    rw [hiv, hjv]
    fin_cases a <;> fin_cases c <;> simp [canonicalEntry, firstBlock]
  · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have hi : i = finSumFinEquiv (Sum.inl a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inr c) := by rw [← hy]; simp
    rw [hi, hj]
    unfold canonicalEntry
    have hiv : (finSumFinEquiv (m := 2) (n := n) (Sum.inl a) : Fin (2 + n)) = ⟨(a : ℕ), by omega⟩ := rfl
    have hjv : (finSumFinEquiv (m := 2) (n := n) (Sum.inr c) : Fin (2 + n)) = ⟨2 + (c : ℕ), by omega⟩ := rfl
    rw [hiv, hjv]
    have ha := a.isLt
    rw [if_neg (by
      intro h'
      have := congrArg Fin.val h'
      simp only [Fin.val_mk] at this
      omega)]
    rw [if_neg (by
      show ¬ (a : ℕ) / 2 = (2 + (c : ℕ)) / 2
      have hd : (2 + (c : ℕ)) / 2 = (c : ℕ) / 2 + 1 := by omega
      have ha2 : (a : ℕ) / 2 = 0 := by have := a.isLt; omega
      omega)]
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have hi : i = finSumFinEquiv (Sum.inr a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inl c) := by rw [← hy]; simp
    rw [hi, hj]
    unfold canonicalEntry
    have hiv : (finSumFinEquiv (m := 2) (n := n) (Sum.inr a) : Fin (2 + n)) = ⟨2 + (a : ℕ), by omega⟩ := rfl
    have hjv : (finSumFinEquiv (m := 2) (n := n) (Sum.inl c) : Fin (2 + n)) = ⟨(c : ℕ), by omega⟩ := rfl
    rw [hiv, hjv]
    have hc := c.isLt
    rw [if_neg (by
      intro h'
      have := congrArg Fin.val h'
      simp only [Fin.val_mk] at this
      omega)]
    rw [if_neg (by
      show ¬ (2 + (a : ℕ)) / 2 = (c : ℕ) / 2
      have hd : (2 + (a : ℕ)) / 2 = (a : ℕ) / 2 + 1 := by omega
      have hc2 : (c : ℕ) / 2 = 0 := by have := c.isLt; omega
      omega)]
  · rw [Matrix.fromBlocks_apply₂₂]
    have hi : i = finSumFinEquiv (Sum.inr a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inr c) := by rw [← hy]; simp
    rw [hi, hj]
    have hiv : (finSumFinEquiv (m := 2) (n := n) (Sum.inr a) : Fin (2 + n)) = ⟨2 + (a : ℕ), by omega⟩ := rfl
    have hjv : (finSumFinEquiv (m := 2) (n := n) (Sum.inr c) : Fin (2 + n)) = ⟨2 + (c : ℕ), by omega⟩ := rfl
    rw [hiv, hjv]
    exact canonicalEntry_tail2 b a c

end PfCanonInd

namespace Det
open Finset

variable {n : ℕ}

/-- The arcs of a fixed-point-free involution as ordered pairs `(a, σ a)`, `a < σ a`. -/
def pcArcs (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ p.2 = σ p.1)

lemma pcArcs_mem (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ pcArcs σ ↔ p.1 < p.2 ∧ p.2 = σ p.1 := by
  simp [pcArcs]

/-- The arc list: a list of the arcs, increasing in the lower endpoint. -/
noncomputable def pcArcList (σ : Equiv.Perm (Fin n)) : List (Fin n × Fin n) :=
  (((pcArcs σ).toList).mergeSort (fun p q => p.1 ≤ q.1))

lemma pcArcList_perm (σ : Equiv.Perm (Fin n)) : (pcArcList σ).Perm (pcArcs σ).toList :=
  List.mergeSort_perm _ _

lemma pcArcList_nodup (σ : Equiv.Perm (Fin n)) : (pcArcList σ).Nodup :=
  (pcArcList_perm σ).nodup_iff.mpr (Finset.nodup_toList _)

lemma pcArcList_mem (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    p ∈ pcArcList σ ↔ p.1 < p.2 ∧ p.2 = σ p.1 := by
  rw [pcArcList, List.mem_mergeSort, Finset.mem_toList]
  exact pcArcs_mem σ p

/-- The arc word: the arcs by increasing lower endpoint, each written `[a, σ a]`. -/
noncomputable def pcArcWord (σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  List.flatMap (fun p => [p.1, p.2]) (pcArcList σ)

/-- The number of arcs is half the number of points. -/
lemma pc_arcs_card (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i) (hfp: ∀ i, σ i ≠ i) :
    2 * (pcArcs σ).card = n := by
  have h1 : (pcArcs σ).card = (Finset.univ.filter (fun i => i < σ i)).card := by
    have : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ p.2 = σ p.1) =
        pcArcs σ := rfl
    rw [← this]
    refine Finset.card_bij (fun (p : Fin n × Fin n) _ => p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2.2 ▸ hp.2.1⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      have h1 : a.1 = b.1 := hab
      have h2 : a.2 = σ a.1 := ha.2.2
      have h3 : b.2 = σ b.1 := hb.2.2
      exact Prod.ext h1 (by rw [h2, h3, h1])
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨(i, σ i), by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi.2, rfl⟩, rfl⟩
  have hinj : ∀ x y, σ x = σ y → x = y := fun x y h => by
    have := congrArg σ h
    rwa [hσ, hσ] at this
  have hbij : (Finset.univ.filter (fun i => σ i < i)).map σ.toEmbedding ⊆
      (Finset.univ.filter (fun i => i < σ i)) := by
    intro c hc
    rw [Finset.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    rw [Finset.mem_filter] at hd ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    show (Equiv.toEmbedding σ) d < σ ((Equiv.toEmbedding σ) d)
    rw [Equiv.coe_toEmbedding, hσ]
    exact hd.2
  have hbij2 : (Finset.univ.filter (fun i => i < σ i)) ⊆
      (Finset.univ.filter (fun i => σ i < i)).map σ.toEmbedding := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_map]
    refine ⟨σ c, ?_, hσ c⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hσ]; exact hc.2⟩
  have heq : (Finset.univ.filter (fun i => i < σ i)) =
      (Finset.univ.filter (fun i => σ i < i)).map σ.toEmbedding := Finset.Subset.antisymm hbij2 hbij
  have hmap : (Finset.univ.filter (fun i => i < σ i)) =
      (Finset.univ.filter (fun i => σ i < i)).map σ.toEmbedding := heq
  clear heq hbij hbij2
  have hpart : Finset.univ = (Finset.univ.filter (fun i => i < σ i)) ∪
      (Finset.univ.filter (fun i => σ i < i)) := by
    apply Eq.symm
    apply Finset.eq_univ_of_forall
    intro x
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_trichotomy x (σ x) with h' | h' | h'
    · exact Or.inl ⟨Finset.mem_univ _, h'⟩
    · exact absurd h'.symm (hfp x)
    · exact Or.inr ⟨Finset.mem_univ _, h'⟩
  have hdisj2 : Disjoint (Finset.univ.filter (fun i => i < σ i))
      (Finset.univ.filter (fun i => σ i < i)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_filter] at hx hy
    exact absurd hx.2 (not_lt.mpr hy.2.le)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj2] at hcard
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hmapcard : (Finset.univ.filter (fun i => σ i < i)).card =
      (Finset.univ.filter (fun i => i < σ i)).card := by
    rw [← Finset.card_map σ.toEmbedding, ← hmap]
  omega

/-- Every point of `Fin n` occurs in the arc word. -/
lemma pcArcWord_mem (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i) (hfp : ∀ i, σ i ≠ i)
    (x : Fin n) : x ∈ pcArcWord σ := by
  rw [pcArcWord, List.mem_flatMap]
  rcases lt_or_gt_of_ne (hfp x) with h | h
  · refine ⟨(σ x, x), by rw [pcArcList_mem]; exact ⟨h, (hσ x).symm⟩, ?_⟩
    rw [List.mem_cons]
    exact Or.inr (List.mem_singleton.mpr rfl)
  · exact ⟨(x, σ x), by rw [pcArcList_mem]; exact ⟨h, rfl⟩, List.mem_cons_self ..⟩

/-- The arc word lists each point exactly once. -/
lemma pcArcWord_nodup (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i)
    (hfp : ∀ i, σ i ≠ i) : (pcArcWord σ).Nodup := by
  have hlen : (pcArcWord σ).length = n := by
    rw [pcArcWord, List.length_flatMap]
    simp only [List.map_map]
    rw [show (fun p : Fin n × Fin n => ([p.1, p.2] : List (Fin n)).length) = fun _ => 2 from rfl]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, pcArcList, List.length_mergeSort,
      Finset.length_toList]
    have h := pc_arcs_card (σ := σ) hσ hfp
    omega
  have hcard : (pcArcWord σ).toFinset.card = (pcArcWord σ).length := by
    rw [hlen]
    have huniv : (pcArcWord σ).toFinset = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro x
      rw [List.mem_toFinset]
      exact pcArcWord_mem σ hσ hfp x
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hnod : (pcArcWord σ).dedup.Nodup := List.nodup_dedup _
  have hlen2 : (pcArcWord σ).dedup.length = (pcArcWord σ).length := by
    rw [← List.card_toFinset]
    exact hcard
  have heq : (pcArcWord σ).dedup = pcArcWord σ :=
    List.Sublist.eq_of_length (List.dedup_sublist _) hlen2
  rw [← heq]
  exact hnod

end Det

namespace Det
namespace PfCanonInd
variable {n : ℕ}
lemma canonicalEntry_eq_zero (b : ℕ → ℤ) (i j : Fin n) (hij : i ≠ j)
    (h2 : (i : ℕ) / 2 ≠ (j : ℕ) / 2) : canonicalEntry n b i j = 0 := by
  unfold canonicalEntry
  rw [if_neg hij, if_neg h2]
lemma canonicalEntry_block_even (b : ℕ → ℤ) (i j : Fin n) (hij : i ≠ j)
    (h2 : (i : ℕ) / 2 = (j : ℕ) / 2) (h3 : (i : ℕ) % 2 = 0) :
    canonicalEntry n b i j = b ((i : ℕ) / 2) := by
  unfold canonicalEntry
  rw [if_neg hij, if_pos h2, if_pos h3]
lemma canonicalEntry_block_odd (b : ℕ → ℤ) (i j : Fin n) (hij : i ≠ j)
    (h2 : (i : ℕ) / 2 = (j : ℕ) / 2) (h3 : ¬ (i : ℕ) % 2 = 0) :
    canonicalEntry n b i j = -b ((i : ℕ) / 2) := by
  unfold canonicalEntry
  rw [if_neg hij, if_pos h2, if_neg h3]
end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

lemma canonicalEntry_tail2 (b : ℕ → ℤ) (a c : Fin n) :
    canonicalEntry (2 + n) b
      (⟨2 + (a : ℕ), by omega⟩ : Fin (2 + n))
      (⟨2 + (c : ℕ), by omega⟩ : Fin (2 + n)) = canonicalEntry n (fun k => b (k + 1)) a c := by
  unfold canonicalEntry
  have hdiv : ∀ x : ℕ, (2 + x) / 2 = x / 2 + 1 := fun x => by omega
  have hmod : ∀ x : ℕ, (2 + x) % 2 = x % 2 := fun x => by omega
  rw [hdiv, hdiv, hmod]
  by_cases hac : a = c
  · rw [if_pos (by
      have : (a : ℕ) = (c : ℕ) := congrArg Fin.val hac
      exact Fin.ext (by simp [this])), if_pos hac]
  · rw [if_neg (by
      intro h
      exact hac (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))), if_neg hac]
    by_cases h : (a : ℕ) / 2 = (c : ℕ) / 2
    · rw [if_pos (by omega : (a : ℕ) / 2 + 1 = (c : ℕ) / 2 + 1), if_pos h]
    · rw [if_neg (by omega), if_neg h]

/-- The `2×2` block matrix `[[0, c], [-c, 0]]`. -/
def firstBlock (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, c; -c, 0]

/-- The canonical form splits into its first `2×2` block and the shifted tail. -/
lemma canonicalEntry_block_split (b : ℕ → ℤ) :
    canonicalEntry (2 + n) b =
      Matrix.reindex (m := Fin 2 ⊕ Fin n) (n := Fin 2 ⊕ Fin n)
        (finSumFinEquiv (m := 2) (n := n)) (finSumFinEquiv (m := 2) (n := n))
        (Matrix.fromBlocks (firstBlock (b 0)) (0 : Matrix (Fin 2) (Fin n) ℤ)
          (0 : Matrix (Fin n) (Fin 2) ℤ) (canonicalEntry n (fun k => b (k + 1)))) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [Matrix.fromBlocks_apply₁₁]
    have hi : i = finSumFinEquiv (Sum.inl a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inl c) := by rw [← hy]; simp
    rw [hi, hj]
    have hiv : (finSumFinEquiv (m := 2) (n := n) (Sum.inl a) : Fin (2 + n)) = ⟨(a : ℕ), by omega⟩ := rfl
    have hjv : (finSumFinEquiv (m := 2) (n := n) (Sum.inl c) : Fin (2 + n)) = ⟨(c : ℕ), by omega⟩ := rfl
    rw [hiv, hjv]
    fin_cases a <;> fin_cases c <;> simp [canonicalEntry, firstBlock]
  · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have hi : i = finSumFinEquiv (Sum.inl a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inr c) := by rw [← hy]; simp
    rw [hi, hj]
    have hiv : (finSumFinEquiv (m := 2) (n := n) (Sum.inl a) : Fin (2 + n)) = ⟨(a : ℕ), by omega⟩ := rfl
    have hjv : (finSumFinEquiv (m := 2) (n := n) (Sum.inr c) : Fin (2 + n)) = ⟨2 + (c : ℕ), by omega⟩ := rfl
    rw [hiv, hjv]
    unfold canonicalEntry
    rw [if_neg (by
      intro h'
      have := congrArg Fin.val h'
      simp only [Fin.val_mk] at this
      omega)]
    rw [if_neg (by
      show ¬ (a : ℕ) / 2 = (2 + (c : ℕ)) / 2
      have hd : (2 + (c : ℕ)) / 2 = (c : ℕ) / 2 + 1 := by omega
      have ha : (a : ℕ) / 2 = 0 := by have := a.isLt; omega
      omega)]
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have hi : i = finSumFinEquiv (Sum.inr a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inl c) := by rw [← hy]; simp
    rw [hi, hj]
    have hiv : (finSumFinEquiv (m := 2) (n := n) (Sum.inr a) : Fin (2 + n)) = ⟨2 + (a : ℕ), by omega⟩ := rfl
    have hjv : (finSumFinEquiv (m := 2) (n := n) (Sum.inl c) : Fin (2 + n)) = ⟨(c : ℕ), by omega⟩ := rfl
    rw [hiv, hjv]
    unfold canonicalEntry
    rw [if_neg (by
      intro h'
      have := congrArg Fin.val h'
      simp only [Fin.val_mk] at this
      omega)]
    rw [if_neg (by
      show ¬ (2 + (a : ℕ)) / 2 = (c : ℕ) / 2
      have hd : (2 + (a : ℕ)) / 2 = (a : ℕ) / 2 + 1 := by omega
      have hc : (c : ℕ) / 2 = 0 := by have := c.isLt; omega
      omega)]
  · rw [Matrix.fromBlocks_apply₂₂]
    have hi : i = finSumFinEquiv (Sum.inr a) := by rw [← hx]; simp
    have hj : j = finSumFinEquiv (Sum.inr c) := by rw [← hy]; simp
    rw [hi, hj]
    have hiv : (finSumFinEquiv (m := 2) (n := n) (Sum.inr a) : Fin (2 + n)) = ⟨2 + (a : ℕ), by omega⟩ := rfl
    have hjv : (finSumFinEquiv (m := 2) (n := n) (Sum.inr c) : Fin (2 + n)) = ⟨2 + (c : ℕ), by omega⟩ := rfl
    rw [hiv, hjv]
    exact canonicalEntry_tail2 b a c

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- The antisymmetric matrix `A` as a bilinear form over `ℚ`. -/
noncomputable def AForm (A : Matrix (Fin n) (Fin n) ℤ) :
    LinearMap.BilinForm ℚ (Fin n → ℚ) :=
  Matrix.toBilin' (A.map (Int.castRingHom ℚ))

lemma AForm_apply (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℚ) :
    AForm A x y = ∑ i, ∑ j, x i * (A i j : ℚ) * y j := by
  rw [AForm, Matrix.toBilin'_apply]
  simp [Matrix.map_apply]

/-- The alternating form associated to an antisymmetric matrix is alternating. -/
lemma AForm_isAlt (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A) :
    (AForm A).IsAlt := by
  intro x
  rw [AForm_apply, ← Finset.sum_product']
  refine Finset.sum_ninvolution (s := Finset.univ) (f := fun p : Fin n × Fin n =>
      x p.1 * (A p.1 p.2 : ℚ) * x p.2) Prod.swap ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩
    rw [Prod.swap_prod_mk]
    have hji : (A j i : ℚ) = -(A i j : ℚ) := by
      have h := hA.2 i j
      have h' : ((A i j + A j i : ℤ) : ℚ) = 0 := by exact_mod_cast h
      push_cast at h'
      linarith
    show x i * (A i j : ℚ) * x j + x j * (A j i : ℚ) * x i = 0
    rw [hji]
    ring
  · rintro ⟨i, j⟩ hf hswap
    rw [Prod.swap_prod_mk, Prod.mk.injEq] at hswap
    obtain ⟨h1, h2⟩ := hswap
    rw [← h1, ← h2] at hf
    simp only at hf
    exact hf (by rw [hA.1 i]; ring)
  · intro p
    exact Finset.mem_univ _
  · intro p
    exact Prod.swap_swap p

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- Padded block-diagonal matrix `[[B,0],[0,V]]` with `B` a `2×2` block. -/
def padBlocks (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (2 + n)) (Fin (2 + n)) ℤ :=
  (Matrix.reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := 2) (n := n)))
    (Matrix.fromBlocks B 0 0 V)

lemma padBlocks_apply (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a c : Fin 2) : padBlocks B V (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl c)) = B a c := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]

lemma padBlocks_apply₁₂ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin 2) (c : Fin n) :
    padBlocks B V (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr c)) = 0 := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
    Matrix.zero_apply]

lemma padBlocks_apply₂₁ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin n) (c : Fin 2) :
    padBlocks B V (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl c)) = 0 := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
    Matrix.zero_apply]

lemma padBlocks_apply₂₂ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a c : Fin n) : padBlocks B V (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr c)) = V a c := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

lemma padBlocks_transpose (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    (padBlocks B V)ᵀ = padBlocks Bᵀ Vᵀ := by
  ext i j
  rw [Matrix.transpose_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [padBlocks_apply, padBlocks_apply, Matrix.transpose_apply]
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [padBlocks_apply₂₁, padBlocks_apply₁₂]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [padBlocks_apply₁₂, padBlocks_apply₂₁]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [padBlocks_apply₂₂, padBlocks_apply₂₂, Matrix.transpose_apply]

/-- Sum over `Fin 2 ⊕ Fin n` as an iterated sum. -/
lemma sum_fin_sum_equiv {α : Type*} [AddCommMonoid α] (f : Fin (2 + n) → α) :
    ∑ k, f k = (∑ a : Fin 2, f (finSumFinEquiv (Sum.inl a))) +
      ∑ a : Fin n, f (finSumFinEquiv (Sum.inr a)) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := n)) f]
  rw [Fintype.sum_sum_type]

lemma padBlocks_mul (B B' : Matrix (Fin 2) (Fin 2) ℤ) (V V' : Matrix (Fin n) (Fin n) ℤ) :
    padBlocks B V * padBlocks B' V' = padBlocks (B * B') (V * V') := by
  ext i j
  rw [Matrix.mul_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inl a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inl c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact (Matrix.mul_apply).symm
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inl a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inr c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inr a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inl c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inr a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inr c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [zero_add]
    exact (Matrix.mul_apply).symm

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If a nondegenerate alternating form is identically zero on a subspace `W`, its dimension is
at most `finrank V / 2`. -/
lemma finrank_le_half_of_le_orthogonal (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (hR : B.IsRefl) (W : Submodule K V) (hW : W ≤ B.orthogonal W) :
    finrank K W ≤ finrank K V / 2 := by
  have h1 : finrank K W + finrank K W ≤ finrank K W + finrank K (B.orthogonal W) :=
    Nat.add_le_add_left (Submodule.finrank_mono hW) _
  have h2 : finrank K W + finrank K (B.orthogonal W) = finrank K V := by
    have := LinearMap.BilinForm.finrank_orthogonal hB hR W
    omega
  omega

end PfCanonInd

namespace Det
namespace Pfsign

/-- The value of `Fin.predAbove` in terms of the natural-number values. -/
lemma predAbove_val {N : ℕ} (p : Fin N) (i : Fin (N+1)) :
    (Fin.predAbove p i : ℕ) = if (i : ℕ) ≤ (p : ℕ) then (i : ℕ) else (i : ℕ) - 1 := by
  unfold Fin.predAbove
  split_ifs with h1 h2
  · rw [Fin.coe_pred]
    rw [Fin.lt_def] at h1
    simp only [Fin.coe_castSucc] at h1
    omega
  · rw [Fin.coe_pred]
  · rw [Fin.coe_castPred]
  · rw [Fin.coe_castPred]
    rw [Fin.lt_def] at h1
    simp only [Fin.coe_castSucc] at h1
    omega

/-- The index embedding used by `deleteIJ` avoids both deleted indices. -/
lemma delEmbI_ne {n : ℕ} (i j : Fin (n+2)) (a : Fin (n+2-2)) :
    Det.Pfsign.delEmbI i j a ≠ i := Fin.succAbove_ne _ _

end Pfsign
end Det

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- The standard coordinate basis of `Fin n → ℚ`. -/
noncomputable def stdBasis : Basis (Fin n) ℚ (Fin n → ℚ) :=
  Pi.basisFun ℚ (Fin n)

/-- The antisymmetric matrix `A` as a bilinear form over `ℚ`. -/
noncomputable def AForm (A : Matrix (Fin n) (Fin n) ℤ) :
    LinearMap.BilinForm ℚ (Fin n → ℚ) :=
  Matrix.toBilin' (A.map (Int.castRingHom ℚ))

/-- A basis-change congruence for the matrix of a bilinear form: the matrix in
the basis `b` is `Vᵀ M V` where `V` is the matrix of `b` and `M` the matrix in the
standard basis. -/
lemma toMatrix_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ (Fin n → ℚ)) (B : LinearMap.BilinForm ℚ (Fin n → ℚ)) :
    BilinForm.toMatrix b B =
      ((stdBasis (n := n)).toMatrix (⇑b))ᵀ * BilinForm.toMatrix (stdBasis (n := n)) B *
        (stdBasis (n := n)).toMatrix (⇑b) :=
  (BilinForm.toMatrix_mul_basis_toMatrix (b := stdBasis (n := n)) (c := b) B).symm

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- The standard basis vector selection matrix `V` with `V p 0 = V q 1 = 1`. -/
def selMat (p q : Fin n) (hpq : p ≠ q) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j = ⟨0, by have := p.isLt; omega⟩ then (if i = p then 1 else 0)
    else if j = ⟨1, by have := p.isLt; omega⟩ then (if i = q then 1 else 0) else 0

/-- The transpose of a selection matrix is a selection of rows. -/
lemma selMat_transpose_apply (p q : Fin n) (hpq : p ≠ q) (i j : Fin n) :
    (selMat p q hpq)ᵀ i j = (selMat p q hpq) j i := rfl

/-- The first column of `A * V`. -/
lemma selMat_mul_apply₀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (x : Fin n) : (A * selMat p q hpq) x ⟨0, by have := p.isLt; omega⟩ = A x p := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single p]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨0, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨1, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The second column of `A * V`. -/
lemma selMat_mul_apply₁ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (x : Fin n) : (A * selMat p q hpq) x ⟨1, by have := p.isLt; omega⟩ = A x q := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single q]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨1, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨0, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- The first row of `Vᵀ * A`. -/
lemma transpose_selMat_mul_apply₀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (y : Fin n) : ((selMat p q hpq)ᵀ * A) ⟨0, by have := p.isLt; omega⟩ y = A p y := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single p]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨0, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨1, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The second row of `Vᵀ * A`. -/
lemma transpose_selMat_mul_apply₁ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (y : Fin n) : ((selMat p q hpq)ᵀ * A) ⟨1, by have := p.isLt; omega⟩ y = A q y := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single q]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨1, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨0, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ q) h

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- The first `2×2` block of a canonical form is antisymmetric. -/
lemma firstBlock_antisym (c : ℤ) : IsAntisymmetric 2 (!![0, c; -c, 0]) := by
  constructor
  · intro i
    fin_cases i <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> simp

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- The standard basis vector selection matrix `V` with `V p 0 = V q 1 = 1`. -/
def selMat (p q : Fin n) (hpq : p ≠ q) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j = ⟨0, by have := p.isLt; omega⟩ then (if i = p then 1 else 0)
    else if j = ⟨1, by have := p.isLt; omega⟩ then (if i = q then 1 else 0) else 0

/-- The transpose of a selection matrix is a selection of rows. -/
lemma selMat_transpose_apply (p q : Fin n) (hpq : p ≠ q) (i j : Fin n) :
    (selMat p q hpq)ᵀ i j = (selMat p q hpq) j i := rfl

/-- The first column of `A * V`. -/
lemma selMat_mul_apply₀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (x : Fin n) : (A * selMat p q hpq) x ⟨0, by have := p.isLt; omega⟩ = A x p := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single p]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨0, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨1, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The second column of `A * V`. -/
lemma selMat_mul_apply₁ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (x : Fin n) : (A * selMat p q hpq) x ⟨1, by have := p.isLt; omega⟩ = A x q := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single q]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨1, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨0, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- The first row of `Vᵀ * A`. -/
lemma transpose_selMat_mul_apply₀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (y : Fin n) : ((selMat p q hpq)ᵀ * A) ⟨0, by have := p.isLt; omega⟩ y = A p y := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single p]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨0, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨1, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The second row of `Vᵀ * A`. -/
lemma transpose_selMat_mul_apply₁ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (y : Fin n) : ((selMat p q hpq)ᵀ * A) ⟨1, by have := p.isLt; omega⟩ y = A q y := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single q]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨1, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨0, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- The transpose of the selection matrix selects the rows `p`, `q`. -/
lemma transpose_selMat_apply (p q : Fin n) (hpq : p ≠ q) (i j : Fin n) :
    (selMat p q hpq)ᵀ i j = selMat p q hpq j i := rfl

/-- `V` has zero entries outside the first two columns. -/
lemma selMat_apply_of_ne (p q : Fin n) (hpq : p ≠ q) (i j : Fin n)
    (hj0 : j ≠ ⟨0, by have := p.isLt; omega⟩) (hj1 : j ≠ ⟨1, by have := p.isLt; omega⟩) :
    selMat p q hpq i j = 0 := by
  simp [selMat, hj0, hj1]

/-- The first column of `V` is the indicator of `p`. -/
lemma selMat_apply_col0 (p q : Fin n) (hpq : p ≠ q) (i : Fin n) :
    selMat p q hpq i ⟨0, by have := p.isLt; omega⟩ = if i = p then 1 else 0 := by
  simp [selMat]

/-- The second column of `V` is the indicator of `q`. -/
lemma selMat_apply_col1 (p q : Fin n) (hpq : p ≠ q) (i : Fin n) :
    selMat p q hpq i ⟨1, by have := p.isLt; omega⟩ = if i = q then 1 else 0 := by
  have h : (⟨1, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨0, by have := p.isLt; omega⟩ := by
    simp
  simp [selMat, h]

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- The `n`-index `0` of a matrix with `2 ≤ n`. -/
def z0 (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
/-- The `n`-index `1` of a matrix with `2 ≤ n`. -/
def o1 (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

lemma z0_val (hn : 2 ≤ n) : ((z0 hn : Fin n) : ℕ) = 0 := rfl
lemma o1_val (hn : 2 ≤ n) : ((o1 hn : Fin n) : ℕ) = 1 := rfl
lemma o1_ne_z0 (hn : 2 ≤ n) : o1 hn ≠ z0 hn := by
  intro h
  have := congrArg Fin.val h
  simp only [z0_val, o1_val] at this
  omega

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- The standard basis vector selection matrix `V` with `V p 0 = V q 1 = 1`. -/
def selMat (p q : Fin n) (hpq : p ≠ q) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j = ⟨0, by have := p.isLt; omega⟩ then (if i = p then 1 else 0)
    else if j = ⟨1, by have := p.isLt; omega⟩ then (if i = q then 1 else 0) else 0

/-- The transpose of a selection matrix is a selection of rows. -/
lemma selMat_transpose_apply (p q : Fin n) (hpq : p ≠ q) (i j : Fin n) :
    (selMat p q hpq)ᵀ i j = (selMat p q hpq) j i := rfl

/-- The first column of `A * V`. -/
lemma selMat_mul_apply₀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (x : Fin n) : (A * selMat p q hpq) x ⟨0, by have := p.isLt; omega⟩ = A x p := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single p]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨0, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨1, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The second column of `A * V`. -/
lemma selMat_mul_apply₁ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (x : Fin n) : (A * selMat p q hpq) x ⟨1, by have := p.isLt; omega⟩ = A x q := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single q]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨1, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨0, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- The first row of `Vᵀ * A`. -/
lemma transpose_selMat_mul_apply₀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (y : Fin n) : ((selMat p q hpq)ᵀ * A) ⟨0, by have := p.isLt; omega⟩ y = A p y := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single p]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨0, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨1, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The second row of `Vᵀ * A`. -/
lemma transpose_selMat_mul_apply₁ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (y : Fin n) : ((selMat p q hpq)ᵀ * A) ⟨1, by have := p.isLt; omega⟩ y = A q y := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single q]
  · simp [selMat]
  · intro a _ ha
    have h0 : (⟨1, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨0, by have := p.isLt; omega⟩ := by
      simp
    simp [selMat, ha, h0]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- The transpose of the selection matrix selects the rows `p`, `q`. -/
lemma transpose_selMat_apply (p q : Fin n) (hpq : p ≠ q) (i j : Fin n) :
    (selMat p q hpq)ᵀ i j = selMat p q hpq j i := rfl

/-- `V` has zero entries outside the first two columns. -/
lemma selMat_apply_of_ne (p q : Fin n) (hpq : p ≠ q) (i j : Fin n)
    (hj0 : j ≠ ⟨0, by have := p.isLt; omega⟩) (hj1 : j ≠ ⟨1, by have := p.isLt; omega⟩) :
    selMat p q hpq i j = 0 := by
  simp [selMat, hj0, hj1]

/-- The first column of `V` is the indicator of `p`. -/
lemma selMat_apply_col0 (p q : Fin n) (hpq : p ≠ q) (i : Fin n) :
    selMat p q hpq i ⟨0, by have := p.isLt; omega⟩ = if i = p then 1 else 0 := by
  simp [selMat]

/-- The second column of `V` is the indicator of `q`. -/
lemma selMat_apply_col1 (p q : Fin n) (hpq : p ≠ q) (i : Fin n) :
    selMat p q hpq i ⟨1, by have := p.isLt; omega⟩ = if i = q then 1 else 0 := by
  have h : (⟨1, by have := p.isLt; omega⟩ : Fin n) ≠ ⟨0, by have := p.isLt; omega⟩ := by
    simp
  simp [selMat, h]

/-- The key sum identity: `A * V` at `(x,y)` is `A x p * V p y + A x q * V q y` for
the selection matrix `V`. -/
lemma selMat_mul_eq_pair (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q)
    (x y : Fin n) :
    (A * selMat p q hpq) x y =
      A x p * selMat p q hpq p y + A x q * selMat p q hpq q y := by
  rw [Matrix.mul_apply]
  have hsp : ∑ a ∈ ({p} : Finset (Fin n)), A x a * selMat p q hpq a y =
      A x p * selMat p q hpq p y := by
    rw [Finset.sum_singleton]
  have hspq : ∑ a ∈ ({p, q} : Finset (Fin n)), A x a * selMat p q hpq a y =
      A x p * selMat p q hpq p y + A x q * selMat p q hpq q y := by
    rw [Finset.sum_pair hpq]
  have hzero : ∀ a : Fin n, a ≠ p → a ≠ q → selMat p q hpq a y = 0 := by
    intro a hap haq
    unfold selMat
    rw [Matrix.of_apply]
    by_cases hy0 : y = ⟨0, by have := p.isLt; omega⟩
    · rw [if_pos hy0]; simp [hap]
    · rw [if_neg hy0]
      by_cases hy1 : y = ⟨1, by have := p.isLt; omega⟩
      · rw [if_pos hy1]; simp [haq]
      · rw [if_neg hy1]
  have h0 : ∀ a ∈ (Finset.univ : Finset (Fin n)) \ {p, q}, A x a * selMat p q hpq a y = 0 := by
    intro a ha
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
    obtain ⟨-, hap⟩ := ha
    rw [hzero a (fun h => hap (Or.inl h)) (fun h => hap (Or.inr h)), mul_zero]
  have hdiff : ∑ a ∈ (Finset.univ : Finset (Fin n)) \ {p, q},
      A x a * selMat p q hpq a y = 0 := Finset.sum_eq_zero h0
  have hsplit := Finset.sum_sdiff (f := fun a => A x a * selMat p q hpq a y)
    (show ({p, q} : Finset (Fin n)) ⊆ Finset.univ from Finset.subset_univ _)
  rw [hdiff, zero_add] at hsplit
  rw [← hsplit]
  exact hspq

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- The first `2×2` block of a canonical form is antisymmetric. -/
lemma firstBlock_antisym (c : ℤ) : IsAntisymmetric 2 (!![0, c; -c, 0]) := by
  constructor
  · intro i
    fin_cases i <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> simp

/-- The pfaffian of the first block is the block value. -/
lemma pfaffian_firstBlock (c : ℤ) : pfaffian 2 (!![0, c; -c, 0]) = c := by
  rw [(pfaffian_two _ (firstBlock_antisym c)).1]
  simp


end PfCanonInd

namespace Det
namespace PfCanonInd

/-- The interleaving map from `Fin (m+m)` to the two halves. -/
def interMap (m : ℕ) : Fin (m + m) → Fin m ⊕ Fin m :=
  fun x => if (x : ℕ) % 2 = 0 then Sum.inl ⟨(x : ℕ) / 2, by omega⟩
    else Sum.inr ⟨(x : ℕ) / 2, by omega⟩

/-- The interleaving map on indices. -/
def interPermFun (m : ℕ) : Fin (m + m) → Fin (m + m) :=
  fun x => finSumFinEquiv (interMap m x)

/-- The inverse interleaving: `y ↦ 2y` for `y < m` and `y ↦ 2(y-m)+1` otherwise. -/
def interInvFun (m : ℕ) : Fin (m + m) → Fin (m + m) :=
  fun y =>
    if h : (y : ℕ) < m then ⟨2 * (y : ℕ), by omega⟩
    else ⟨2 * ((y : ℕ) - m) + 1, by have := y.isLt; omega⟩

lemma finSumFinEquiv_inl_val {m : ℕ} (a : Fin m) :
    ((finSumFinEquiv (Sum.inl a) : Fin (m + m)) : ℕ) = (a : ℕ) := by
  rw [finSumFinEquiv_apply_left]
  exact Fin.coe_castAdd m a

lemma finSumFinEquiv_inr_val {m : ℕ} (b : Fin m) :
    ((finSumFinEquiv (Sum.inr b) : Fin (m + m)) : ℕ) = m + (b : ℕ) := by
  rw [finSumFinEquiv_apply_right]
  exact Fin.coe_natAdd m b

lemma interPermFun_val (m : ℕ) (x : Fin (m + m)) :
    (interPermFun m x : ℕ) = if (x : ℕ) % 2 = 0 then (x : ℕ) / 2 else m + (x : ℕ) / 2 := by
  unfold interPermFun
  by_cases h : (x : ℕ) % 2 = 0
  · rw [if_pos h]
    have hmap : interMap m x = Sum.inl ⟨(x : ℕ) / 2, by omega⟩ := by rw [interMap, if_pos h]
    rw [hmap]
    exact finSumFinEquiv_inl_val _
  · rw [if_neg h]
    have hmap : interMap m x = Sum.inr ⟨(x : ℕ) / 2, by omega⟩ := by rw [interMap, if_neg h]
    rw [hmap]
    exact finSumFinEquiv_inr_val _

lemma interInvFun_val (m : ℕ) (y : Fin (m + m)) :
    (interInvFun m y : ℕ) = if (y : ℕ) < m then 2 * (y : ℕ) else 2 * ((y : ℕ) - m) + 1 := by
  rw [interInvFun]
  by_cases h : (y : ℕ) < m
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]

lemma interInvFun_left (m : ℕ) : Function.LeftInverse (interInvFun m) (interPermFun m) := by
  intro x
  apply Fin.ext
  rw [interInvFun_val, interPermFun_val]
  by_cases h : (x : ℕ) % 2 = 0
  · rw [if_pos h]
    have hx : (x : ℕ) < m + m := x.isLt
    have h2 : (x : ℕ) / 2 < m := by omega
    rw [if_pos h2]
    omega
  · rw [if_neg h]
    have hx : (x : ℕ) < m + m := x.isLt
    have h2 : ¬ m + (x : ℕ) / 2 < m := by omega
    rw [if_neg h2]
    omega

lemma interInvFun_right (m : ℕ) : Function.RightInverse (interInvFun m) (interPermFun m) := by
  intro y
  apply Fin.ext
  show ((interPermFun m (interInvFun m y)) : ℕ) = (y : ℕ)
  rw [interPermFun_val, interInvFun_val]
  by_cases h : (y : ℕ) < m
  · rw [if_pos h]
    have hy : (2 * (y : ℕ)) % 2 = 0 := by omega
    rw [if_pos hy]
    omega
  · rw [if_neg h]
    have hy : ¬ (2 * ((y : ℕ) - m) + 1) % 2 = 0 := by omega
    rw [if_neg hy]
    have hy2 : (y : ℕ) < m + m := y.isLt
    omega

/-- The interleaving permutation of `Fin (m+m)`. -/
noncomputable def interPerm (m : ℕ) : Equiv.Perm (Fin (m + m)) :=
  Equiv.ofBijective (interPermFun m)
    ⟨fun a b h => by rw [← interInvFun_left m a, ← interInvFun_left m b, h],
      fun y => ⟨interInvFun m y, interInvFun_right m y⟩⟩

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- The complement embedding of a block `{p,q}`: the increasing enumeration of
`Fin n \ {p, q}`. -/
noncomputable def complEmb {n : ℕ} (p q : Fin n) (hpq : p ≠ q) : Fin (n - 2) → Fin n :=
  fun a => (Finset.orderEmbOfFin (Finset.univ \ {p, q}) (by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hpq])) a

/-- The complement embedding avoids `p` and `q`. -/
lemma complEmb_mem {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (a : Fin (n - 2)) :
    complEmb p q hpq a ∈ (Finset.univ \ {p, q} : Finset (Fin n)) :=
  Finset.orderEmbOfFin_mem _ _ _

lemma complEmb_ne_p {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (a : Fin (n - 2)) :
    complEmb p q hpq a ≠ p := by
  have h := complEmb_mem p q hpq a
  rw [Finset.mem_sdiff, Finset.mem_insert] at h
  exact fun hh => h.2 (Or.inl hh)

lemma complEmb_ne_q {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (a : Fin (n - 2)) :
    complEmb p q hpq a ≠ q := by
  have h := complEmb_mem p q hpq a
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at h
  exact fun hh => h.2 (Or.inr hh)

/-- The complement embedding is strictly monotone. -/
lemma complEmb_strictMono {n : ℕ} (p q : Fin n) (hpq : p ≠ q) :
    StrictMono (complEmb p q hpq) :=
  (Finset.orderEmbOfFin (Finset.univ \ {p, q}) _).strictMono

/-- `p` and `q` together with the complement of `{p, q}` exhaust `Fin n`. -/
lemma exists_eq_pq_or_compl (p q : Fin n) (hpq : p ≠ q) (x : Fin n) :
    x = p ∨ x = q ∨ ∃ a : Fin (n - 2), complEmb p q hpq a = x := by
  by_cases hp : x = p
  · exact Or.inl hp
  by_cases hq : x = q
  · exact Or.inr (Or.inl hq)
  · have hx : x ∈ (Finset.univ \ {p, q} : Finset (Fin n)) := by
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨Finset.mem_univ _, fun h => h.elim hp hq⟩
    have hcard : (Finset.univ \ {p, q} : Finset (Fin n)).card = n - 2 := by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hpq]
    refine Or.inr (Or.inr ⟨(Finset.univ \ {p, q}).orderIsoOfFin hcard |>.symm ⟨x, hx⟩, ?_⟩)
    show ((Finset.univ \ {p, q}).orderEmbOfFin hcard) ((Finset.univ \ {p, q}).orderIsoOfFin hcard |>.symm ⟨x, hx⟩) = x
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- A nondegenerate alternating form has a trivial radical: a vector orthogonal to
everything is zero. -/
lemma eq_zero_of_orthogonal_all (B : LinearMap.BilinForm K V) (hnd : B.Nondegenerate)
    (x : V) (h : ∀ y, B x y = 0) : x = 0 :=
  hnd x h

omit [FiniteDimensional K V] in
/-- The orthogonal complement of `⊤` is `⊥` for a nondegenerate form. -/
lemma orthogonal_top_eq_bot (B : LinearMap.BilinForm K V) (hnd : B.Nondegenerate)
    (hR : B.IsRefl) : B.orthogonal ⊤ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  refine eq_zero_of_orthogonal_all B hnd x (fun y => ?_)
  have hy := LinearMap.BilinForm.isOrtho_def.mp ((LinearMap.BilinForm.mem_orthogonal_iff.mp hx) y
    Submodule.mem_top)
  exact hR y x hy

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The radical of a bilinear form: vectors orthogonal to everything. -/
def rad (B : LinearMap.BilinForm K V) : Submodule K V := B.orthogonal ⊤

omit [FiniteDimensional K V] in
/-- A vector in the radical pairs to zero with everything. -/
lemma rad_apply_eq_zero (B : LinearMap.BilinForm K V) (hR : B.IsRefl) {x : V}
    (hx : x ∈ rad B) (y : V) : B x y = 0 := by
  have h := LinearMap.BilinForm.isOrtho_def.mp
    ((LinearMap.BilinForm.mem_orthogonal_iff.mp hx) y Submodule.mem_top)
  have h' : B y x = 0 := h
  exact (hR y x) h'

omit [FiniteDimensional K V] in
/-- The restriction of a form to a complement of its radical is nondegenerate. -/
lemma restrict_nondegenerate_of_isCompl (B : LinearMap.BilinForm K V)
    (hR : B.IsRefl) (W : Submodule K V) (hW : IsCompl (rad B) W) :
    (B.restrict W).Nondegenerate := by
  intro z hz
  have hz0 : ∀ w ∈ W, B (z : V) w = 0 := by
    intro w hw
    have h1 := hz ⟨w, hw⟩
    rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at h1
    exact h1
  have hztot : ∀ y, B y (z : V) = 0 := by
    intro y
    obtain ⟨r, hr, w, hw, h⟩ := Submodule.mem_sup.mp (hW.sup_eq_top ▸ Submodule.mem_top :
      y ∈ (rad B) ⊔ W)
    rw [← h, map_add, LinearMap.add_apply]
    have hr0 : B r (z : V) = 0 := rad_apply_eq_zero B hR hr z
    have hw0 : B w (z : V) = 0 := by
      have hzw := hR z w
      rw [hz0 w hw] at hzw
      exact hzw rfl
    rw [hr0, hw0, add_zero]
  have hzrad : (z : V) ∈ rad B :=
    LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun y _ =>
      LinearMap.BilinForm.isOrtho_def.mpr (by
        exact hztot y))
  have hz0' : (z : V) = 0 := by
    have h := hW.disjoint.le_bot ⟨hzrad, z.2⟩
    exact h
  exact Subtype.ext hz0'

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- The span of two vectors pairing nontrivially is disjoint from its orthogonal
complement. -/
lemma disjoint_span_pair_orthogonal (B : LinearMap.BilinForm K V) (hB : B.IsAlt)
    {e f : V} (hef : B e f ≠ 0) :
    Disjoint (Submodule.span K {e, f}) (B.orthogonal (Submodule.span K {e, f})) := by
  rw [Submodule.disjoint_def]
  intro v hv hv'
  -- v = a e + b f, orthogonal to e and f
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  have he : B e (a • e + b • f) = 0 := LinearMap.BilinForm.isOrtho_def.mp
    ((LinearMap.BilinForm.mem_orthogonal_iff.mp hv') e (Submodule.subset_span (by simp)))
  have hf : B f (a • e + b • f) = 0 := LinearMap.BilinForm.isOrtho_def.mp
    ((LinearMap.BilinForm.mem_orthogonal_iff.mp hv') f (Submodule.subset_span (by simp)))
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB.self_eq_zero, mul_zero, add_zero] at he hf
  have hfe : B f e = -B e f := by
    have h0 : -(B e) f = (B f) e := hB.neg_eq e f
    have h0' : B f e = - B e f := h0.symm
    exact h0'
  rw [hfe] at hf
  have hb : b * B e f = 0 := by rw [zero_add] at he; exact he
  have ha : a * B e f = 0 := by
    show a * B e f = 0
    have hf' : a * -B e f = 0 := hf
    rwa [mul_neg, neg_eq_zero] at hf'
  have hb0 : b = 0 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact h
    · exact absurd h hef
  have ha0 : a = 0 := by
    rcases mul_eq_zero.mp ha with h | h
    · exact h
    · exact absurd h hef
  rw [ha0, hb0]
  simp

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The radical of a bilinear form: vectors orthogonal to everything. -/
def rad (B : LinearMap.BilinForm K V) : Submodule K V := B.orthogonal ⊤

omit [FiniteDimensional K V] in
/-- A vector in the radical pairs to zero with everything. -/
lemma rad_apply_eq_zero (B : LinearMap.BilinForm K V) (hR : B.IsRefl) {x : V}
    (hx : x ∈ rad B) (y : V) : B x y = 0 := by
  have h := LinearMap.BilinForm.isOrtho_def.mp
    ((LinearMap.BilinForm.mem_orthogonal_iff.mp hx) y Submodule.mem_top)
  have h' : B y x = 0 := h
  exact (hR y x) h'

omit [FiniteDimensional K V] in
/-- The radical of a nondegenerate form is trivial. -/
lemma rad_eq_bot (B : LinearMap.BilinForm K V) (hnd : B.Nondegenerate) (hR : B.IsRefl) :
    rad B = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact hnd x (fun y => rad_apply_eq_zero B hR hx y)

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- Vectors orthogonal to a pair spanning the whole space are zero. -/
lemma eq_zero_of_orthogonal_pair (B : LinearMap.BilinForm K V) (hnd : B.Nondegenerate)
    {e f x : V} (h : Submodule.span K {e, f} = ⊤) (he : B x e = 0) (hf : B x f = 0) : x = 0 :=
  hnd x (fun y => by
    have hy : y ∈ Submodule.span K {e, f} := h ▸ Submodule.mem_top
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    rw [map_add, map_smul, map_smul, he, hf]
    simp)

omit [FiniteDimensional K V] in
/-- The span of a nontrivially pairing pair is disjoint from its orthogonal complement
and together they span the space (nondegenerate case). -/
lemma isCompl_span_pair_orthogonal (B : LinearMap.BilinForm K V) (hnd : B.Nondegenerate)
    (hR : B.IsRefl) {e f : V} (hspan : Submodule.span K {e, f} = ⊤) :
    IsCompl (Submodule.span K {e, f}) (B.orthogonal (Submodule.span K {e, f})) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    have he : B e x = 0 := LinearMap.BilinForm.isOrtho_def.mp
      ((LinearMap.BilinForm.mem_orthogonal_iff.mp hx') e (Submodule.subset_span (by simp)))
    have hf : B f x = 0 := LinearMap.BilinForm.isOrtho_def.mp
      ((LinearMap.BilinForm.mem_orthogonal_iff.mp hx') f (Submodule.subset_span (by simp)))
    exact eq_zero_of_orthogonal_pair B hnd hspan (hR e x he) (hR f x hf)
  · rw [codisjoint_iff, hspan]
    simp

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- Scaling the second vector: the span of `{e, c • f}` is the span of `{e, f}` for
nonzero `c`. -/
lemma span_pair_smul (e f : V) {c : K} (hc : c ≠ 0) :
    Submodule.span K {e, c • f} = Submodule.span K {e, f} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | hx2
    · exact Submodule.subset_span (by simp)
    · rw [hx2]
      have hf' : c⁻¹ • (c • f) = f := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      have hmem : c • f ∈ Submodule.span K {e, c • f} := Submodule.subset_span (by simp)
      have h2 : c⁻¹ • (c • f) ∈ Submodule.span K {e, c • f} := Submodule.smul_mem _ _ hmem
      rw [hf'] at h2
      exact h2

/-- The orthogonal complement of a nontrivially pairing pair span has codimension `2`. -/
lemma finrank_orthogonal_span_pair_add_two' (B : LinearMap.BilinForm K V)
    (hB : B.IsAlt) {e f : V} (hef : B e f ≠ 0) :
    finrank K (B.orthogonal (Submodule.span K {e, f})) + 2 = finrank K V := by
  have hfe : B f e ≠ 0 := by
    intro h
    have h' := hB.isRefl f e
    rw [h] at h'
    exact hef (h' rfl)
  have hfe1 : B ((B f e)⁻¹ • f) e = 1 := by
    have h := LinearMap.map_smul B ((B f e)⁻¹) f
    have h2 := congrArg (fun g => g e) h
    simp only [LinearMap.smul_apply, smul_eq_mul] at h2
    rw [h2]
    exact inv_mul_cancel₀ hfe
  have hspan : Submodule.span K {e, (B f e)⁻¹ • f} = Submodule.span K {e, f} :=
    span_pair_smul e f (inv_ne_zero hfe)
  rw [← hspan]
  exact Det.PfSignSq.finrank_orthogonal_span_pair_add_two hB hfe1

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A submodule of dimension `0` is trivial. -/
lemma submodule_eq_bot_of_finrank (W : Submodule K V) (h : finrank K W = 0) : W = ⊥ :=
  (Submodule.finrank_eq_zero (R := K)).mp h

/-- The orthogonal complement of a subspace of codimension `2` in a nondegenerate
space has dimension `2`. -/
lemma finrank_orthogonal_eq_two (B : LinearMap.BilinForm K V) (hnd : B.Nondegenerate)
    (hR : B.IsRefl) (Z : Submodule K V) (hZ : finrank K Z + 2 = finrank K V) :
    finrank K (B.orthogonal Z) = 2 := by
  have h := LinearMap.BilinForm.finrank_orthogonal hnd hR Z
  omega

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- An element of a submodule of dimension `1` is a scalar multiple of any nonzero element. -/
lemma exists_smul_of_finrank_one (W : Submodule K V) (hW : finrank K W = 1)
    {u : W} (hu : u ≠ 0) (x : W) : ∃ c : K, c • u = x := by
  have hspan : Submodule.span K {(u : V)} = W := by
    have hle : Submodule.span K {(u : V)} ≤ W := Submodule.span_le.mpr (by
      intro v hv
      rw [Set.mem_singleton_iff] at hv
      exact hv ▸ u.2)
    have h1 : finrank K (Submodule.span K {(u : V)}) = 1 := by
      rw [finrank_span_singleton (by simpa using hu)]
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [h1, hW])
  have hy : (x : V) ∈ Submodule.span K {(u : V)} := by rw [hspan]; exact x.2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨c, Subtype.ext hc⟩

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}
namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- Padded block-diagonal matrix `[[B,0],[0,V]]` with `B` a `2×2` block. -/
def padBlocks (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (2 + n)) (Fin (2 + n)) ℤ :=
  (Matrix.reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := 2) (n := n)))
    (Matrix.fromBlocks B 0 0 V)

lemma padBlocks_apply (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a c : Fin 2) : padBlocks B V (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl c)) = B a c := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]

lemma padBlocks_apply₁₂ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin 2) (c : Fin n) :
    padBlocks B V (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr c)) = 0 := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
    Matrix.zero_apply]

lemma padBlocks_apply₂₁ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin n) (c : Fin 2) :
    padBlocks B V (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl c)) = 0 := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
    Matrix.zero_apply]

lemma padBlocks_apply₂₂ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a c : Fin n) : padBlocks B V (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr c)) = V a c := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

lemma padBlocks_transpose (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    (padBlocks B V)ᵀ = padBlocks Bᵀ Vᵀ := by
  ext i j
  rw [Matrix.transpose_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [padBlocks_apply, padBlocks_apply, Matrix.transpose_apply]
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [padBlocks_apply₂₁, padBlocks_apply₁₂]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [padBlocks_apply₁₂, padBlocks_apply₂₁]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [padBlocks_apply₂₂, padBlocks_apply₂₂, Matrix.transpose_apply]

/-- Sum over `Fin 2 ⊕ Fin n` as an iterated sum. -/
lemma sum_fin_sum_equiv {α : Type*} [AddCommMonoid α] (f : Fin (2 + n) → α) :
    ∑ k, f k = (∑ a : Fin 2, f (finSumFinEquiv (Sum.inl a))) +
      ∑ a : Fin n, f (finSumFinEquiv (Sum.inr a)) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := n)) f]
  rw [Fintype.sum_sum_type]

lemma padBlocks_mul (B B' : Matrix (Fin 2) (Fin 2) ℤ) (V V' : Matrix (Fin n) (Fin n) ℤ) :
    padBlocks B V * padBlocks B' V' = padBlocks (B * B') (V * V') := by
  ext i j
  rw [Matrix.mul_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inl a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inl c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact (Matrix.mul_apply).symm
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inl a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inr c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inr a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inl c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inr a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inr c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [zero_add]
    exact (Matrix.mul_apply).symm


/-- The congruence by `padBlocks B V` only touches the tail with `V` and the head with `B`. -/
lemma padBlocks_cong (D : Matrix (Fin 2) (Fin 2) ℤ) (t V : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin 2) (Fin 2) ℤ) :
    (padBlocks B V)ᵀ * padBlocks D t * padBlocks B V = padBlocks (Bᵀ * D * B) (Vᵀ * t * V) := by
  rw [padBlocks_transpose, padBlocks_mul, padBlocks_mul]

end PfCanonInd


/-- Crossing of two pairs of natural numbers: `1` when the intervals spanned by
`A` and `B` interleave, `0` otherwise. -/
def crossesNat (A B : ℕ × ℕ) : ℕ :=
  if (min A.1 A.2 < min B.1 B.2 ∧ min B.1 B.2 < max A.1 A.2 ∧ max A.1 A.2 < max B.1 B.2) ∨
     (min B.1 B.2 < min A.1 A.2 ∧ min A.1 A.2 < max B.1 B.2 ∧ max B.1 B.2 < max A.1 A.2)
  then 1 else 0

/-- For a pair of arcs `{0, 1}`, `{2, 3}` and a permutation `g` of the four endpoints,
the parity of the number of inversions between the two arcs equals the parity of the
sum of their crossings before and after `g`.  This is the four-point core of the
crossing-parity identity under conjugation, used in the proof of
`crossNum_conj_parity`. -/
lemma four_point_parity : ∀ g : Equiv.Perm (Fin 4),
    ((Finset.univ.filter (fun p : Fin 4 × Fin 4 =>
      (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 2 ∨ p.2 = 3) ∧ p.1 < p.2 ∧ g p.2 < g p.1))).card % 2 =
    (crossesNat (0, 1) (2, 3) +
      crossesNat (min (g 0) (g 1), max (g 0) (g 1)) (min (g 2) (g 3), max (g 2) (g 3))) % 2 := by
  decide


namespace Det
open Finset

variable {n : ℕ}

lemma pcArcList_sorted (σ : Equiv.Perm (Fin n)) :
    (pcArcList σ).Pairwise (fun p q => p.1 ≤ q.1) := by
  rw [pcArcList]
  have h := List.sorted_mergeSort (le := fun p q : Fin n × Fin n => p.1 ≤ q.1)
    (fun a b c hab hbc => by simpa using le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
    (fun a b => by simpa using le_total a.1 b.1) ((pcArcs σ).toList)
  simpa using h

-- a list of pairs filtered by a predicate on the first coordinate

lemma pcTail_eq_filter_sorted (l : List (Fin n × Fin n)) (p : Fin n × Fin n)
    (hs : l.Pairwise (fun p q => p.1 ≤ q.1)) (hnod : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b) (hp : p ∈ l) :
    pcTail l p = l.filter (fun q => p.1 < q.1) := by
  induction l with
  | nil => exact absurd hp (List.not_mem_nil)
  | cons q t ih =>
    rw [List.pairwise_cons] at hs
    obtain ⟨hqt, hst⟩ := hs
    have hnodt : t.Nodup := hnod.tail
    have hinjt : ∀ a ∈ t, ∀ b ∈ t, a.1 = b.1 → a = b :=
      fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [List.filter_cons]
    by_cases h : q = p
    · subst h
      rw [pcTail_cons_self]
      rw [show decide (q.1 < q.1) = false from by simp]
      simp only [Bool.false_eq_true, if_false]
      rw [List.filter_eq_self.mpr]
      intro a ha
      have h1 := hqt a ha
      have h2 : a ≠ q := fun h' => hnod.notMem (h' ▸ ha)
      have h3 : q.1 ≠ a.1 := fun he => h2 (hinj q (List.mem_cons_self ..) a (List.mem_cons_of_mem _ ha) he).symm
      rw [decide_eq_true_eq]
      omega
    · have hpt : p ∈ t := by
        rcases List.mem_cons.mp hp with h' | h'
        · exact absurd h'.symm h
        · exact h'
      rw [pcTail_cons_of_ne q p h, ih hst hnodt hinjt hpt]
      have h1 := hqt p hpt
      have h2 : q ≠ p := h
      have h3 : q.1 ≠ p.1 := fun he =>
        h2 (hinj q (List.mem_cons_self ..) p (List.mem_cons_of_mem _ hpt) he)
      rw [show decide (p.1 < q.1) = false from by
        rw [decide_eq_false_iff_not]
        omega]
      simp only [Bool.false_eq_true, if_false]


namespace Det
open Finset

variable {n : ℕ}

lemma pcArcList_inj_first (σ : Equiv.Perm (Fin n)) :
    ∀ a ∈ pcArcList σ, ∀ b ∈ pcArcList σ, a.1 = b.1 → a = b := by
  intro a ha b hb hab
  have h1 := (pcArcList_mem σ a).mp ha
  have h2 := (pcArcList_mem σ b).mp hb
  have : a.2 = b.2 := by rw [h1.2, h2.2, hab]
  exact Prod.ext hab this


end Det

namespace Det
open Finset

variable {n : ℕ}



namespace Det
open Finset

variable {n : ℕ}

lemma pcArcList_fst_lt_snd (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (hp : p ∈ pcArcList σ) :
    p.1 < p.2 := (pcArcList_mem σ p).mp hp |>.1

-- the first coordinates of arcs in the list are pairwise comparable

lemma pcArcList_toFinset (σ : Equiv.Perm (Fin n)) : (pcArcList σ).toFinset = pcArcs σ := by
  ext q
  rw [List.mem_toFinset, (pcArcList_perm σ).mem_iff, Finset.mem_toList]

-- a nodup list filtered through its finset counts as the filtered length

lemma nodup_filter_card {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (F : α → Prop)
    [DecidablePred F] : (l.toFinset.filter F).card = (l.filter F).length := by
  rw [← List.toFinset_card_of_nodup (hl.filter F), List.toFinset_filter]
  congr 1
  ext x
  simp [decide_eq_true_eq]

lemma pcArcList_filter_card (σ : Equiv.Perm (Fin n)) (F : Fin n × Fin n → Prop)
    [DecidablePred F] :
    ((pcArcList σ).filter F).length = ((pcArcs σ).filter F).card := by
  rw [← nodup_filter_card (pcArcList σ) (pcArcList_nodup σ) F, pcArcList_toFinset]

-- the crossing count of a sorted arc list is the number of crossing pairs of arcs

lemma pcCrossList_eq_sum_toFinset (l : List (Fin n × Fin n))
    (hs : l.Pairwise (fun p q => p.1 ≤ q.1)) (hl : l.Nodup) :
    pcCrossList l = l.toFinset.sum (fun p =>
      (l.toFinset.filter (fun q => p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)).card) := by
  induction l with
  | nil => simp [pcCrossList_nil]
  | cons p t ih =>
    rw [List.pairwise_cons] at hs
    obtain ⟨hpt, hst⟩ := hs
    rw [pcCrossList_cons p t hl.notMem, ih hst hl.tail]
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.notMem)]
    congr 1
    · rw [Finset.filter_insert]
      have hpp : ¬ (p.1 < p.1 ∧ p.1 < p.2 ∧ p.2 < p.2) := by omega
      rw [if_neg hpp]
      rw [nodup_filter_card t hl.tail]
    · apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.filter_insert]
      have hx' : x ∈ t := List.mem_toFinset.mp hx
      have hpx : p.1 ≤ x.1 := hpt x hx'
      have hnot : ¬ (x.1 < p.1 ∧ p.1 < x.2 ∧ x.2 < p.2) := by omega
      rw [if_neg hnot]

noncomputable def pcCrossPairs (σ : Equiv.Perm (Fin n)) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (pcArcs σ ×ˢ pcArcs σ).filter (fun pq => pq.1.1 < pq.2.1 ∧ pq.2.1 < pq.1.2 ∧ pq.1.2 < pq.2.2)

lemma mem_pcCrossPairs (σ : Equiv.Perm (Fin n)) (pq : (Fin n × Fin n) × (Fin n × Fin n)) :
    pq ∈ pcCrossPairs σ ↔
      pq.1 ∈ pcArcs σ ∧ pq.2 ∈ pcArcs σ ∧
        pq.1.1 < pq.2.1 ∧ pq.2.1 < pq.1.2 ∧ pq.1.2 < pq.2.2 := by
  rw [pcCrossPairs, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

lemma crossNum_eq_pcCrossPairs_card (σ : Equiv.Perm (Fin n)) :
    crossNum σ = (pcCrossPairs σ).card := by
  rw [crossNum_eq_card]
  apply Finset.card_bij (fun p _ => ((p.1, σ p.1), (p.2, σ p.2)))
  · intro p hp
    rw [mem_pcCrossPairs]
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_crossPairs_iff.mp hp
    refine ⟨?_, ?_, h3, h4, h5⟩
    · rw [pcArcs_mem]; exact ⟨h1, rfl⟩
    · rw [pcArcs_mem]; exact ⟨h2, rfl⟩
  · intro p1 hp1 p2 hp2 h
    have h1 : p1.1 = p2.1 := congrArg (fun z => z.1.1) h
    have h2 : p1.2 = p2.2 := congrArg (fun z => z.2.1) h
    exact Prod.ext h1 h2
  · intro q hq
    rw [mem_pcCrossPairs] at hq
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    rw [pcArcs_mem] at h1 h2
    refine ⟨(q.1.1, q.2.1), ?_, ?_⟩
    · rw [mem_crossPairs_iff]
      show q.1.1 < σ q.1.1 ∧ q.2.1 < σ q.2.1 ∧ q.1.1 < q.2.1 ∧ q.2.1 < σ q.1.1 ∧ σ q.1.1 < σ q.2.1
      rw [← h1.2, ← h2.2]
      exact ⟨h1.1, h2.1, h3, h4, h5⟩
    · show ((q.1.1, σ q.1.1), (q.2.1, σ q.2.1)) = q
      rw [← h1.2, ← h2.2]

end Det

namespace Det
open Finset

variable {n : ℕ}



namespace Det
open Finset

variable {n : ℕ}



namespace Det
open Finset

variable {n : ℕ}



namespace Det
open Finset

variable {n : ℕ}



namespace Det
open Finset

variable {n : ℕ}

end Det

namespace Det
open Finset

variable {n : ℕ}



namespace Det
open Finset

variable {n : ℕ}

-- the first coordinate is the lower endpoint, so it is below the second

lemma pcCrossList_eq_pcCrossPairs_card (σ : Equiv.Perm (Fin n)) :
    pcCrossList (pcArcList σ) = (pcCrossPairs σ).card := by
  rw [pcCrossList_eq_sum_toFinset (pcArcList σ) (pcArcList_sorted σ) (pcArcList_nodup σ),
    pcArcList_toFinset]
  rw [pcCrossPairs, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.card_filter]

end Det

namespace Det
open Finset

variable {n : ℕ}



namespace Det
open Finset

variable {n : ℕ}

-- the pair term of the flat map inversion formula is even

end Det

namespace Det
open Finset

variable {n : ℕ}

lemma pcArcList_snd_eq (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (hp : p ∈ pcArcList σ) :
    p.2 = σ p.1 := (pcArcList_mem σ p).mp hp |>.2

lemma pcArcList_fst_ne_snd (σ : Equiv.Perm (Fin n)) (hfp : ∀ i, σ i ≠ i)
    (p : Fin n × Fin n) (hp : p ∈ pcArcList σ) : p.1 ≠ p.2 := by
  have h := pcArcList_fst_lt_snd σ p hp
  omega

-- arcs are determined by their second coordinate as well
lemma pcArcList_inj_snd (σ : Equiv.Perm (Fin n)) :
    ∀ a ∈ pcArcList σ, ∀ b ∈ pcArcList σ, a.2 = b.2 → a = b := by
  intro a ha b hb hab
  have h1 := pcArcList_snd_eq σ a ha
  have h2 := pcArcList_snd_eq σ b hb
  have : a.1 = b.1 := σ.injective (by rw [← h1, ← h2, hab])
  exact Prod.ext this hab

end Det

namespace Det
open Finset

variable {n : ℕ}

lemma pcArcWord_flatMap (σ : Equiv.Perm (Fin n)) :
    pcArcWord σ = List.flatMap (fun p => [p.1, p.2]) (pcArcList σ) := rfl

lemma pcPairTerm_zero (σ : Equiv.Perm (Fin n)) :
    ((pcArcList σ).map (fun p => if p.2 < p.1 then 1 else 0)).sum = 0 := by
  rw [show (pcArcList σ).map (fun p => if p.2 < p.1 then 1 else 0) =
      (pcArcList σ).map (fun _ => 0) from List.map_congr_left (by
        intro p hp
        have h := pcArcList_fst_lt_snd σ p hp
        rw [if_neg (by omega)])]
  simp

end Det

namespace Det
open Finset

variable {n : ℕ}

/-- The parity identity: the inversion count of the arc word is crossNum plus twice a
nesting count. -/
lemma listInv_arcWord_eq (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i)
    (hfp : ∀ i, σ i ≠ i) :
    listInv (pcArcWord σ) = pcCrossList (pcArcList σ) +
      2 * ((pcArcList σ).map (fun p => (pcTail (pcArcList σ) p).filter
        (fun q => p.1 < q.1 ∧ q.2 < p.2) |>.length)).sum := by
  rw [pcArcWord_flatMap]
  rw [pcListInv_flatMap (pcArcList σ) (pcArcList_nodup σ)]
  rw [pcPairTerm_zero, Nat.zero_add]
  rw [pcTailTerm_eq (pcArcList σ) (pcArcList_nodup σ) (pcArcList_sorted σ)
    (fun p _ => pcArcList_fst_lt_snd σ p ‹p ∈ pcArcList σ›) (pcArcList_inj_first σ)
    (pcArcList_inj_snd σ)]

end Det

namespace Det
open Finset

variable {n : ℕ}

/-- The parity of the crossing number is the parity of the arc word inversions. -/
lemma crossNum_mod_arcWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i)
    (hfp : ∀ i, σ i ≠ i) : crossNum σ % 2 = listInv (pcArcWord σ) % 2 := by
  rw [listInv_arcWord_eq σ hσ hfp]
  rw [crossNum_eq_pcCrossPairs_card, ← pcCrossList_eq_pcCrossPairs_card]
  omega

end Det

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- A nonzero vector of a nondegenerate alternating space has a partner `f` with
`B f e = 1`. -/
lemma exists_hyperbolic_partner (B : LinearMap.BilinForm K V) (hB : B.IsAlt)
    (hnd : B.Nondegenerate) {e : V} (he : e ≠ 0) : ∃ f : V, B f e = 1 := by
  have hne : ∃ y, B e y ≠ 0 := by
    by_contra hc
    apply he
    apply hnd e
    intro y
    by_contra hy
    exact hc ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hne
  refine ⟨-(B e y)⁻¹ • y, ?_⟩
  have h := LinearMap.map_smul B (-(B e y)⁻¹) y
  have h2 := congrArg (fun g => g e) h
  simp only [LinearMap.smul_apply, smul_eq_mul] at h2
  rw [h2]
  have hfe : B y e = -B e y := by
    have h0 : -(B e) y = (B y) e := hB.neg_eq e y
    exact h0.symm
  rw [hfe]
  have h3 : -(B e y)⁻¹ * -B e y = 1 := by
    rw [neg_mul_neg, inv_mul_cancel₀ hy]
  exact h3

/-- In dimension `2` a nondegenerate alternating form has a symplectic basis. -/
lemma exists_symplectic_basis_two (B : LinearMap.BilinForm K V) (hB : B.IsAlt)
    (hnd : B.Nondegenerate) (h2 : finrank K V = 2) :
    ∃ b : Basis (Fin 1 ⊕ Fin 1) K V, BilinForm.toMatrix b B = Matrix.J (Fin 1) K := by
  have hpos : 0 < finrank K V := by rw [h2]; norm_num
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨f, hfe⟩ := exists_hyperbolic_partner B hB hnd he
  have hef : B e f = -1 := Det.PfSignSq.apply_eq_neg_one_of_apply_eq_one hB hfe
  have hli : LinearIndependent K ![e, f] := Det.PfSignSq.linearIndependent_pair_of_apply_eq_one hB hfe
  have hcard : Fintype.card (Fin 2) = finrank K V := by
    rw [Fintype.card_fin, h2]
  set hb2 : Basis (Fin 2) K V := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 : hb2 0 = e := by
    show ⇑(basisOfLinearIndependentOfCardEqFinrank hli hcard : Basis (Fin 2) K V) 0 = e
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    simp
  have hb1 : hb2 1 = f := by
    show ⇑(basisOfLinearIndependentOfCardEqFinrank hli hcard : Basis (Fin 2) K V) 1 = f
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    simp
  let b : Basis (Fin 1 ⊕ Fin 1) K V := hb2.reindex (finSumFinEquiv (m := 1) (n := 1)).symm
  refine ⟨b, ?_⟩
  ext x y
  rw [BilinForm.toMatrix_apply]
  have hx : b x = hb2 (finSumFinEquiv (m := 1) (n := 1) x) := by
    show (hb2.reindex (finSumFinEquiv (m := 1) (n := 1)).symm) x =
      hb2 (finSumFinEquiv (m := 1) (n := 1) x)
    rw [Basis.reindex_apply, Equiv.symm_symm]
  have hy : b y = hb2 (finSumFinEquiv (m := 1) (n := 1) y) := by
    show (hb2.reindex (finSumFinEquiv (m := 1) (n := 1)).symm) y =
      hb2 (finSumFinEquiv (m := 1) (n := 1) y)
    rw [Basis.reindex_apply, Equiv.symm_symm]
  rw [hx, hy]
  rcases x with x | x <;> rcases y with y | y
  · rw [Matrix.J, Matrix.fromBlocks_apply₁₁]
    rw [show (finSumFinEquiv (m := 1) (n := 1) (Sum.inl x)) = (0 : Fin 2) from by
      apply Fin.ext
      rw [finSumFinEquiv_apply_left]
      simp]
    rw [show (finSumFinEquiv (m := 1) (n := 1) (Sum.inl y)) = (0 : Fin 2) from by
      apply Fin.ext
      rw [finSumFinEquiv_apply_left]
      simp]
    rw [hb0]
    have hxy : x = y := Subsingleton.elim x y
    rw [hxy]
    exact hB.self_eq_zero e
  · rw [Matrix.J, Matrix.fromBlocks_apply₁₂]
    simp only [Matrix.neg_apply, Matrix.one_apply]
    rw [show (finSumFinEquiv (m := 1) (n := 1) (Sum.inl x)) = (0 : Fin 2) from by
      apply Fin.ext
      rw [finSumFinEquiv_apply_left]
      simp]
    rw [show (finSumFinEquiv (m := 1) (n := 1) (Sum.inr y)) = (1 : Fin 2) from by
      apply Fin.ext
      rw [finSumFinEquiv_apply_right]
      simp]
    rw [hb0, hb1, hef]
    have hxy : x = y := Subsingleton.elim x y
    rw [if_pos hxy]
  · rw [Matrix.J, Matrix.fromBlocks_apply₂₁]
    simp only [Matrix.one_apply]
    rw [show (finSumFinEquiv (m := 1) (n := 1) (Sum.inr x)) = (1 : Fin 2) from by
      apply Fin.ext
      rw [finSumFinEquiv_apply_right]
      simp]
    rw [show (finSumFinEquiv (m := 1) (n := 1) (Sum.inl y)) = (0 : Fin 2) from by
      apply Fin.ext
      rw [finSumFinEquiv_apply_left]
      simp]
    rw [hb1, hb0]
    have hxy : x = y := Subsingleton.elim x y
    rw [if_pos hxy]
    exact hfe
  · rw [Matrix.J, Matrix.fromBlocks_apply₂₂]
    rw [show (finSumFinEquiv (m := 1) (n := 1) (Sum.inr x)) = (1 : Fin 2) from by
      apply Fin.ext
      rw [finSumFinEquiv_apply_right]
      simp]
    rw [show (finSumFinEquiv (m := 1) (n := 1) (Sum.inr y)) = (1 : Fin 2) from by
      apply Fin.ext
      rw [finSumFinEquiv_apply_right]
      simp]
    rw [hb1]
    have hxy : x = y := Subsingleton.elim x y
    rw [hxy]
    exact hB.self_eq_zero f

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}
namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- Padded block-diagonal matrix `[[B,0],[0,V]]` with `B` a `2×2` block. -/
def padBlocks (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (2 + n)) (Fin (2 + n)) ℤ :=
  (Matrix.reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := 2) (n := n)))
    (Matrix.fromBlocks B 0 0 V)

lemma padBlocks_apply (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a c : Fin 2) : padBlocks B V (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl c)) = B a c := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]

lemma padBlocks_apply₁₂ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin 2) (c : Fin n) :
    padBlocks B V (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr c)) = 0 := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
    Matrix.zero_apply]

lemma padBlocks_apply₂₁ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin n) (c : Fin 2) :
    padBlocks B V (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl c)) = 0 := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
    Matrix.zero_apply]

lemma padBlocks_apply₂₂ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a c : Fin n) : padBlocks B V (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr c)) = V a c := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

lemma padBlocks_transpose (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    (padBlocks B V)ᵀ = padBlocks Bᵀ Vᵀ := by
  ext i j
  rw [Matrix.transpose_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [padBlocks_apply, padBlocks_apply, Matrix.transpose_apply]
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [padBlocks_apply₂₁, padBlocks_apply₁₂]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [padBlocks_apply₁₂, padBlocks_apply₂₁]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [padBlocks_apply₂₂, padBlocks_apply₂₂, Matrix.transpose_apply]

/-- Sum over `Fin 2 ⊕ Fin n` as an iterated sum. -/
lemma sum_fin_sum_equiv {α : Type*} [AddCommMonoid α] (f : Fin (2 + n) → α) :
    ∑ k, f k = (∑ a : Fin 2, f (finSumFinEquiv (Sum.inl a))) +
      ∑ a : Fin n, f (finSumFinEquiv (Sum.inr a)) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := n)) f]
  rw [Fintype.sum_sum_type]

lemma padBlocks_mul (B B' : Matrix (Fin 2) (Fin 2) ℤ) (V V' : Matrix (Fin n) (Fin n) ℤ) :
    padBlocks B V * padBlocks B' V' = padBlocks (B * B') (V * V') := by
  ext i j
  rw [Matrix.mul_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inl a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inl c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact (Matrix.mul_apply).symm
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inl a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inr c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inr a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inl c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inr a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inr c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [zero_add]
    exact (Matrix.mul_apply).symm


/-- A matrix whose block description along `Fin 2 ⊕ Fin n` is `[[B,0],[0,T]]` is
`padBlocks B T`. -/
lemma eq_padBlocks_of_entries (B : Matrix (Fin 2) (Fin 2) ℤ) (T : Matrix (Fin n) (Fin n) ℤ)
    (M : Matrix (Fin (2 + n)) (Fin (2 + n)) ℤ)
    (h00 : ∀ a c : Fin 2, M (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl c)) = B a c)
    (h01 : ∀ (a : Fin 2) (c : Fin n),
      M (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr c)) = 0)
    (h10 : ∀ (a : Fin n) (c : Fin 2),
      M (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl c)) = 0)
    (h11 : ∀ a c : Fin n, M (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr c)) = T a c) :
    M = padBlocks B T := by
  ext i j
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp,
      h00, padBlocks_apply]
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp,
      h01, padBlocks_apply₁₂]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp,
      h10, padBlocks_apply₂₁]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp,
      h11, padBlocks_apply₂₂]

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}
namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- Padded block-diagonal matrix `[[B,0],[0,V]]` with `B` a `2×2` block. -/
def padBlocks (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (2 + n)) (Fin (2 + n)) ℤ :=
  (Matrix.reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := 2) (n := n)))
    (Matrix.fromBlocks B 0 0 V)

lemma padBlocks_apply (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a c : Fin 2) : padBlocks B V (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl c)) = B a c := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]

lemma padBlocks_apply₁₂ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin 2) (c : Fin n) :
    padBlocks B V (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr c)) = 0 := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
    Matrix.zero_apply]

lemma padBlocks_apply₂₁ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin n) (c : Fin 2) :
    padBlocks B V (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl c)) = 0 := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
    Matrix.zero_apply]

lemma padBlocks_apply₂₂ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a c : Fin n) : padBlocks B V (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr c)) = V a c := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

lemma padBlocks_transpose (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    (padBlocks B V)ᵀ = padBlocks Bᵀ Vᵀ := by
  ext i j
  rw [Matrix.transpose_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [padBlocks_apply, padBlocks_apply, Matrix.transpose_apply]
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [padBlocks_apply₂₁, padBlocks_apply₁₂]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [padBlocks_apply₁₂, padBlocks_apply₂₁]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [padBlocks_apply₂₂, padBlocks_apply₂₂, Matrix.transpose_apply]

/-- Sum over `Fin 2 ⊕ Fin n` as an iterated sum. -/
lemma sum_fin_sum_equiv {α : Type*} [AddCommMonoid α] (f : Fin (2 + n) → α) :
    ∑ k, f k = (∑ a : Fin 2, f (finSumFinEquiv (Sum.inl a))) +
      ∑ a : Fin n, f (finSumFinEquiv (Sum.inr a)) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := n)) f]
  rw [Fintype.sum_sum_type]

lemma padBlocks_mul (B B' : Matrix (Fin 2) (Fin 2) ℤ) (V V' : Matrix (Fin n) (Fin n) ℤ) :
    padBlocks B V * padBlocks B' V' = padBlocks (B * B') (V * V') := by
  ext i j
  rw [Matrix.mul_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inl a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inl c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact (Matrix.mul_apply).symm
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inl a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inr c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inr a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inl c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inr a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inr c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [zero_add]
    exact (Matrix.mul_apply).symm


/-- The padding of an antisymmetric matrix is antisymmetric. -/
lemma isAntisymmetric_padMat {m : ℕ} (t : Matrix (Fin m) (Fin m) ℤ)
    (ht : IsAntisymmetric m t) :
    IsAntisymmetric (2 + m)
      (padBlocks (0 : Matrix (Fin 2) (Fin 2) ℤ) t) := by
  constructor
  · intro i
    rcases hx : (finSumFinEquiv (m := 2) (n := m)).symm i with a | a
    · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
        padBlocks_apply]
      rfl
    · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
        padBlocks_apply₂₂]
      exact ht.1 a
  · intro i j
    rcases hx : (finSumFinEquiv (m := 2) (n := m)).symm i with a | a <;>
      rcases hy : (finSumFinEquiv (m := 2) (n := m)).symm j with c | c
    · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
        show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp,
        padBlocks_apply, padBlocks_apply]
      rfl
    · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
        show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp,
        padBlocks_apply₁₂, padBlocks_apply₂₁]
      simp
    · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
        show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp,
        padBlocks_apply₂₁, padBlocks_apply₁₂]
      simp
    · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
        show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp,
        padBlocks_apply₂₂, padBlocks_apply₂₂]
      exact ht.2 a c

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}
namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- Padded block-diagonal matrix `[[B,0],[0,V]]` with `B` a `2×2` block. -/
def padBlocks (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (2 + n)) (Fin (2 + n)) ℤ :=
  (Matrix.reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := 2) (n := n)))
    (Matrix.fromBlocks B 0 0 V)

lemma padBlocks_apply (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a c : Fin 2) : padBlocks B V (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl c)) = B a c := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]

lemma padBlocks_apply₁₂ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin 2) (c : Fin n) :
    padBlocks B V (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr c)) = 0 := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
    Matrix.zero_apply]

lemma padBlocks_apply₂₁ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a : Fin n) (c : Fin 2) :
    padBlocks B V (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl c)) = 0 := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
    Matrix.zero_apply]

lemma padBlocks_apply₂₂ (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (a c : Fin n) : padBlocks B V (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr c)) = V a c := by
  unfold padBlocks
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

lemma padBlocks_transpose (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    (padBlocks B V)ᵀ = padBlocks Bᵀ Vᵀ := by
  ext i j
  rw [Matrix.transpose_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [padBlocks_apply, padBlocks_apply, Matrix.transpose_apply]
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [padBlocks_apply₂₁, padBlocks_apply₁₂]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [padBlocks_apply₁₂, padBlocks_apply₂₁]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [padBlocks_apply₂₂, padBlocks_apply₂₂, Matrix.transpose_apply]

/-- Sum over `Fin 2 ⊕ Fin n` as an iterated sum. -/
lemma sum_fin_sum_equiv {α : Type*} [AddCommMonoid α] (f : Fin (2 + n) → α) :
    ∑ k, f k = (∑ a : Fin 2, f (finSumFinEquiv (Sum.inl a))) +
      ∑ a : Fin n, f (finSumFinEquiv (Sum.inr a)) := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := 2) (n := n)) f]
  rw [Fintype.sum_sum_type]

lemma padBlocks_mul (B B' : Matrix (Fin 2) (Fin 2) ℤ) (V V' : Matrix (Fin n) (Fin n) ℤ) :
    padBlocks B V * padBlocks B' V' = padBlocks (B * B') (V * V') := by
  ext i j
  rw [Matrix.mul_apply]
  rcases hx : (finSumFinEquiv (m := 2) (n := n)).symm i with a | a <;>
    rcases hy : (finSumFinEquiv (m := 2) (n := n)).symm j with c | c
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inl a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inl c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact (Matrix.mul_apply).symm
  · rw [show i = finSumFinEquiv (Sum.inl a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inl a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inr c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inl c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inr a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inl c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  · rw [show i = finSumFinEquiv (Sum.inr a) from by rw [← hx]; simp,
      show j = finSumFinEquiv (Sum.inr c) from by rw [← hy]; simp]
    rw [sum_fin_sum_equiv (n := n) (fun k =>
      padBlocks B V (finSumFinEquiv (Sum.inr a)) k *
        padBlocks B' V' k (finSumFinEquiv (Sum.inr c)))]
    simp only [padBlocks_apply, padBlocks_apply₁₂, padBlocks_apply₂₁, padBlocks_apply₂₂,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [zero_add]
    exact (Matrix.mul_apply).symm


/-- The submatrix of `padBlocks B V` on the tail is `V`. -/
lemma padBlocks_tail (B : Matrix (Fin 2) (Fin 2) ℤ) (V : Matrix (Fin n) (Fin n) ℤ) :
    (padBlocks B V).submatrix (fun a : Fin n => finSumFinEquiv (Sum.inr a))
      (fun a : Fin n => finSumFinEquiv (Sum.inr a)) = V := by
  ext a c
  rw [Matrix.submatrix_apply, padBlocks_apply₂₂]

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In a nondegenerate alternating space the dimension of the space is even. -/
lemma even_finrank_of_isAlt (B : LinearMap.BilinForm K V) (hB : B.IsAlt)
    (hnd : B.Nondegenerate) : Even (finrank K V) := by
  obtain ⟨m, b, hb⟩ := Det.PfSignSq.exists_basis_toMatrix_eq_J hB hnd
  have hdim : finrank K V = m + m := by
    rw [finrank_eq_card_basis b]
    simp
  rw [hdim]
  exact Even.add_self m

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}
namespace Det
namespace PfCanonInd
variable {n : ℕ}
lemma canonicalEntry_eq_zero (b : ℕ → ℤ) (i j : Fin n) (hij : i ≠ j)
    (h2 : (i : ℕ) / 2 ≠ (j : ℕ) / 2) : canonicalEntry n b i j = 0 := by
  unfold canonicalEntry
  rw [if_neg hij, if_neg h2]
lemma canonicalEntry_block_even (b : ℕ → ℤ) (i j : Fin n) (hij : i ≠ j)
    (h2 : (i : ℕ) / 2 = (j : ℕ) / 2) (h3 : (i : ℕ) % 2 = 0) :
    canonicalEntry n b i j = b ((i : ℕ) / 2) := by
  unfold canonicalEntry
  rw [if_neg hij, if_pos h2, if_pos h3]
lemma canonicalEntry_block_odd (b : ℕ → ℤ) (i j : Fin n) (hij : i ≠ j)
    (h2 : (i : ℕ) / 2 = (j : ℕ) / 2) (h3 : ¬ (i : ℕ) % 2 = 0) :
    canonicalEntry n b i j = -b ((i : ℕ) / 2) := by
  unfold canonicalEntry
  rw [if_neg hij, if_pos h2, if_neg h3]

/-- Entries of the canonical form with block values `d` at (2k, 2k+1) and (2k+1, 2k). -/
lemma canonicalEntry_blockEven (b : ℕ → ℤ) (k : ℕ) (h : 2 * k + 1 < n) :
    canonicalEntry n b ⟨2 * k, by omega⟩ ⟨2 * k + 1, h⟩ = b k := by
  rw [canonicalEntry_block_even _ _ _ (by
    intro hh
    have := congrArg Fin.val hh
    simp at this) (by
      show (2 * k) / 2 = (2 * k + 1) / 2
      omega) (by
      show (2 * k) % 2 = 0
      omega)]
  congr 1
  simp

/-- The canonical form is antisymmetric. -/
lemma canonicalEntry_antisym' (b : ℕ → ℤ) : IsAntisymmetric n (canonicalEntry n b) := by
  constructor
  · intro i
    unfold canonicalEntry
    rw [if_pos rfl]
  · intro i j
    show canonicalEntry n b i j + canonicalEntry n b j i = 0
    by_cases hij : i = j
    · subst hij
      unfold canonicalEntry
      rw [if_pos rfl]
      simp
    · by_cases h2 : (i : ℕ) / 2 = (j : ℕ) / 2
      · by_cases h3 : (i : ℕ) % 2 = 0
        · rw [canonicalEntry_block_even b i j hij h2 h3]
          rw [canonicalEntry_block_odd b j i (Ne.symm hij) (by omega) (by omega)]
          rw [show (j : ℕ) / 2 = (i : ℕ) / 2 from h2.symm]
          ring
        · rw [canonicalEntry_block_odd b i j hij h2 h3]
          rw [canonicalEntry_block_even b j i (Ne.symm hij) (by omega) (by omega)]
          rw [show (j : ℕ) / 2 = (i : ℕ) / 2 from h2.symm]
          ring
      · rw [canonicalEntry_eq_zero b i j hij h2,
          canonicalEntry_eq_zero b j i (Ne.symm hij) (by omega)]
        ring

end PfCanonInd

namespace Det
namespace PfCanonInd

/-- Entries of the standard symplectic matrix `J = [[0,-1],[1,0]]`. -/
lemma JQ_apply_inl_inr {m : ℕ} (a c : Fin m) :
    Matrix.J (Fin m) ℚ (Sum.inl a) (Sum.inr c) = if a = c then -1 else 0 := by
  rw [Matrix.J, Matrix.fromBlocks_apply₁₂]
  by_cases h : a = c <;> simp [h, Matrix.one_apply]

lemma JQ_apply_inr_inl {m : ℕ} (a c : Fin m) :
    Matrix.J (Fin m) ℚ (Sum.inr a) (Sum.inl c) = if a = c then 1 else 0 := by
  rw [Matrix.J, Matrix.fromBlocks_apply₂₁]
  by_cases h : a = c <;> simp [h, Matrix.one_apply]

lemma JQ_apply_inl_inl {m : ℕ} (a c : Fin m) :
    Matrix.J (Fin m) ℚ (Sum.inl a) (Sum.inl c) = 0 := by
  rw [Matrix.J, Matrix.fromBlocks_apply₁₁]
  rfl

lemma JQ_apply_inr_inr {m : ℕ} (a c : Fin m) :
    Matrix.J (Fin m) ℚ (Sum.inr a) (Sum.inr c) = 0 := by
  rw [Matrix.J, Matrix.fromBlocks_apply₂₂]
  rfl

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- If the restriction of a form to a subspace `W` is nondegenerate, then `W` is
disjoint from its orthogonal complement. -/
lemma disjoint_orthogonal_of_restrict_nondegenerate (B : LinearMap.BilinForm K V)
    (hR : B.IsRefl) (W : Submodule K V) (h : (B.restrict W).Nondegenerate) :
    Disjoint W (B.orthogonal W) := by
  rw [Submodule.disjoint_def]
  intro u hu hu'
  have h0 : (B.restrict W) ⟨u, hu⟩ = 0 := by
    ext w
    show B (u : V) (w : V) = 0
    have hw := LinearMap.BilinForm.isOrtho_def.mp
      ((LinearMap.BilinForm.mem_orthogonal_iff.mp hu') w w.2)
    have hwu : B (u : V) w = 0 := hR w u hw
    exact hwu.symm ▸ rfl
  have h1 := h ⟨u, hu⟩ (fun w => by
    have hw : (B.restrict W) ⟨u, hu⟩ w = (0 : W →ₗ[K] K) w := by rw [h0]
    exact hw)
  have h2 : (⟨u, hu⟩ : W) = 0 := h1
  have := congrArg (Subtype.val) h2
  simpa using this

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- A hyperbolic pair spans a `2`-dimensional subspace. -/
lemma finrank_span_pair_eq_two {e f : V} (hli : LinearIndependent K ![e, f]) :
    finrank K (Submodule.span K {e, f}) = 2 := by
  have hspan : Submodule.span K (Set.range ![e, f]) = Submodule.span K {e, f} := by
    congr 1
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a <;> simp
    · intro hx
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hspan]
  rw [finrank_span_eq_card hli, Fintype.card_fin]

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In a two-dimensional space, a pair pairing nontrivially spans the whole space. -/
lemma span_eq_top_of_pair_nondegenerate (B : LinearMap.BilinForm K V) (hB : B.IsAlt)
    {e f : V} (hef : B e f ≠ 0) (h2 : finrank K V = 2) :
    Submodule.span K {e, f} = ⊤ := by
  have hli : LinearIndependent K ![e, f] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg (B e) hab
    have h2' := congrArg (B f) hab
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, map_zero, Pi.zero_apply] at h1 h2'
    have hfe : B f e = -B e f := by
      have h0 : -(B e) f = (B f) e := hB.neg_eq e f
      exact h0.symm
    rw [hB.self_eq_zero e, mul_zero, zero_add] at h1
    rw [hB.self_eq_zero f, mul_zero, add_zero] at h2'
    rw [hfe] at h2'
    constructor
    · rcases mul_eq_zero.mp h2' with h | h
      · exact h
      · exact absurd (neg_eq_zero.mp h) hef
    · rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hef
  have hd : finrank K (Submodule.span K {e, f}) = 2 := by
    have hspan : Submodule.span K (Set.range ![e, f]) = Submodule.span K {e, f} := by
      congr 1
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        fin_cases a <;> simp
      · intro hx
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have := Submodule.finrank_le (Submodule.span K {e, f} : Submodule K V)
  rw [hd, h2] at this
  exact Submodule.eq_top_of_finrank_eq (by rw [hd, h2])

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- The second elementary column operation, in the form `A * E p q s` at the column `p`. -/
lemma mul_E_apply_col (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) (s : ℤ)
    (i : Fin n) (j : Fin n) :
    (A * E n p q s) i j = (if j = q then A i q + s * A i p else A i j) := by
  rw [mul_E_column n A p q hpq s]

end PfCanonInd

namespace Det
namespace PfCanonInd

variable {n : ℕ}

/-- Congruence preserves antisymmetry. -/
lemma isAntisymmetric_cong (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (P : Matrix (Fin n) (Fin n) ℤ) : IsAntisymmetric n (Pᵀ * A * P) := by
  have hTA : Aᵀ = -A := isAntisymmetric_iff A |>.mp hA
  rw [isAntisymmetric_iff]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hTA]
  noncomm_ring

end PfCanonInd

namespace Det
namespace PfCanonInd


-- The sign convention of `Matrix.J`: `J` has `1` in the `(inl, inr)` entry and `-1` in the
-- `(inr, inl)` entry, so `[[0,c],[-c,0]]` is `(-c) • J`, not `c • J`.
/-- The canonical block `[[0,c],[-c,0]]` is `(-c)` times the standard `J` on `Fin 1 ⊕ Fin 1`. -/
lemma firstBlock_eq_smul_J (c : ℤ) :
    (!![0, c; -c, 0] : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv ((-c) • Matrix.J (Fin 1) ℤ) := by
  ext a d
  fin_cases a <;> fin_cases d <;>
    simp [Matrix.J, Matrix.fromBlocks, Matrix.reindex_apply, finSumFinEquiv, Fin.addCases]

end PfCanonInd
