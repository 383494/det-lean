import DetLean.Afterstories.«051_FallingFactorials»
import DetLean.Chapter.«004_MatrixMultiplication»
import Mathlib.Data.Matrix.DMatrix
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Consequences of the determinant: permutation signs and Binet--Cauchy

Upper and lower triangular determinants, determinant computations by column
operations, the Vandermonde and companion-matrix determinants, transpositions
and the sign of a permutation, the uniqueness of the determinant from its
properties, the Laplace expansion, and the Binet--Cauchy formula with its
minor and complementary-minor versions.
-/

namespace Det

open Matrix

/-- `f` is multilinear in the columns. -/
private def Multilinear {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  ∀ (j : Fin n) (a : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (s t : ℤ),
    f (a.updateCol j (fun i => s * x i + t * y i))
      = s * f (a.updateCol j x) + t * f (a.updateCol j y)

/-- `f` is alternating: it vanishes on matrices with two equal columns. -/
private def Alternating {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n), p ≠ q → (∀ i, A i p = A i q) → f A = 0

private lemma fun_eq_updateCol {n : ℕ} (v : Fin n → Fin n → ℤ) (k : Fin n) (u : Fin n → ℤ) :
    (fun i j => Function.update v k u j i) = (Matrix.of fun i j => v j i).updateCol k u := by
  funext i j
  rw [Matrix.updateCol_apply]
  by_cases h : j = k <;> simp [h]

/-- The alternating multilinear map attached to a multilinear alternating `f`. -/
private def altOf {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hml : Multilinear f) (halt : Alternating f) :
    (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ where
  toFun v := f (fun i j => v j i)
  map_update_add' := by
    intro inst v k x y
    cases Subsingleton.elim inst (instDecidableEqFin n)
    have h := @hml k (Matrix.of fun i j => v j i) x y 1 1
    simp only [one_mul] at h
    rw [show (fun i => x i + y i) = (x + y) from rfl] at h
    rw [← fun_eq_updateCol] at h
    rw [← fun_eq_updateCol] at h
    rw [← fun_eq_updateCol] at h
    exact h
  map_update_smul' := by
    intro inst v k c x
    cases Subsingleton.elim inst (instDecidableEqFin n)
    have h := @hml k (Matrix.of fun i j => v j i) x 0 c 0
    simp only [Pi.zero_apply, mul_zero, add_zero, smul_eq_mul] at h
    rw [show (fun i => c * x i) = (c • x : Fin n → ℤ) from rfl] at h
    rw [← fun_eq_updateCol] at h
    rw [← fun_eq_updateCol] at h
    simp only [zero_mul, add_zero] at h
    exact h
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    exact halt (fun i j => v j i) i j hne (fun t => congrFun hij t)

private lemma det_basisFun_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (Pi.basisFun ℤ (Fin n)).det (fun j => fun i => A i j) = det n A := by
  rw [show det n A = A.det from det_eq_mathlib n A, Basis.det_apply]
  congr 1

/-! ## Triangular determinants and column operations -/

/-- 1. Example: for an upper-triangular `n × n` matrix `A` (zero below the diagonal),
expanding along the first column gives `det A = ∏ i, A i i`. -/
theorem det_upperTriangular (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j : Fin n, j < i → A i j = 0) :
    det n A = ∏ i : Fin n, A i i := by
  rw [show det n A = A.det from det_eq_mathlib n A]
  exact Matrix.det_of_upperTriangular (by
    intro i j hij
    exact h i j hij)

/-- 2. Example: for a lower-triangular `A` (zero above the diagonal),
`det A = ∏ i, A i i`, using the transpose and the upper-triangular case. -/
theorem det_lowerTriangular (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j : Fin n, i < j → A i j = 0) :
    det n A = ∏ i : Fin n, A i i := by
  rw [show det n A = A.det from det_eq_mathlib n A]
  exact Matrix.det_of_lowerTriangular A (by
    intro i j hij
    exact h i j hij)

/-- 3. Example: adding a multiple of one column to another creates zeros; for the
`3 × 3` matrix `[[4,9,2],[3,5,7],[8,1,6]]` this gives `det = 360`. -/
theorem det_three_by_three_column_ops :
    det 3 (!![4, 9, 2; 3, 5, 7; 8, 1, 6] : Matrix (Fin 3) (Fin 3) ℤ) = 360 := by
  decide +kernel

/-- 4. Example: column operations on a `4 × 4` matrix: the determinant of
`[[16,3,2,13],[5,10,11,8],[9,6,7,12],[4,15,14,1]]` is `0`. -/
theorem det_four_by_four_column_ops :
    det 4 (!![16, 3, 2, 13; 5, 10, 11, 8; 9, 6, 7, 12; 4, 15, 14, 1] :
      Matrix (Fin 4) (Fin 4) ℤ) = 0 := by
  decide +kernel


/-- 5. Example: for the `n × n` matrix with `x` on the diagonal and `y` elsewhere
(`n ≥ 1`), `det = (x + (n-1) y) (x - y)^(n-1)`. -/
private lemma det_diag_rat (n : ℕ) (hn : 1 ≤ n) (x y : ℚ) :
    (Matrix.of (fun i j : Fin n => if i = j then x else y) : Matrix (Fin n) (Fin n) ℚ).det
      = (x + ((n : ℚ) - 1) * y) * (x - y) ^ (n - 1) := by
  by_cases hxy : x = y
  · subst hxy
    rw [show (fun i j : Fin n => if i = j then x else x) = (fun _ _ : Fin n => x) by
      funext i j
      by_cases h : i = j <;> simp [h]]
    rw [show (Matrix.of (fun _ _ : Fin n => x) : Matrix (Fin n) (Fin n) ℚ)
        = x • (Matrix.of fun _ _ : Fin n => (1:ℚ)) by
      ext i j
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, mul_one]]
    rw [Matrix.det_smul]
    rcases Nat.eq_or_lt_of_le hn with h1 | h2
    · subst h1
      rw [Fintype.card_fin, pow_one]
      norm_num
    · have hJ : (Matrix.of (fun _ _ : Fin n => (1:ℚ)) : Matrix (Fin n) (Fin n) ℚ).det = 0 := by
        apply Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        · intro h
          simp at h
        · funext c
          rw [Matrix.of_apply, Matrix.of_apply]
      rw [hJ, mul_zero]
      rw [show (n : ℚ) - 1 = ((n - 1 : ℕ) : ℚ) by rw [Nat.cast_sub hn]; push_cast; ring]
      rw [show (x - x : ℚ) = 0 by ring, zero_pow (by omega : n - 1 ≠ 0)]
      ring
  · have hne : (x - y) ≠ 0 := sub_ne_zero.mpr hxy
    have hM : (Matrix.of (fun i j : Fin n => if i = j then x else y) : Matrix (Fin n) (Fin n) ℚ)
        = (x - y) • (1 + Matrix.replicateCol (Fin 1) (fun _ => y / (x - y))
            * Matrix.replicateRow (Fin 1) (fun _ => (1:ℚ))) := by
      ext i j
      rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul]
      rw [show (∑ _x : Fin 1, replicateCol (Fin 1) (fun _ => y / (x - y)) i _x
            * replicateRow (Fin 1) (fun _ => (1:ℚ)) _x j) = y / (x - y) by
        rw [Fin.sum_univ_one]
        rw [Matrix.replicateCol_apply, Matrix.replicateRow_apply, mul_one]]
      by_cases h : i = j
      · rw [if_pos h, if_pos h]
        field_simp
      · rw [if_neg h, if_neg h]
        field_simp
    rw [hM, Matrix.det_smul]
    rw [Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
      (u := fun _ => y / (x - y)) (v := fun _ => (1:ℚ))]
    rw [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    rw [show (x - y) ^ n * (1 + (n : ℚ) * (y / (x - y)))
        = (x - y) ^ (n - 1) * (x + ((n : ℚ) - 1) * y) from by
      rw [show (x - y) ^ n = (x - y) ^ (n - 1) * (x - y) from by
        rw [← pow_succ]
        congr 1
        omega]
      field_simp
      ring]
    ring

theorem det_diagonal_plus_constant (n : ℕ) (hn : 1 ≤ n) (x y : ℤ) :
    det n (fun i j : Fin n => if i = j then x else y)
      = (x + ((n : ℤ) - 1) * y) * (x - y) ^ (n - 1) := by
  rw [show det n (fun i j : Fin n => if i = j then x else y)
      = (Matrix.of (fun i j : Fin n => if i = j then x else y)).det from
    det_eq_mathlib n _]
  have h := det_diag_rat n hn (x : ℚ) (y : ℚ)
  have hcast : (Matrix.of (fun i j : Fin n => if i = j then (x : ℚ) else (y : ℚ)) : Matrix (Fin n) (Fin n) ℚ)
      = (Int.castRingHom ℚ).mapMatrix (Matrix.of fun i j : Fin n => if i = j then x else y) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hcast, ← RingHom.map_det] at h
  have h2 : (((Matrix.of (fun i j : Fin n => if i = j then x else y) : Matrix (Fin n) (Fin n) ℤ).det : ℚ))
      = (((x + ((n : ℤ) - 1) * y) * (x - y) ^ (n - 1) : ℤ) : ℚ) := by
    rw [show ((Matrix.of (fun i j : Fin n => if i = j then x else y) : Matrix (Fin n) (Fin n) ℤ).det : ℚ)
        = (Int.castRingHom ℚ) (Matrix.of (fun i j : Fin n => if i = j then x else y) : Matrix (Fin n) (Fin n) ℤ).det from rfl]
    rw [h]
    push_cast
    ring
  exact_mod_cast h2

/-- 6. Example: the determinant of the Vandermonde matrix
`V(x₁, …, xₙ)` with `[V]_{i,j} = xᵢ^(j-1)` is
`∏_{u < v} (x_v - x_u)`, the product over all pairs of rows with `u < v`. -/
theorem det_vandermonde (n : ℕ) (x : Fin n → ℤ) :
    det n (Matrix.vandermonde x) = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  have h := det_eq_mathlib n (Matrix.vandermonde x)
  rw [Matrix.det_vandermonde] at h
  exact h

/-! ## The companion matrix -/

open Matrix

/-- The companion matrix of the polynomial `x ^ n + a 0 * x ^ (n-1) + ... + a n`:
`x` on the diagonal (except the last), `-1` on the subdiagonal, and the last column
`a n, a (n-1), ..., a 1` with `a 0 * x + a 1` at the bottom. -/
def companion (n : ℕ) (x : ℤ) (a : Fin (n+1) → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    if j.val + 1 = n then
      if i.val + 1 = n then a 0 * x + a 1 else a ⟨n - i.val, by omega⟩
    else if i.val = j.val then x
    else if i.val = j.val + 1 then -1
    else 0

lemma castSucc_zero_eq (m : ℕ) : ((0 : Fin (m+1)).castSucc : Fin (m+2)) = 0 := by
  apply Fin.ext
  simp

lemma castSucc_one_eq (m : ℕ) (hm : 1 ≤ m) : ((1 : Fin (m+1)).castSucc : Fin (m+2)) = 1 := by
  apply Fin.ext
  simp
  omega

-- submatrix deleting row 0 and column 0
lemma companion_submatrix_zero (m : ℕ) (x : ℤ) (a : Fin (m+2) → ℤ) :
    (companion (m+1) x a).submatrix Fin.succ Fin.succ
      = companion m x (fun i => a i.castSucc) := by
  ext i j
  have hj : j.val < m := j.isLt
  have hcast : ((Fin.castSucc j : Fin (m+1)) : ℕ) = j.val := by simp
  simp only [Matrix.submatrix_apply, companion, Fin.val_succ, hcast]
  by_cases h : j.val + 1 = m
  · rw [if_pos (by omega : j.val + 1 + 1 = m + 1), if_pos h]
    by_cases hi : i.val + 1 = m
    · rw [if_pos (by omega : i.val + 1 + 1 = m + 1), if_pos hi]
      have h0 : ((0 : Fin (m+1)).castSucc : Fin (m+2)) = 0 := castSucc_zero_eq m
      have h1 : ((1 : Fin (m+1)).castSucc : Fin (m+2)) = 1 := castSucc_one_eq m (by omega)
      simp only [h0, h1]
    · rw [if_neg (by omega : ¬ i.val + 1 + 1 = m + 1), if_neg hi]
      congr 1
      apply Fin.ext
      simp only [Fin.val_mk, Fin.coe_castSucc]
      omega
  · rw [if_neg (by omega : ¬ j.val + 1 + 1 = m + 1), if_neg h]
    by_cases h2 : i.val = j.val
    · rw [if_pos (by omega : i.val + 1 = j.val + 1), if_pos h2]
    · rw [if_neg (by omega : ¬ i.val + 1 = j.val + 1), if_neg h2]
      by_cases h3 : i.val = j.val + 1
      · rw [if_pos (by omega : i.val + 1 = j.val + 1 + 1), if_pos h3]
      · rw [if_neg (by omega : ¬ i.val + 1 = j.val + 1 + 1), if_neg h3]

lemma det_upperTriangular' (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ)
    (h : ∀ i j : Fin N, j < i → A i j = 0) :
    det N A = ∏ i : Fin N, A i i := by
  show detRec N A = _
  rw [det_eq_mathlib]
  exact Matrix.det_of_upperTriangular (fun i j hij => h i j hij)

-- submatrix deleting row 0 and the last column
lemma companion_submatrix_last (m : ℕ) (x : ℤ) (a : Fin (m+2) → ℤ) :
    det m ((companion (m+1) x a).submatrix Fin.succ (Fin.last m).succAbove)
      = (-1) ^ m := by
  rw [Fin.succAbove_last]
  have htri : ∀ i j : Fin m, j < i →
      (companion (m+1) x a).submatrix Fin.succ Fin.castSucc i j = 0 := by
    intro i j hji
    simp only [Matrix.submatrix_apply, companion, Fin.val_succ, Fin.coe_castSucc]
    rw [if_neg (by omega : ¬ j.val + 1 = m + 1),
        if_neg (by omega : ¬ i.val + 1 = j.val),
        if_neg (by omega : ¬ i.val + 1 = j.val + 1)]
  have hdiag : ∀ i : Fin m,
      (companion (m+1) x a).submatrix Fin.succ Fin.castSucc i i = -1 := by
    intro i
    simp only [Matrix.submatrix_apply, companion, Fin.val_succ, Fin.coe_castSucc]
    rw [if_neg (by omega : ¬ i.val + 1 = m + 1),
        if_neg (by omega : ¬ i.val + 1 = i.val)]
    simp
  calc det m ((companion (m+1) x a).submatrix Fin.succ Fin.castSucc)
      = ∏ i : Fin m, (companion (m+1) x a).submatrix Fin.succ Fin.castSucc i i :=
        det_upperTriangular' _ _ htri
    _ = ∏ _i : Fin m, (-1 : ℤ) := Finset.prod_congr rfl fun i _ => hdiag i
    _ = (-1) ^ m := by simp

lemma companion_row_zero_zero (M : ℕ) (hM : 1 ≤ M) (x : ℤ) (a : Fin (M+2) → ℤ) :
    companion (M+1) x a 0 0 = x := by
  simp only [companion, Fin.val_zero, zero_add]
  rw [if_neg (by omega : ¬ (1 = M + 1))]
  simp

lemma companion_row_zero_last (M : ℕ) (hM : 1 ≤ M) (x : ℤ) (a : Fin (M+2) → ℤ) :
    companion (M+1) x a 0 (Fin.last M) = a (Fin.last (M+1)) := by
  simp only [companion, Fin.val_zero, zero_add, Fin.val_last]
  rw [if_neg (by omega : ¬ (1 = M + 1))]
  congr 1

lemma companion_row_zero_other (M : ℕ) (hM : 1 ≤ M) (x : ℤ) (a : Fin (M+2) → ℤ)
    (j : Fin (M+1)) (hj0 : j ≠ 0) (hjl : j ≠ Fin.last M) :
    companion (M+1) x a 0 j = 0 := by
  have hj : j.val < M + 1 := j.isLt
  have hjne : j.val ≠ 0 := by intro h; apply hj0; exact Fin.ext (by simpa using h)
  have hjle : j.val ≠ M := by
    intro h; apply hjl; exact Fin.ext (by simpa using h)
  simp only [companion, Fin.val_zero, zero_add]
  split_ifs with h1 h2 h3 h4
  all_goals first
    | rfl
    | (exfalso; omega)

lemma sum_eq_ends (M : ℕ) (hM : 1 ≤ M) (f : Fin (M+1) → ℤ)
    (hf : ∀ j, j ≠ 0 → j ≠ Fin.last M → f j = 0) :
    ∑ j : Fin (M+1), f j = f 0 + f (Fin.last M) := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : ((0 : Fin (M'+1)).castSucc : Fin (M'+2)) = 0 := by
    apply Fin.ext
    simp
  rw [h0]
  have hz : ∑ i : Fin M', f (i.succ.castSucc) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply hf
    · intro h
      have := congrArg Fin.val h
      simp at this
    · intro h
      have := congrArg Fin.val h
      simp at this
      omega
  rw [hz]
  ring

lemma sum_pow_succ (M : ℕ) (a : Fin (M+1) → ℤ) (x : ℤ) :
    x * (∑ i : Fin (M+1), a i * x ^ (M - (i : ℕ)))
      = ∑ i : Fin (M+1), a i * x ^ (M + 1 - (i : ℕ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : M + 1 - (i : ℕ) = (M - (i : ℕ)) + 1 := by omega
  rw [h, pow_succ]
  ring

lemma neg_one_mul_self (M : ℕ) (y : ℤ) : (-1 : ℤ) ^ M * y * (-1) ^ M = y := by
  have hsgn : (-1 : ℤ) ^ M * (-1) ^ M = 1 := by
    rw [← pow_add, show M + M = 2 * M by ring, pow_mul]
    norm_num
  rw [mul_comm ((-1) ^ M * y) ((-1) ^ M), ← mul_assoc, hsgn, one_mul]

lemma det_companion_aux (n : ℕ) : 1 ≤ n → ∀ (x : ℤ) (a : Fin (n+1) → ℤ),
    det n (companion n x a) = ∑ i : Fin (n+1), a i * x ^ (n - (i : ℕ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn x a
    obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
    cases M with
    | zero =>
      -- n = 1
      show detRec 1 (companion 1 x a) = _
      rw [detRec_one, Fin.sum_univ_two]
      have h00 : companion 1 x a 0 0 = a 0 * x + a 1 := by
        simp [companion]
      rw [h00]
      norm_num
    | succ K =>
      -- n = K + 2, so M = K + 1 ≥ 1
      have hM : 1 ≤ K + 1 := by omega
      have hA : det (K + 2) (companion (K + 2) x a)
          = ∑ j : Fin (K + 2), (-1) ^ (j : ℕ) * companion (K + 2) x a 0 j *
              det (K + 1) ((companion (K + 2) x a).submatrix Fin.succ j.succAbove) := by
        show detRec (K + 2) (companion (K + 2) x a) = _
        rw [det_eq_mathlib, Matrix.det_succ_row_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← det_eq_mathlib]
        rfl
      have hf : ∀ j : Fin (K + 2), j ≠ 0 → j ≠ Fin.last (K + 1) →
          (-1) ^ (j : ℕ) * companion (K + 2) x a 0 j *
              det (K + 1) ((companion (K + 2) x a).submatrix Fin.succ j.succAbove) = 0 := by
        intro j hj0 hjl
        rw [companion_row_zero_other (K + 1) hM x a j hj0 hjl, mul_zero, zero_mul]
      have hterm0 :
          (-1) ^ ((0 : Fin (K + 2)) : ℕ) * companion (K + 2) x a 0 0 *
              det (K + 1) ((companion (K + 2) x a).submatrix Fin.succ (0 : Fin (K + 2)).succAbove)
            = x * det (K + 1) (companion (K + 1) x (fun i => a i.castSucc)) := by
        rw [Fin.val_zero, pow_zero, one_mul, companion_row_zero_zero (K + 1) hM x a,
          Fin.succAbove_zero, companion_submatrix_zero (K + 1) x a]
      have htermlast :
          (-1) ^ ((Fin.last (K + 1) : Fin (K + 2)) : ℕ) *
              companion (K + 2) x a 0 (Fin.last (K + 1)) *
              det (K + 1) ((companion (K + 2) x a).submatrix Fin.succ (Fin.last (K + 1)).succAbove)
            = (-1) ^ (K + 1) * a (Fin.last (K + 2)) * (-1) ^ (K + 1) := by
        rw [Fin.val_last, companion_row_zero_last (K + 1) hM x a,
          companion_submatrix_last (K + 1) x a]
      have hsum := sum_eq_ends (K + 1) (by omega)
        (fun j : Fin (K + 2) => (-1) ^ (j : ℕ) * companion (K + 2) x a 0 j *
              det (K + 1) ((companion (K + 2) x a).submatrix Fin.succ j.succAbove)) hf
      rw [hA, hsum]
      simp only [hterm0, htermlast]
      rw [ih (K + 1) (by omega) hM x (fun i => a i.castSucc)]
      -- final arithmetic
      have hx : x * (∑ i : Fin (K + 2), a i.castSucc * x ^ (K + 1 - (i : ℕ)))
          = ∑ i : Fin (K + 2), a i.castSucc * x ^ (K + 2 - (i : ℕ)) :=
        sum_pow_succ (K + 1) (fun i => a i.castSucc) x
      rw [hx, neg_one_mul_self]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]

theorem det_companion (n : ℕ) (hn : 1 ≤ n) (x : ℤ) (a : Fin (n+1) → ℤ) :
    det n (companion n x a) = ∑ i : Fin (n+1), a i * x ^ (n - (i : ℕ)) :=
  det_companion_aux n hn x a

/-! ## Transpositions and signs -/

/-- 8. Definition: the transposition swapping positions `i` and `j` of a list. -/
def swapAt (l : List ℤ) (i j : ℕ) : List ℤ := l.set i (l.getD j 0) |>.set j (l.getD i 0)

/-- 8. Definition: transpositions of a list are "adjacent" when the swapped
positions differ by one, in either order (`j = i + 1` or `j = i - 1`, which for
natural numbers is `i = j + 1`). -/
def IsAdjacentTransposition (_l : List ℤ) (i j : ℕ) : Prop := j = i + 1 ∨ i = j + 1

/-- Perform the adjacent transpositions at positions `idxs` (each `i` swaps
positions `i` and `i + 1`), from left to right. -/
def adjacentSwaps (l : List ℤ) (idxs : List ℕ) : List ℤ :=
  idxs.foldl (fun l i => swapAt l i (i+1)) l

/-- 9. Example: for the permutation I `3, 2, 5, 1, 4`, swapping the values `3` and
`1` (at positions `1` and `4`, 1-based) gives II `1, 2, 5, 3, 4`, and II is also
obtained from I by `2 * (4 - 1) - 1 = 2 * 3 - 1 = 5` adjacent transpositions:
swap `3` with `2`, then `3` with `5`, then `3` with `1`, then `5` with `1`, then
`2` with `1`. -/
theorem example_swapAt :
    swapAt [3, 2, 5, 1, 4] 0 3 = [1, 2, 5, 3, 4] ∧
    adjacentSwaps [3, 2, 5, 1, 4] [0, 1, 2, 1, 0] = [1, 2, 5, 3, 4] ∧
    [0, 1, 2, 1, 0].length = 2 * 3 - 1 := by
  decide

lemma length_swapAt (l : List ℤ) (i j : ℕ) : (swapAt l i j).length = l.length := by
  simp [swapAt]

lemma swapAt_zero_one (a b : ℤ) (t : List ℤ) : swapAt (a :: b :: t) 0 1 = b :: a :: t := by
  simp [swapAt]

lemma swapAt_cons_succ (c : ℤ) (t : List ℤ) (i : ℕ) :
    swapAt (c :: t) (i + 1) (i + 2) = c :: swapAt t i (i + 1) := by
  simp [swapAt, List.set_cons_succ, List.getD_cons_succ]

lemma swapAt_append_length (pre : List ℤ) (a b : ℤ) (post : List ℤ) :
    swapAt (pre ++ a :: b :: post) pre.length (pre.length + 1) = pre ++ b :: a :: post := by
  induction pre with
  | nil => exact swapAt_zero_one a b post
  | cons c pre ih =>
    show swapAt (c :: (pre ++ a :: b :: post)) (pre.length + 1) (pre.length + 1 + 1)
      = c :: (pre ++ b :: a :: post)
    rw [swapAt_cons_succ, ih]

lemma swapAt_eq_take_drop (l : List ℤ) (i : ℕ) (hi : i + 1 < l.length) :
    swapAt l i (i + 1) = l.take i ++ l[i+1] :: l[i] :: l.drop (i + 2) := by
  induction i generalizing l with
  | zero =>
    match l with
    | [] => simp at hi
    | [_] => simp at hi
    | a :: b :: t => simp [swapAt_zero_one]
  | succ i ih =>
    match l with
    | [] => simp at hi
    | c :: t =>
      rw [swapAt_cons_succ]
      have ht : i + 1 < t.length := by simpa using hi
      rw [ih t ht]
      simp

lemma perm_swap_sandwich (pre : List ℤ) (a b : ℤ) (post : List ℤ) :
    (pre ++ b :: a :: post).Perm (pre ++ a :: b :: post) :=
  List.Perm.append_left pre (List.Perm.swap a b post)

lemma swapAt_perm (l : List ℤ) (i : ℕ) (hi : i + 1 < l.length) :
    (swapAt l i (i + 1)).Perm l := by
  have h : l = l.take i ++ l[i] :: l[i+1] :: l.drop (i+2) := by
    conv_lhs => rw [← List.take_append_drop i l]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi]
  rw [swapAt_eq_take_drop l i hi]
  exact (perm_swap_sandwich _ _ _ _).trans (h ▸ List.Perm.refl l)

lemma nodup_swapAt (l : List ℤ) (h : l.Nodup) (i : ℕ) (hi : i + 1 < l.length) :
    (swapAt l i (i + 1)).Nodup :=
  (swapAt_perm l i hi).symm.nodup h


/-! ## Change of τ under one adjacent transposition -/

/-! ## Inversion count: append and cons formulas -/

/-- Cross inversion count: number of pairs `(z, y)` with `z` in `p`, `y` in `q`, `z > y`. -/
def cross (p q : List ℤ) : ℕ := (q.map fun y => (p.filter fun z => y < z).length).sum

lemma cross_cons (p : List ℤ) (x : ℤ) (q : List ℤ) :
    cross p (x :: q) = (p.filter fun z => x < z).length + cross p q := by
  simp [cross]

lemma cross_append_singleton (p q : List ℤ) (x : ℤ) :
    cross p (q ++ [x]) = cross p q + (p.filter fun z => x < z).length := by
  simp [cross, List.map_append, List.sum_append]

lemma cross_singleton (x : ℤ) (q : List ℤ) :
    cross [x] q = (q.filter fun y => y < x).length := by
  induction q with
  | nil => simp [cross]
  | cons a q ih =>
    rw [cross_cons, ih]
    by_cases h : a < x <;> simp [h] <;> omega

lemma τ_append (p q : List ℤ) : τ (p ++ q) = τ p + τ q + cross p q := by
  induction q using List.reverseRecOn with
  | nil => rw [List.append_nil]; simp [cross, τ]
  | append_singleton q x ih =>
    rw [← List.append_assoc, τ_append_singleton, ih, τ_append_singleton,
      cross_append_singleton, List.filter_append, List.length_append]
    omega

lemma τ_singleton (x : ℤ) : τ [x] = 0 := by
  have h := τ_append_singleton ([] : List ℤ) x
  simpa [τ] using h

lemma τ_cons (x : ℤ) (q : List ℤ) : τ (x :: q) = τ q + (q.filter fun y => y < x).length := by
  have h := τ_append [x] q
  simpa [τ_singleton, cross_singleton] using h

lemma τ_append_cons (p : List ℤ) (x : ℤ) (q : List ℤ) :
    τ (p ++ x :: q)
      = τ p + τ q + cross p q + (q.filter fun y => y < x).length
        + (p.filter fun z => x < z).length := by
  rw [τ_append, τ_cons, cross_cons]
  omega


/-! ## The adjacent transposition of a list -/

/-- Swap the entries at positions `i` and `j` of a list (identity outside the range). -/

lemma cross_cons_left (x : ℤ) (p q : List ℤ) :
    cross (x :: p) q = (q.filter fun y => y < x).length + cross p q := by
  induction q with
  | nil => simp [cross]
  | cons a q ih =>
    rw [cross_cons, ih, cross_cons, List.filter_cons]
    by_cases h : a < x <;> simp [h] <;> omega

lemma τ_swap_first (a b : ℤ) (t : List ℤ) :
    (τ (b :: a :: t) : ℤ)
      = τ (a :: b :: t) + (if a < b then 1 else if b < a then -1 else 0) := by
  have hba : τ (b :: a :: t) = τ t + (t.filter fun y => y < a).length
      + (if a < b then 1 else 0) + (t.filter fun y => y < b).length := by
    rw [τ_cons b (a :: t), τ_cons a t, List.filter_cons]
    by_cases hab : a < b <;> simp [hab] <;> omega
  have hab' : τ (a :: b :: t) = τ t + (t.filter fun y => y < b).length
      + (if b < a then 1 else 0) + (t.filter fun y => y < a).length := by
    rw [τ_cons a (b :: t), τ_cons b t, List.filter_cons]
    by_cases hab : b < a <;> simp [hab] <;> omega
  rw [hba, hab']
  split_ifs with h1 h2 <;> omega


lemma cross_swap (p : List ℤ) (a b : ℤ) (q : List ℤ) :
    cross p (b :: a :: q) = cross p (a :: b :: q) := by
  rw [cross_cons, cross_cons, cross_cons, cross_cons]
  omega

/-- Swapping two adjacent entries of a list changes `τ` by `±1` (or `0` if equal). -/
lemma τ_swap_prefix (pre : List ℤ) (a b : ℤ) (post : List ℤ) :
    (τ (pre ++ b :: a :: post) : ℤ)
      = τ (pre ++ a :: b :: post) + (if a < b then 1 else if b < a then -1 else 0) := by
  have h1 : τ (pre ++ b :: a :: post) = τ pre + τ (b :: a :: post) + cross pre (b :: a :: post) :=
    τ_append pre (b :: a :: post)
  have h2 : τ (pre ++ a :: b :: post) = τ pre + τ (a :: b :: post) + cross pre (a :: b :: post) :=
    τ_append pre (a :: b :: post)
  have hc : cross pre (b :: a :: post) = cross pre (a :: b :: post) := cross_swap pre a b post
  have ht : (τ (b :: a :: post) : ℤ)
      = τ (a :: b :: post) + (if a < b then 1 else if b < a then -1 else 0) := τ_swap_first a b post
  rw [h1, h2, hc]
  push_cast
  omega

/-- The one-step change of `τ` under an adjacent transposition, as a disjunction in `ℕ`. -/
lemma τ_swapAt_step (l : List ℤ) (h : l.Nodup) (i : ℕ) (hi : i + 1 < l.length) :
    τ (swapAt l i (i + 1)) = τ l + 1 ∨ τ (swapAt l i (i + 1)) + 1 = τ l := by
  have hl : l = l.take i ++ l[i] :: l[i+1] :: l.drop (i+2) := by
    conv_lhs => rw [← List.take_append_drop i l]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi]
  have hswap : swapAt l i (i + 1) = l.take i ++ l[i+1] :: l[i] :: l.drop (i+2) :=
    swapAt_eq_take_drop l i hi
  have hne : l[i] ≠ l[i+1] := by
    intro heq
    have hinj := h.getElem_inj_iff (i := i) (hi := by omega) (j := i + 1) (hj := hi)
    have : i = i + 1 := hinj.mp heq
    omega
  have hτ := τ_swap_prefix (l.take i) (l[i]) (l[i+1]) (l.drop (i+2))
  rw [← hswap, ← hl] at hτ
  by_cases hab : l[i] < l[i+1]
  · left
    rw [if_pos hab] at hτ
    omega
  · right
    have hba : l[i+1] < l[i] := by omega
    rw [if_neg hab, if_pos hba] at hτ
    omega


lemma τ_eq_zero_of_sorted (l : List ℤ) (hs : l.Sorted (· ≤ ·)) : τ l = 0 := by
  induction l with
  | nil => simp [τ]
  | cons a t ih =>
    rw [τ_cons, ih (hs.of_cons)]
    have : t.filter (fun y => y < a) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      have hle := List.rel_of_sorted_cons hs y hy
      simp only [decide_eq_true_eq, not_lt]
      exact hle
    rw [this]
    simp

lemma length_adjacentSwaps (l : List ℤ) (idxs : List ℕ) :
    (idxs.foldl (fun l i => swapAt l i (i+1)) l).length = l.length := by
  induction idxs generalizing l with
  | nil => rfl
  | cons i idxs ih => rw [List.foldl_cons, ih, length_swapAt]


lemma nodup_adjacentSwaps (l : List ℤ) (h : l.Nodup) (idxs : List ℕ)
    (hidx : ∀ i ∈ idxs, i + 1 < l.length) : (adjacentSwaps l idxs).Nodup := by
  induction idxs generalizing l with
  | nil => exact h
  | cons i idxs ih =>
    rw [adjacentSwaps, List.foldl_cons]
    apply ih
    · exact nodup_swapAt l h i (hidx i List.mem_cons_self)
    · intro j hj
      rw [length_swapAt]
      exact hidx j (List.mem_cons_of_mem _ hj)

/-- Invariant along a sequence of adjacent swaps. -/
lemma adjacentSwaps_aux (idxs : List ℕ) :
    ∀ (l : List ℤ), l.Nodup → (∀ i ∈ idxs, i + 1 < l.length) →
      τ l ≤ τ (adjacentSwaps l idxs) + idxs.length ∧
        (τ l + idxs.length) % 2 = τ (adjacentSwaps l idxs) % 2 := by
  induction idxs with
  | nil => intro l _ _; simp [adjacentSwaps]
  | cons i idxs ih =>
    intro l h hidx
    have hi : i + 1 < l.length := hidx i List.mem_cons_self
    have hstep := τ_swapAt_step l h i hi
    have hnodup' : (swapAt l i (i+1)).Nodup := nodup_swapAt l h i hi
    have hidx' : ∀ j ∈ idxs, j + 1 < (swapAt l i (i+1)).length := by
      intro j hj
      rw [length_swapAt]
      exact hidx j (List.mem_cons_of_mem _ hj)
    have ih' := ih (swapAt l i (i+1)) hnodup' hidx'
    obtain ⟨hle, hpar⟩ := ih'
    have hfold : adjacentSwaps l (i :: idxs) = adjacentSwaps (swapAt l i (i+1)) idxs := rfl
    rw [hfold, List.length_cons]
    constructor
    · omega
    · have hpar' : (τ l + (idxs.length + 1)) % 2 = (τ (swapAt l i (i+1)) + idxs.length) % 2 := by
        rcases hstep with h | h
        · rw [h]; omega
        · rw [show τ l = τ (swapAt l i (i+1)) + 1 from by omega]
          omega
      rw [hpar']
      exact hpar

/-- 10. Theorem (lower bound and parity): if a permutation of `n` distinct integers
has inversion number `τ = T` (in `τ`, the reversal count), then any sequence of adjacent
transpositions turning it into the increasing order uses at least `T` swaps
and has the same parity as `T`. The sufficiency half (`T` swaps suffice) is
`tau_adjacent_transpositions_suffices`. -/
theorem tau_adjacent_transpositions (l : List ℤ) (h : l.Nodup) (idxs : List ℕ)
    (hidx : ∀ i ∈ idxs, i + 1 < l.length)
    (hsorted : (adjacentSwaps l idxs).Sorted (· ≤ ·)) :
    τ l ≤ idxs.length ∧ τ l % 2 = idxs.length % 2 := by
  have hnod := nodup_adjacentSwaps l h idxs hidx
  have hτ0 : τ (adjacentSwaps l idxs) = 0 := τ_eq_zero_of_sorted _ hsorted
  obtain ⟨hle, hpar⟩ := adjacentSwaps_aux idxs l h hidx
  constructor
  · omega
  · have h2 : (τ l + idxs.length) % 2 = (τ l % 2 + idxs.length % 2) % 2 := Nat.add_mod ..
    rw [hτ0] at hpar
    have hlt : τ l % 2 < 2 := Nat.mod_lt _ (by omega)
    have hlt2 : idxs.length % 2 < 2 := Nat.mod_lt _ (by omega)
    have := hpar
    rw [h2] at this
    omega

/-- If a list is not sorted, some adjacent pair is decreasing. -/
private lemma exists_adjacent_gt_of_not_sorted (l : List ℤ) (h : ¬ l.Sorted (· ≤ ·)) :
    ∃ (i : ℕ) (h1 : i < l.length) (h2 : i + 1 < l.length),
      l.get ⟨i+1, h2⟩ < l.get ⟨i, h1⟩ := by
  induction l with
  | nil => exact absurd List.sorted_nil h
  | cons a t ih =>
    cases t with
    | nil => exact absurd (List.sorted_singleton a) h
    | cons b t =>
      by_cases hba : b < a
      · exact ⟨0, by simp, by simp, by simpa using hba⟩
      · have hab : a ≤ b := by omega
        have h' : ¬ (b :: t).Sorted (· ≤ ·) := by
          intro hs
          exact h (hs.cons hab)
        obtain ⟨i, h1, h2, hlt⟩ := ih h'
        exact ⟨i + 1, by simpa using h1, by simpa using h2, by simpa using hlt⟩

/-- An adjacent transposition on a decreasing adjacent pair lowers `τ` by one. -/
private lemma τ_swapAt_step_gt (l : List ℤ) (h : l.Nodup) (i : ℕ) (hi : i + 1 < l.length)
    (hlt : l[i+1] < l[i]) : τ (swapAt l i (i+1)) + 1 = τ l := by
  have hl : l = l.take i ++ l[i] :: l[i+1] :: l.drop (i+2) := by
    conv_lhs => rw [← List.take_append_drop i l]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi]
  have hswap : swapAt l i (i + 1) = l.take i ++ l[i+1] :: l[i] :: l.drop (i+2) :=
    swapAt_eq_take_drop l i hi
  have hτ := τ_swap_prefix (l.take i) (l[i]) (l[i+1]) (l.drop (i+2))
  rw [← hswap, ← hl] at hτ
  rw [if_neg (by omega), if_pos hlt] at hτ
  rcases τ_swapAt_step l h i hi with h' | h' <;> omega

private lemma τ_suffices_aux (n : ℕ) :
    ∀ l : List ℤ, l.Nodup → τ l ≤ n →
      ∃ idxs : List ℕ, idxs.length = τ l ∧ (∀ i ∈ idxs, i + 1 < l.length)
        ∧ (adjacentSwaps l idxs).Sorted (· ≤ ·) := by
  induction n with
  | zero =>
    intro l h hτ
    by_cases hs : l.Sorted (· ≤ ·)
    · exact ⟨[], by simp [τ_eq_zero_of_sorted l hs], by simp, hs⟩
    · obtain ⟨i, h1, h2, hlt⟩ := exists_adjacent_gt_of_not_sorted l hs
      have := τ_swapAt_step_gt l h i h2 (by simpa using hlt)
      omega
  | succ n ih =>
    intro l h hτ
    by_cases hs : l.Sorted (· ≤ ·)
    · exact ⟨[], by simp [τ_eq_zero_of_sorted l hs], by simp, hs⟩
    · obtain ⟨i, h1, h2, hlt⟩ := exists_adjacent_gt_of_not_sorted l hs
      have hstep := τ_swapAt_step_gt l h i h2 (by simpa using hlt)
      have hnd : (swapAt l i (i+1)).Nodup := nodup_swapAt l h i h2
      have hτ' : τ (swapAt l i (i+1)) ≤ n := by omega
      obtain ⟨idxs, hlen, hbound, hsorted⟩ := ih (swapAt l i (i+1)) hnd hτ'
      refine ⟨i :: idxs, by simp [hlen, hstep], ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h2
        · rw [length_swapAt] at hbound
          exact hbound j hj
      · exact hsorted

/-- 10. Theorem (sufficiency): a list of distinct integers can be sorted into
increasing order by exactly `τ l` adjacent transpositions, so together with
`tau_adjacent_transpositions` the minimum number of adjacent transpositions needed
is exactly the inversion number `τ l`. -/
theorem tau_adjacent_transpositions_suffices (l : List ℤ) (h : l.Nodup) :
    ∃ idxs : List ℕ, idxs.length = τ l ∧ (∀ i ∈ idxs, i + 1 < l.length)
      ∧ (adjacentSwaps l idxs).Sorted (· ≤ ·) :=
  τ_suffices_aux (τ l) l h le_rfl

private lemma getD_eq_getElem (c : List ℤ) {i : ℕ} (h : i < c.length) : c.getD i 0 = c.get ⟨i, h⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

private lemma prod_map_filter {α M : Type} [DecidableEq α] [CommMonoid M] (l : List α)
    (hl : l.Nodup) (p : α → Bool) (f : α → M) :
    ((l.filter p).map f).prod = ∏ a ∈ l.toFinset, if p a then f a else 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl'⟩ := hl
    have ha' : a ∉ l.toFinset := by simpa using ha
    by_cases h : p a
    · rw [List.filter_cons_of_pos h, List.map_cons, List.prod_cons, ih hl',
        List.toFinset_cons, Finset.prod_insert ha', if_pos h]
    · rw [List.filter_cons_of_neg h, ih hl', List.toFinset_cons, Finset.prod_insert ha', if_neg h]
      exact (one_mul _).symm

private lemma s_eq_prod_pairs (c : List ℤ) :
    s c = ∏ i : Fin c.length, ∏ j ∈ Finset.Ioi i, sgn (c.get j - c.get i) := by
  rw [show s c = ∏ i : Fin c.length, ∏ j ∈ Finset.Ioi i,
      sgn ((c)[(j:ℕ)]! - (c)[(i:ℕ)]!) from by
    unfold s
    rw [show (List.finRange c.length).product (List.finRange c.length)
        = (List.finRange c.length) ×ˢ (List.finRange c.length) from rfl]
    rw [prod_map_filter _ ((List.nodup_finRange _).product (List.nodup_finRange _)) _ _]
    rw [show ((List.finRange c.length) ×ˢ (List.finRange c.length)).toFinset = Finset.univ from by
      ext a
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      rw [List.mem_product]
      exact ⟨List.mem_finRange _, List.mem_finRange _⟩]
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_filter]
    rw [show (Finset.univ.filter (fun y : Fin c.length =>
          decide ((i, y).1 < (i, y).2) = true)) = Finset.Ioi i from by
      ext y
      simp [Finset.mem_Ioi, and_comm]]
    apply Finset.prod_congr rfl
    intro j _
    rfl]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  congr 2
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
      List.get_eq_getElem]
    rfl
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
      List.get_eq_getElem]
    rfl

private lemma sgn_eq_sign (x : ℤ) : sgn x = Int.sign x := by
  unfold sgn
  rcases lt_trichotomy x 0 with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), Int.sign_eq_neg_one_of_neg h]
  · subst h; rfl
  · rw [if_pos h, Int.sign_eq_one_of_pos h]

private lemma sign_prod_eq {α : Type} [DecidableEq α] (f : α → ℤ) (t : Finset α) :
    (∏ a ∈ t, Int.sign (f a)) = Int.sign (∏ a ∈ t, f a) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Int.sign_mul]

private lemma sign_prod_univ {α : Type} [Fintype α] [DecidableEq α] (f : α → ℤ) :
    (∏ a, Int.sign (f a)) = Int.sign (∏ a, f a) := by
  have h := sign_prod_eq f Finset.univ
  simpa using h

private lemma s_eq_sign_det_vandermonde (c : List ℤ) {m : ℕ} (hm : m = c.length) :
    s c = Int.sign (Matrix.det (Matrix.vandermonde (fun k : Fin m => c.getD (k:ℕ) 0))) := by
  subst hm
  rw [s_eq_prod_pairs, Matrix.det_vandermonde]
  rw [show (∏ i : Fin c.length, ∏ j ∈ Finset.Ioi i, sgn (c.get j - c.get i))
      = ∏ i : Fin c.length, ∏ j ∈ Finset.Ioi i, Int.sign (c.get j - c.get i) from
    Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => sgn_eq_sign _))]
  rw [show (∏ i : Fin c.length, ∏ j ∈ Finset.Ioi i, Int.sign (c.get j - c.get i))
      = ∏ i : Fin c.length, Int.sign (∏ j ∈ Finset.Ioi i, (c.get j - c.get i)) from
    Finset.prod_congr rfl (fun i _ => sign_prod_eq _ _)]
  rw [sign_prod_univ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  congr 2
  · rw [getD_eq_getElem _ j.isLt]
  · rw [getD_eq_getElem _ i.isLt]

private lemma get_eq_getD (l : List ℤ) (k : Fin l.length) : l.get k = l.getD (k:ℕ) 0 := by
  rw [getD_eq_getElem _ k.isLt]

private lemma getD_swapAt (l : List ℤ) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) :
    ∀ k : Fin l.length,
      (swapAt l i j).getD (k:ℕ) 0
        = if (k:ℕ) = i then l.get ⟨j, hj⟩ else if (k:ℕ) = j then l.get ⟨i, hi⟩
          else l.get k := by
  intro k
  have hk : (k:ℕ) < (swapAt l i j).length := by rw [length_swapAt]; exact k.isLt
  rw [getD_eq_getElem _ hk]
  show (swapAt l i j)[(k:ℕ)]'hk = _
  unfold swapAt
  rw [List.getElem_set]
  by_cases h : j = (k:ℕ)
  · rw [if_pos h, show ((k:ℕ)) = j from h.symm, if_neg (Ne.symm hij), if_pos rfl]
    exact getD_eq_getElem l hi
  · rw [if_neg h, List.getElem_set]
    by_cases h2 : i = (k:ℕ)
    · rw [if_pos h2, if_pos h2.symm]
      exact getD_eq_getElem l hj
    · rw [if_neg h2, if_neg (fun hh => h2 hh.symm), if_neg (fun hh => h hh.symm)]
      exact congrArg (fun x : Fin l.length => l.get x) (Fin.ext rfl)

private lemma swapper (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) (k : Fin l.length) :
    (Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩) k
      = if (k:ℕ) = i then ⟨j, hj⟩ else if (k:ℕ) = j then ⟨i, hi⟩ else k := by
  apply Fin.ext
  simp only [Equiv.swap_apply_def, Fin.val_mk]
  split_ifs <;> simp_all [Fin.ext_iff]

private lemma vandermonde_swapAt (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) :
    Matrix.vandermonde (fun k : Fin l.length => l.get k)
      = (Matrix.vandermonde (fun k : Fin l.length => (swapAt l i j).getD (k:ℕ) 0)).submatrix
        (Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩) id := by
  ext a b
  simp only [Matrix.vandermonde, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
  rw [swapper l i j hi hj hij]
  have hgd := getD_swapAt l hi hj hij
    (if (a:ℕ) = i then ⟨j, hj⟩ else if (a:ℕ) = j then ⟨i, hi⟩ else a)
  rw [hgd]
  split_ifs with h1 h2 h3 h4 <;> simp_all [Fin.ext_iff]

/-- 11. Theorem: one transposition changes the sign of a permutation:
`s (swapAt l i j) = - s l` for `i ≠ j`. -/
theorem s_swapAt_neg (l : List ℤ) (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) :
    s (swapAt l i j) = - s l := by
  have hsq : s (swapAt l i j)
      = Int.sign (Matrix.det (Matrix.vandermonde (fun k : Fin l.length => (swapAt l i j).getD (k:ℕ) 0))) :=
    s_eq_sign_det_vandermonde (swapAt l i j) (length_swapAt l i j).symm
  have hsq' : s l
      = Int.sign (Matrix.det (Matrix.vandermonde (fun k : Fin l.length => l.getD (k:ℕ) 0))) :=
    s_eq_sign_det_vandermonde l rfl
  rw [hsq, hsq']
  set σ := Equiv.swap (⟨i, hi⟩ : Fin l.length) (⟨j, hj⟩ : Fin l.length)
  set V := Matrix.vandermonde (fun k : Fin l.length => (swapAt l i j).getD (k:ℕ) 0)
  set W := Matrix.vandermonde (fun k : Fin l.length => l.getD (k:ℕ) 0)
  have hVW : W = V.submatrix σ id := by
    rw [show W = Matrix.vandermonde (fun k : Fin l.length => l.get k) from by
      ext a b
      simp only [W, Matrix.vandermonde, Matrix.of_apply]
      rw [get_eq_getD]]
    exact vandermonde_swapAt l i j hi hj hij
  have hσ : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = -1 := by
    have hne : (⟨i, hi⟩ : Fin l.length) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
    have h := Equiv.Perm.sign_swap hne
    rw [h]
    rfl
  have hW : W.det = - V.det := by
    have hdet : W.det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * V.det := by
      rw [hVW]
      exact Matrix.det_permute σ V
    rw [hdet, hσ]
    ring
  rw [hW, Int.sign_neg, neg_neg]

/-- 12. Theorem: for `n ≥ 2` and `n` distinct integers, among all their
permutations the number with sign `1` equals the number with sign `-1`. -/
private lemma sgn_neg (z : ℤ) : sgn (-z) = - sgn z := by
  have h : ∀ x, sgn x = Int.sign x := sgn_eq_sign
  rw [h, h, Int.sign_neg]

private lemma s_nil : s ([] : List ℤ) = 1 := by
  unfold s
  rfl

private lemma s_singleton (x : ℤ) : s [x] = 1 := by
  have h := s_append_singleton ([] : List ℤ) x
  rw [List.nil_append] at h
  rw [h, s_nil]
  simp

private lemma s_prepend (x : ℤ) (c : List ℤ) :
    s (x :: c) = (c.map fun y => sgn (y - x)).prod * s c := by
  induction c using List.reverseRecOn with
  | nil => rw [List.map_nil, List.prod_nil, one_mul]; exact s_singleton x
  | append_singleton d y ih =>
    have h1 : x :: (d ++ [y]) = (x :: d) ++ [y] := List.cons_append
    rw [h1, s_append_singleton, ih, s_append_singleton]
    rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_singleton,
      List.prod_singleton]
    ring

private lemma sgn_mem_one_neg_one (x : ℤ) : sgn x = 1 ∨ sgn x = -1 ∨ sgn x = 0 := by
  unfold sgn
  split_ifs <;> simp

private lemma prod_map_sgn_mem (d : List ℤ) (y : ℤ) :
    (d.map fun z => sgn (y - z)).prod = 1 ∨ (d.map fun z => sgn (y - z)).prod = -1
      ∨ (d.map fun z => sgn (y - z)).prod = 0 := by
  induction d with
  | nil => exact Or.inl rfl
  | cons a d ih =>
    rw [List.map_cons, List.prod_cons]
    rcases ih with h | h | h <;> rcases sgn_mem_one_neg_one (y - a) with hm | hm | hm <;>
      rw [h, hm] <;> simp

private lemma s_mem_one_neg_one_zero (c : List ℤ) :
    s c = 1 ∨ s c = -1 ∨ s c = 0 := by
  induction c using List.reverseRecOn with
  | nil => exact Or.inl s_nil
  | append_singleton d y ih =>
    rw [s_append_singleton]
    rcases ih with h | h | h
    · rcases prod_map_sgn_mem d y with hm | hm | hm <;> rw [h, hm] <;> simp
    · rcases prod_map_sgn_mem d y with hm | hm | hm <;> rw [h, hm] <;> simp
    · rw [h]; simp

private lemma prod_map_sgn_eq {d : List ℤ} {y : ℤ} (hy : y ∉ d) :
    (d.map fun z => sgn (y - z)).prod = 1 ∨ (d.map fun z => sgn (y - z)).prod = -1 := by
  have hmem := prod_map_sgn_mem d y
  have hne : (d.map fun z => sgn (y - z)).prod ≠ 0 := by
    intro h0
    have hmem0 : (0 : ℤ) ∈ d.map fun z => sgn (y - z) := List.prod_eq_zero_iff.mp h0
    rw [List.mem_map] at hmem0
    obtain ⟨z, hz_mem, hz0⟩ := hmem0
    have hyz : y = z := by
      rw [sgn_eq_sign] at hz0
      exact sub_eq_zero.mp (Int.sign_eq_zero_iff_zero.mp hz0)
    subst hyz
    exact hy hz_mem
  rcases hmem with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd h1 hne

private lemma s_ne_zero (c : List ℤ) (h : c.Nodup) : s c ≠ 0 := by
  induction c using List.reverseRecOn with
  | nil => rw [s_nil]; exact one_ne_zero
  | append_singleton d y ih =>
    have hd : d.Nodup := (List.nodup_append.mp h).1
    have hyd : y ∉ d := by
      have hd2 := (List.nodup_append.mp h).2.2
      intro hy
      exact hd2 hy (List.mem_singleton_self y)
    rw [s_append_singleton]
    rcases prod_map_sgn_eq hyd with h1 | h1 <;> rw [h1]
    · exact fun hz => ih hd (by omega)
    · exact fun hz => ih hd (by omega)

private lemma s_cons_cons_swap (x y : ℤ) (rest : List ℤ) :
    s (y :: x :: rest) = - s (x :: y :: rest) := by
  rw [s_prepend, s_prepend, s_prepend, s_prepend]
  simp only [List.map_cons, List.prod_cons]
  have h : sgn (x - y) = - sgn (y - x) := by
    rw [← sgn_neg (y - x)]
    congr 1
    ring
  rw [h]
  ring

private def swapFirstTwo (p : List ℤ) : List ℤ :=
  match p with
  | x :: y :: rest => y :: x :: rest
  | _ => p

private lemma swapFirstTwo_involutive : Function.Involutive swapFirstTwo := by
  intro p
  match p with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

private lemma swapFirstTwo_perm (p : List ℤ) : (swapFirstTwo p).Perm p := by
  match p with
  | [] => exact List.Perm.refl _
  | [_] => exact List.Perm.refl _
  | x :: y :: rest => exact List.Perm.swap x y rest

private lemma s_swapFirstTwo {p : List ℤ} (hp : 2 ≤ p.length) :
    s (swapFirstTwo p) = - s p := by
  match p, hp with
  | [], h => simp at h
  | [_], h => simp at h
  | x :: y :: rest, _ => exact s_cons_cons_swap x y rest

private lemma mem_permutations_swapFirstTwo {l p : List ℤ} (hp : p ∈ l.permutations) :
    swapFirstTwo p ∈ l.permutations := by
  rw [List.mem_permutations] at hp ⊢
  exact (swapFirstTwo_perm p).trans hp

private lemma nodup_of_mem_permutations {l p : List ℤ} (hnd : l.Nodup) (hp : p ∈ l.permutations) :
    p.Nodup := by
  rw [List.mem_permutations] at hp
  exact hp.symm.nodup hnd

private lemma length_of_mem_permutations {l p : List ℤ} (hp : p ∈ l.permutations) :
    p.length = l.length := by
  rw [List.mem_permutations] at hp
  exact hp.length_eq

private lemma swapFirstTwo_ne_of_mem {l p : List ℤ} (hnd : l.Nodup) (hlen : 2 ≤ l.length)
    (hp : p ∈ l.permutations) : swapFirstTwo p ≠ p := by
  have hplen : p.length = l.length := length_of_mem_permutations hp
  have h2 : 2 ≤ p.length := by omega
  have hpnd : p.Nodup := nodup_of_mem_permutations hnd hp
  rcases p with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at h2
  · simp at h2
  · show y :: x :: rest ≠ x :: y :: rest
    intro h
    have hxy : x = y := by
      have hh := congrArg (fun t => t.head?) h
      simpa using hh.symm
    exact (List.nodup_cons.mp hpnd).1 (by rw [hxy]; exact List.mem_cons_self)

private lemma sum_s_permutations_eq_zero (l : List ℤ) (hnd : l.Nodup) (hlen : 2 ≤ l.length) :
    ∑ p ∈ l.permutations.toFinset, s p = 0 := by
  refine Finset.sum_involution (fun p hp => swapFirstTwo p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [s_swapFirstTwo (by
      have := length_of_mem_permutations (List.mem_toFinset.mp hp)
      omega)]
    ring
  · intro p hp _
    exact swapFirstTwo_ne_of_mem hnd hlen (List.mem_toFinset.mp hp)
  · intro p hp
    exact List.mem_toFinset.mpr (mem_permutations_swapFirstTwo (List.mem_toFinset.mp hp))
  · intro p _
    exact swapFirstTwo_involutive p





private lemma s_mem_one_or_neg_one_of_mem {l p : List ℤ} (hnd : l.Nodup)
    (hp : p ∈ l.permutations) : s p = 1 ∨ s p = -1 := by
  have hpnd : p.Nodup := nodup_of_mem_permutations hnd hp
  rcases s_mem_one_neg_one_zero p with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h (s_ne_zero p hpnd)

private lemma count_filter_eq_sum (l : List ℤ) (hnd : l.Nodup) :
    ((l.permutations.filter (fun p => s p = 1)).length : ℤ)
      = ∑ p ∈ l.permutations.toFinset, (if s p = 1 then (1 : ℤ) else 0) := by
  have hboole : ∑ p ∈ l.permutations.toFinset, (if s p = 1 then (1 : ℤ) else 0)
      = ((l.permutations.toFinset.filter (fun p => s p = 1)).card : ℤ) := by
    rw [Finset.sum_boole]
  have h : (l.permutations.filter (fun p => s p = 1)).length
      = (l.permutations.toFinset.filter (fun p => s p = 1)).card := by
    rw [show l.permutations.toFinset.filter (fun p => s p = 1)
        = (l.permutations.filter (fun p => s p = 1)).toFinset from by
      rw [List.toFinset_filter]
      apply Finset.filter_congr
      intro x _
      simp]
    exact ((List.toFinset_card_of_nodup ((List.nodup_permutations l hnd).filter _))).symm
  rw [hboole]
  exact_mod_cast h

private lemma count_filter_neg_one_eq_sum (l : List ℤ) (hnd : l.Nodup) :
    ((l.permutations.filter (fun p => s p = -1)).length : ℤ)
      = ∑ p ∈ l.permutations.toFinset, (if s p = -1 then (1 : ℤ) else 0) := by
  have hboole : ∑ p ∈ l.permutations.toFinset, (if s p = -1 then (1 : ℤ) else 0)
      = ((l.permutations.toFinset.filter (fun p => s p = -1)).card : ℤ) := by
    rw [Finset.sum_boole]
  have h : (l.permutations.filter (fun p => s p = -1)).length
      = (l.permutations.toFinset.filter (fun p => s p = -1)).card := by
    rw [show l.permutations.toFinset.filter (fun p => s p = -1)
        = (l.permutations.filter (fun p => s p = -1)).toFinset from by
      rw [List.toFinset_filter]
      apply Finset.filter_congr
      intro x _
      simp]
    exact ((List.toFinset_card_of_nodup ((List.nodup_permutations l hnd).filter _))).symm
  rw [hboole]
  exact_mod_cast h

private lemma sum_s_eq_diff (l : List ℤ) (hnd : l.Nodup) :
    ∑ p ∈ l.permutations.toFinset, s p
      = ∑ p ∈ l.permutations.toFinset, (if s p = 1 then (1 : ℤ) else 0)
        - ∑ p ∈ l.permutations.toFinset, (if s p = -1 then (1 : ℤ) else 0) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h := s_mem_one_or_neg_one_of_mem hnd (List.mem_toFinset.mp hp)
  rcases h with h | h <;> rw [h]
  · norm_num
  · norm_num

/-- 12. Theorem: for `n ≥ 2` and `n` distinct integers, among all their
permutations the number with sign `1` equals the number with sign `-1`. -/
theorem count_signs_eq (n : ℕ) (hn : 2 ≤ n) (l : List ℤ) (hnd : l.Nodup)
    (hlen : l.length = n) :
    (l.permutations.filter (fun p => s p = 1)).length
      = (l.permutations.filter (fun p => s p = -1)).length := by
  have hsum : ∑ p ∈ l.permutations.toFinset, s p = 0 := by
    apply sum_s_permutations_eq_zero l hnd
    omega
  have hdiff := sum_s_eq_diff l hnd
  rw [hsum] at hdiff
  have hpos := count_filter_eq_sum l hnd
  have hneg := count_filter_neg_one_eq_sum l hnd
  have : ((l.permutations.filter (fun p => s p = 1)).length : ℤ)
      = ((l.permutations.filter (fun p => s p = -1)).length : ℤ) := by
    rw [hpos, hneg]
    omega
  exact_mod_cast this

/-! ## Uniqueness of the determinant -/

/-- 13. Theorem: a multilinear alternating `f` on `n × n` matrices satisfies
`f A = f 1 * det A`; if `f 1 = 1` then `f = det`. -/
theorem eq_smul_det_of_multilinear_alternating' (n : ℕ) (f : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hm : Multilinear f) (ha : Alternating f) :
    f = fun A => f 1 * det n A := by
  funext A
  set F := altOf f hm ha
  have h := AlternatingMap.eq_smul_basis_det F (e := Pi.basisFun ℤ (Fin n))
  have hv := congrFun (congrArg DFunLike.coe h) (fun j => fun i => A i j)
  simp only [AlternatingMap.smul_apply, Pi.basisFun_apply] at hv
  have hF : F (fun j => fun i => A i j) = f A := rfl
  have hFe : F (Pi.basisFun ℤ (Fin n)) = f 1 := by
    show f (fun i j => (Pi.basisFun ℤ (Fin n)) j i) = f 1
    congr 1
    ext i j
    simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
  rw [hF, hFe, det_basisFun_matrix] at hv
  exact hv

/-- 13. Theorem (normalization): in particular, if `f 1 = 1` then the multilinear
alternating `f` is the determinant itself. -/
theorem eq_det_of_multilinear_alternating (n : ℕ) (f : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hm : Multilinear f) (ha : Alternating f) (h1 : f 1 = 1) :
    f = det n := by
  rw [eq_smul_det_of_multilinear_alternating' n f hm ha, h1]
  funext A
  exact one_mul _

/-- 14. Theorem: if `f` and `h` are multilinear and alternating with
`f 1 = h 1`, then `f A = h A` for every `A`. -/
theorem eq_of_multilinear_alternating (n : ℕ) (f h : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hm : Multilinear f) (ha : Alternating f)
    (hm' : Multilinear h) (ha' : Alternating h) (hi : f 1 = h 1) :
    f = h := by
  rw [eq_smul_det_of_multilinear_alternating' n f hm ha,
    eq_smul_det_of_multilinear_alternating' n h hm' ha', hi]

/-! ## Laplace and Binet--Cauchy -/

/-! ### Cauchy--Binet: auxiliary lemmas -/

set_option maxHeartbeats 800000 in
/-- Cauchy--Binet over permutations for square matrices: `det (Q * P)` is the sum over
injective selections `r` of rows of `P` (columns of `Q`) of the corresponding minor product. -/
private lemma cauchy_binet_square {k n : ℕ} (Q : Matrix (Fin k) (Fin n) ℤ)
    (P : Matrix (Fin n) (Fin k) ℤ) :
    det k (Q * P) = ∑ r : {r : Fin k → Fin n // Function.Injective r},
      (∏ i, P (r.1 i) i) * det k (Q.submatrix id r.1) := by
  have hdet : det k (Q * P) = ∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) * ∏ i, (Q * P) (σ i) i := by
    rw [show det k (Q * P) = (Q * P).det from det_eq_mathlib k _, Matrix.det_apply']
    rfl
  rw [hdet]
  have hstep1 : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) * ∏ i, (Q * P) (σ i) i)
      = ∑ f : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : ℤ) * ∏ i, Q (σ i) (f i) * P (f i) i := by
    simp_rw [show ∀ σ : Equiv.Perm (Fin k),
        (∏ i, (Q * P) (σ i) i) = ∏ i, ∑ j, Q (σ i) j * P j i from fun σ => by
      apply Finset.prod_congr rfl
      intro i _
      rw [Matrix.mul_apply]]
    simp_rw [Fintype.prod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hstep1]
  have hzero : ∀ f : Fin k → Fin n, ¬ Function.Injective f →
      (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, Q (σ i) (f i) * P (f i) i) = 0 := by
    intro f hf
    have hsplit : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
          ∏ i, Q (σ i) (f i) * P (f i) i) =
        (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
          ∏ i, Q (σ i) (f i)) * ∏ i, P (f i) i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro σ _
      rw [Finset.prod_mul_distrib]
      ring
    rw [hsplit]
    have hQ : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, Q (σ i) (f i)) = Matrix.det (fun a b => Q a (f b) : Matrix (Fin k) (Fin k) ℤ) := by
      rw [Matrix.det_apply']
      rfl
    obtain ⟨a, b, hne, hab⟩ : ∃ a b : Fin k, a ≠ b ∧ f a = f b := by
      rw [Function.Injective] at hf
      push_neg at hf
      obtain ⟨a, b, hab, hne⟩ := hf
      exact ⟨a, b, hne, hab⟩
    rw [hQ, Matrix.det_zero_of_column_eq hne (fun x => congrArg (fun y => Q x y) hab), zero_mul]
  have hfilter : (∑ f : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, Q (σ i) (f i) * P (f i) i)
      = ∑ r : {r : Fin k → Fin n // Function.Injective r},
          ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
            ∏ i, Q (σ i) (r.1 i) * P (r.1 i) i := by
    rw [show (∑ f : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
          ∏ i, Q (σ i) (f i) * P (f i) i) =
        ∑ f : Fin k → Fin n, if Function.Injective f then
          ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
            ∏ i, Q (σ i) (f i) * P (f i) i else 0 from by
      refine Finset.sum_congr rfl ?_
      intro f _
      by_cases hf : Function.Injective f
      · simp [hf]
      · simp [hf, hzero f hf]]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (s := Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f))
      (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun f => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
            ∏ i, Q (σ i) (f i) * P (f i) i)
  rw [hfilter]
  refine Finset.sum_congr rfl ?_
  intro r _
  have hgroup : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, Q (σ i) (r.1 i) * P (r.1 i) i) =
      (∏ i, P (r.1 i) i) * (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, Q (σ i) (r.1 i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [Finset.prod_mul_distrib]
    ring
  rw [hgroup]
  have hQ : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
      ∏ i, Q (σ i) (r.1 i)) = det k (Q.submatrix id r.1) := by
    rw [show det k (Q.submatrix id r.1) = (Q.submatrix id r.1).det from det_eq_mathlib k _,
      Matrix.det_apply']
    rfl
  rw [hQ]

private lemma image_perm_orderEmbOfFin {m n : ℕ} (J : Finset (Fin m)) (hJ : J.card = n)
    (σ : Equiv.Perm (Fin n)) :
    Finset.univ.image (fun p => J.orderEmbOfFin hJ (σ p)) = J := by
  rw [show (fun p => J.orderEmbOfFin hJ (σ p)) = (J.orderEmbOfFin hJ : Fin n → Fin m) ∘ σ from rfl]
  rw [← Finset.image_image]
  rw [show Finset.univ.image σ = (Finset.univ : Finset (Fin n)) from by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨σ.symm x, by simp⟩⟩]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    exact Finset.orderEmbOfFin_mem J hJ p
  · intro hx
    exact ⟨(J.orderIsoOfFin hJ).symm ⟨x, hx⟩, by
      show ((J.orderIsoOfFin hJ) ((J.orderIsoOfFin hJ).symm ⟨x, hx⟩) : Fin m) = x
      rw [OrderIso.apply_symm_apply]⟩

/-- Regrouping a sum over injective selections by their image: every injective
`r : Fin k → Fin s` is a permutation of the increasing enumeration of its image. -/
private lemma sum_inj_eq_sum_perm {k n : ℕ} (F : (Fin k → Fin n) → ℤ) :
    ∑ r : {r : Fin k → Fin n // Function.Injective r}, F r.1
      = ∑ J : {J : Finset (Fin n) // J.card = k},
          ∑ σ : Equiv.Perm (Fin k), F (fun i => J.1.orderEmbOfFin J.2 (σ i)) := by
  classical
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun r : {r : Fin k → Fin n // Function.Injective r} =>
    (⟨Finset.univ.image r.1, by
      rw [Finset.card_image_of_injective _ r.2, Finset.card_univ, Fintype.card_fin]⟩ :
        {J : Finset (Fin n) // J.card = k})) (f := fun r => F r.1)]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  have hstep : ∀ J : {J : Finset (Fin n) // J.card = k},
      (∑ σ : Equiv.Perm (Fin k), F (fun p => J.1.orderEmbOfFin J.2 (σ p)))
        = ∑ r ∈ (Finset.univ.filter (fun r : {r : Fin k → Fin n // Function.Injective r} =>
            (⟨Finset.univ.image r.1, by
              rw [Finset.card_image_of_injective _ r.2, Finset.card_univ, Fintype.card_fin]⟩ :
                {J : Finset (Fin n) // J.card = k}) = J)), F r.1 := by
    intro J
    refine Finset.sum_bij
      (fun (σ : Equiv.Perm (Fin k)) _ =>
        (⟨fun p => J.1.orderEmbOfFin J.2 (σ p),
          (J.1.orderEmbOfFin J.2).injective.comp σ.injective⟩ :
            {r : Fin k → Fin n // Function.Injective r}))
      ?_ ?_ ?_ ?_
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Subtype.ext
      exact image_perm_orderEmbOfFin J.1 J.2 σ
    · intro σ _ τ _ h
      apply Equiv.ext
      intro p
      exact (J.1.orderEmbOfFin J.2).injective (congrFun (congrArg Subtype.val h) p)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hr' : ∀ p, r.1 p ∈ J.1 := by
        intro p
        rw [← congrArg Subtype.val hr]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
      let e : Fin k ≃ J.1 := Equiv.ofBijective (fun p => (⟨r.1 p, hr' p⟩ : J.1))
        ⟨fun p q h => r.2 (Subtype.ext_iff.mp h),
         fun x => by
           obtain ⟨x, hx⟩ := x
           rw [show J.1 = Finset.univ.image r.1 from (congrArg Subtype.val hr).symm] at hx
           obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
           exact ⟨p, rfl⟩⟩
      refine ⟨e.trans (J.1.orderIsoOfFin J.2).symm.toEquiv, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      funext p
      show (J.1.orderEmbOfFin J.2) ((e.trans (J.1.orderIsoOfFin J.2).symm.toEquiv) p) = r.1 p
      rw [show (J.1.orderEmbOfFin J.2) = (fun i => ((J.1.orderIsoOfFin J.2) i : Fin n)) from rfl]
      show ((J.1.orderIsoOfFin J.2) ((J.1.orderIsoOfFin J.2).symm (e p)) : Fin n) = r.1 p
      rw [OrderIso.apply_symm_apply]
      rfl
    · intro σ _
      rfl
  rw [hstep J]

/-- Cauchy--Binet for square matrices, with the sum indexed by the increasing
enumeration of `k`-element subsets. -/
private lemma square_formula {k s : ℕ} (Q : Matrix (Fin k) (Fin s) ℤ)
    (P : Matrix (Fin s) (Fin k) ℤ) :
    det k (Q * P) = ∑ J : {J : Finset (Fin s) // J.card = k},
      det k (P.submatrix (J.1.orderEmbOfFin J.2) id) *
        det k (Q.submatrix id (J.1.orderEmbOfFin J.2)) := by
  rw [cauchy_binet_square Q P,
    sum_inj_eq_sum_perm (fun r => (∏ i, P (r i) i) * det k (Q.submatrix id r))]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  have hdetQ : ∀ σ : Equiv.Perm (Fin k),
      det k (Q.submatrix id (fun i => J.1.orderEmbOfFin J.2 (σ i)))
        = (Equiv.Perm.sign σ : ℤ) * det k (Q.submatrix id (J.1.orderEmbOfFin J.2)) := by
    intro σ
    have hsub : (Q.submatrix id (fun i => J.1.orderEmbOfFin J.2 (σ i)))
        = (Q.submatrix id (J.1.orderEmbOfFin J.2)).submatrix id σ := by
      ext a b
      rfl
    rw [hsub, show det k ((Q.submatrix id (J.1.orderEmbOfFin J.2)).submatrix id σ)
        = ((Q.submatrix id (J.1.orderEmbOfFin J.2)).submatrix id σ).det from det_eq_mathlib k _,
      Matrix.det_permute']
    rw [show det k (Q.submatrix id (J.1.orderEmbOfFin J.2))
        = (Q.submatrix id (J.1.orderEmbOfFin J.2)).det from det_eq_mathlib k _]
    push_cast
    rfl
  have hdetP : (∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℤ) * ∏ i, P (J.1.orderEmbOfFin J.2 (σ i)) i)
      = det k (P.submatrix (J.1.orderEmbOfFin J.2) id) := by
    rw [show det k (P.submatrix (J.1.orderEmbOfFin J.2) id)
        = (P.submatrix (J.1.orderEmbOfFin J.2) id).det from det_eq_mathlib k _, Matrix.det_apply']
    rfl
  rw [← hdetP, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [hdetQ σ]
  ring

/-- A `k × k` product with inner dimension `s < k` has zero determinant. -/
private lemma det_mul_eq_zero_of_card_lt {k s : ℕ} (h : s < k)
    (X : Matrix (Fin k) (Fin s) ℤ) (Y : Matrix (Fin s) (Fin k) ℤ) :
    det k (X * Y) = 0 := by
  rw [cauchy_binet_square X Y]
  haveI : IsEmpty {r : Fin k → Fin s // Function.Injective r} :=
    ⟨fun r => absurd (Fintype.card_le_of_injective r.1 r.2) (by simp; omega)⟩
  exact Finset.sum_eq_zero (fun r _ => isEmptyElim r)

/-- Cauchy--Binet for minors of a product `B * A` where `A : s × n` and `B : m × s`. -/
private lemma binet_minors_formula (s m n k : ℕ) (A : Matrix (Fin s) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin s) ℤ) (i : Fin k → Fin m) (l : Fin k → Fin n) :
    det k (submatrixSel k k (B * A) i l)
      = ∑ J : {J : Finset (Fin s) // J.card = k},
        det k (submatrixSel k k B i (J.1.orderEmbOfFin J.2)) *
          det k (submatrixSel k k A (J.1.orderEmbOfFin J.2) l) := by
  have h := square_formula (B.submatrix i id) (A.submatrix id l)
  have hL : submatrixSel k k (B * A) i l
      = (B.submatrix i id) * (A.submatrix id l) := rfl
  rw [hL, h]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  have e1 : submatrixSel k k A (J.1.orderEmbOfFin J.2) l
      = (A.submatrix id l).submatrix (J.1.orderEmbOfFin J.2) id := rfl
  have e2 : submatrixSel k k B i (J.1.orderEmbOfFin J.2)
      = (B.submatrix i id).submatrix id (J.1.orderEmbOfFin J.2) := rfl
  rw [e1, e2, mul_comm]


/-- 15. Theorem (Laplace): expansion along chosen columns `j₁ < ⋯ < jₖ`. -/
theorem laplace_selected_columns (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (j : Finset (Fin n)) (hj : j.card = k) :
    det n A = ∑ I : {I : Finset (Fin n) // I.card = k},
      det k (submatrixSel k k A (I.1.orderEmbOfFin I.2) (j.orderEmbOfFin hj)) *
        (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + j.sum (fun i => (i : ℕ))) *
        det (n - k) ((submatrixDel A I.1 j).submatrix (finCongr (by rw [I.2]))
          (finCongr (by rw [hj]))) := by
  exact laplace n hn k hk hkn A j hj

/-- 16. Theorem (Binet--Cauchy): for `A : m × n` and `B : n × m`, if `n > m` then
`det (B A) = 0`; if `n ≤ m`, `det (B A)` is the sum over `j₁ < ⋯ < jₙ` of
`det(B{1…n}{j₁…jₙ}) det(A{j₁…jₙ}{1…n})`; in particular `det(BA) = det B det A`
when `n = m`. -/
theorem binet_cauchy (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin m) ℤ) :
    (m < n → det n (B * A) = 0) ∧
    (n ≤ m → det n (B * A)
      = ∑ J : {J : Finset (Fin m) // J.card = n},
        det n (submatrixSel n n B (fun i => i) (J.1.orderEmbOfFin J.2)) *
          det n (submatrixSel n n A (J.1.orderEmbOfFin J.2) (fun i => i))) := by
  constructor
  · intro hmn
    exact det_mul_eq_zero_of_card_lt hmn B A
  · intro hnm
    have h := square_formula B A
    refine h.trans (Finset.sum_congr rfl (fun J _ => ?_))
    show det n (A.submatrix (J.1.orderEmbOfFin J.2) id) *
        det n (B.submatrix id (J.1.orderEmbOfFin J.2)) =
      det n (B.submatrix id (J.1.orderEmbOfFin J.2)) *
        det n (A.submatrix (J.1.orderEmbOfFin J.2) id)
    rw [mul_comm]

/-- 17. Theorem: Cauchy--Binet for minors: for `A : s × n`, `B : m × s`,
`k ≤ min m n`, `det((BA){i₁…iₖ}{ℓ₁…ℓₖ}) = 0` if `k > s`, else the sum over
`j₁ < ⋯ < jₖ ≤ s` of `det(B{i₁…iₖ}{j₁…jₖ}) det(A{j₁…jₖ}{ℓ₁…ℓₖ})`. -/
theorem binet_cauchy_minors (s m n k : ℕ) (A : Matrix (Fin s) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin s) ℤ) (i : Fin k → Fin m) (l : Fin k → Fin n)
    (hi : Function.Injective i) (hl : Function.Injective l) :
    (s < k → det k (submatrixSel k k (B * A) i l) = 0) ∧
    (k ≤ s → det k (submatrixSel k k (B * A) i l)
      = ∑ J : {J : Finset (Fin s) // J.card = k},
        det k (submatrixSel k k B i (J.1.orderEmbOfFin J.2)) *
          det k (submatrixSel k k A (J.1.orderEmbOfFin J.2) l)) := by
  refine ⟨?_, ?_⟩
  · intro hsk
    have hL : submatrixSel k k (B * A) i l = (B.submatrix i id) * (A.submatrix id l) := rfl
    rw [hL]
    exact det_mul_eq_zero_of_card_lt hsk (B.submatrix i id) (A.submatrix id l)
  · intro hks
    exact binet_minors_formula s m n k A B i l

/-- 18. Theorem: the same Cauchy--Binet identity for minors, stated for
`n × n` matrices `A`, `B` and `k ≤ n`. -/
theorem binet_cauchy_minors_square (n k : ℕ) (hk : k ≤ n) (A B : Matrix (Fin n) (Fin n) ℤ)
    (i l : Fin k → Fin n) (hi : Function.Injective i) (hl : Function.Injective l) :
    det k (submatrixSel k k (B * A) i l)
      = ∑ J : {J : Finset (Fin n) // J.card = k},
        det k (submatrixSel k k B i (J.1.orderEmbOfFin J.2)) *
          det k (submatrixSel k k A (J.1.orderEmbOfFin J.2) l) := by
  exact binet_minors_formula n n n k A B i l

/-- The complement of a `k`-element set has `n - k` elements. -/
theorem comp_card {n k : ℕ} (_hk : k ≤ n) {is : Finset (Fin n)} (hi : is.card = k) :
    (isᶜ).card = n - k := by
  rw [Finset.card_compl]
  simp only [Fintype.card_fin]
  omega

/-- The complement of an `(n - k)`-element set has `k` elements. -/
theorem card_of_compl {n k : ℕ} (_hk : k ≤ n) {is : Finset (Fin n)} (hi : is.card = n - k) :
    (isᶜ).card = k := by
  rw [Finset.card_compl]
  simp only [Fintype.card_fin]
  omega

/-- The increasing enumeration of a set agrees with that of its double complement. -/
private lemma orderEmbOfFin_compl_compl {n k : ℕ} (j : Finset (Fin n)) (h1 : (jᶜᶜ).card = k)
    (h2 : j.card = k) :
    (jᶜᶜ).orderEmbOfFin h1 = j.orderEmbOfFin h2 := by
  congr 2
  exact compl_compl j

theorem binet_cauchy_complementary_minors (n k : ℕ) (hk : k ≤ n)
    (A B : Matrix (Fin n) (Fin n) ℤ) (i l : Finset (Fin n)) (hi : i.card = k)
    (hl : l.card = k) :
    det (n - k) ((B * A).submatrix (iᶜ.orderEmbOfFin (comp_card hk hi))
        (lᶜ.orderEmbOfFin (comp_card hk hl)))
      = ∑ J : {J : Finset (Fin n) // J.card = k},
        det (n - k) (B.submatrix (iᶜ.orderEmbOfFin (comp_card hk hi))
          (J.1ᶜ.orderEmbOfFin (comp_card hk J.2))) *
        det (n - k) (A.submatrix (J.1ᶜ.orderEmbOfFin (comp_card hk J.2))
          (lᶜ.orderEmbOfFin (comp_card hk hl))) := by
  have h := binet_cauchy_minors_square n (n - k) (Nat.sub_le n k) A B
    (iᶜ.orderEmbOfFin (comp_card hk hi)) (lᶜ.orderEmbOfFin (comp_card hk hl))
    (iᶜ.orderEmbOfFin (comp_card hk hi)).injective
    (lᶜ.orderEmbOfFin (comp_card hk hl)).injective
  have hL : submatrixSel (n - k) (n - k) (B * A) (iᶜ.orderEmbOfFin (comp_card hk hi))
        (lᶜ.orderEmbOfFin (comp_card hk hl))
      = (B * A).submatrix (iᶜ.orderEmbOfFin (comp_card hk hi))
        (lᶜ.orderEmbOfFin (comp_card hk hl)) := rfl
  rw [← hL, h]
  let e : {K : Finset (Fin n) // K.card = n - k} ≃ {J : Finset (Fin n) // J.card = k} :=
    { toFun := fun K => ⟨K.1ᶜ, card_of_compl hk K.2⟩
      invFun := fun J => ⟨J.1ᶜ, comp_card hk J.2⟩
      left_inv := fun K => by
        apply Subtype.ext
        exact compl_compl K.1
      right_inv := fun J => by
        apply Subtype.ext
        exact compl_compl J.1 }
  refine Fintype.sum_equiv e _ _ (fun K => ?_)
  show det (n - k) (submatrixSel (n - k) (n - k) B (iᶜ.orderEmbOfFin (comp_card hk hi))
          (K.1.orderEmbOfFin K.2)) *
      det (n - k) (submatrixSel (n - k) (n - k) A (K.1.orderEmbOfFin K.2)
          (lᶜ.orderEmbOfFin (comp_card hk hl)))
    = det (n - k) (B.submatrix (iᶜ.orderEmbOfFin (comp_card hk hi))
          (((e K).1)ᶜ.orderEmbOfFin (comp_card hk (e K).2))) *
      det (n - k) (A.submatrix (((e K).1)ᶜ.orderEmbOfFin (comp_card hk (e K).2))
          (lᶜ.orderEmbOfFin (comp_card hk hl)))
  have hK : ((e K).1)ᶜ.orderEmbOfFin (comp_card hk (e K).2) = K.1.orderEmbOfFin K.2 := by
    apply orderEmbOfFin_compl_compl
  rw [hK]
  rfl


/-- 20. Example: `P(n) : det(BA) = det(B) det(A)` for all `n × n` matrices.
The `n = 2` case is proved directly; the general case follows from the
Binet--Cauchy identity above, whose sum has the single non-zero term `J = univ`. -/
theorem det_mul_det_by_induction_two (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    det 2 (B * A) = det 2 B * det 2 A := by
  rw [show det 2 (B * A) = (B * A).det from det_eq_mathlib 2 _,
    show det 2 B = B.det from det_eq_mathlib 2 _,
    show det 2 A = A.det from det_eq_mathlib 2 _]
  rw [Matrix.det_mul]

/-- 20. Example (general form): `det(BA) = det(B) det(A)` for `n × n` matrices,
for every `n`. -/
theorem det_mul_det_of_binet_cauchy (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    det n (B * A) = det n B * det n A := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hmain := (binet_cauchy n n A B).2 (le_refl n)
  rw [Finset.sum_eq_single (⟨Finset.univ, hcard⟩ : {J : Finset (Fin n) // J.card = n})] at hmain
  · rw [hmain]
    have hid : ∀ i, (Finset.univ.orderEmbOfFin hcard) i = i := fun i =>
      (congrFun (Finset.orderEmbOfFin_unique _ (fun x => Finset.mem_univ x)
        (fun a b hab => hab)) i).symm
    have hB : submatrixSel n n B (fun i => i) ⇑(Finset.univ.orderEmbOfFin hcard) = B := by
      ext a b
      simp only [submatrixSel]
      rw [hid b]
    have hA : submatrixSel n n A ⇑(Finset.univ.orderEmbOfFin hcard) (fun i => i) = A := by
      ext a b
      simp only [submatrixSel]
      rw [hid a]
    rw [hB, hA]
  · intro b _ hb
    exfalso
    apply hb
    apply Subtype.ext
    have hcardb : b.1.card = Fintype.card (Fin n) := by rw [b.2]; simp
    rw [Finset.eq_univ_of_card b.1 hcardb]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Det
