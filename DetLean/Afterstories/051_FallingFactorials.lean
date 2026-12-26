import Mathlib

/-!
# Falling factorials and binomial coefficients

Matrix power laws, the falling factorial, binomial coefficients, Newton series and
finite differences, with the combinatorial identities attached to them.
-/

namespace Det

open Matrix Polynomial

/-! ## Matrix operations and powers -/

/-- 1. Theorem: the laws of matrix operations for rectangular matrices. -/
theorem matrix_laws_rect {R : Type*} [CommRing R] (a b c d : ℕ)
    (A B C : Matrix (Fin a) (Fin b) R) (D E : Matrix (Fin b) (Fin c) R)
    (F : Matrix (Fin c) (Fin d) R) (k l : R) :
    A + B = B + A ∧ (A + B) + C = A + (B + C) ∧
    (0 + A = A ∧ A + 0 = A) ∧
    ((-A) + A = 0 ∧ A + (-A) = 0) ∧
    (1 : R) • A = A ∧
    k • (l • A) = (k * l) • A ∧
    (k + l) • A = k • A + l • A ∧
    k • (A + B) = k • A + k • B ∧
    (A * D) * F = A * (D * F) ∧
    (A + B) * D = A * D + B * D ∧
    A * (D + E) = A * D + A * E ∧
    ((k • A) * D = k • (A * D) ∧ (k • A) * D = A * (k • D)) ∧
    ((1 : Matrix (Fin a) (Fin a) R) * A = A ∧ A * (1 : Matrix (Fin b) (Fin b) R) = A) := by
  simp [add_comm, add_left_comm, add_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_smul]

/-- 2. Theorem: the same laws for square matrices of order `s`. -/
theorem matrix_laws_square {R : Type*} [CommRing R] (s : ℕ)
    (A B C : Matrix (Fin s) (Fin s) R) (k l : R) :
    A + B = B + A ∧ (A + B) + C = A + (B + C) ∧
    (0 + A = A ∧ A + 0 = A) ∧
    ((-A) + A = 0 ∧ A + (-A) = 0) ∧
    (1 : R) • A = A ∧
    k • (l • A) = (k * l) • A ∧
    (k + l) • A = k • A + l • A ∧
    k • (A + B) = k • A + k • B ∧
    (A * B) * C = A * (B * C) ∧
    (A + B) * C = A * C + B * C ∧
    A * (B + C) = A * B + A * C ∧
    ((k • A) * B = k • (A * B) ∧ (k • A) * B = A * (k • B)) ∧
    ((1 : Matrix (Fin s) (Fin s) R) * A = A ∧ A * (1 : Matrix (Fin s) (Fin s) R) = A) := by
  simp [add_comm, add_left_comm, add_assoc, Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_smul]

/-- 3. Theorem: consequences for square matrices: cancellation, double negation,
`A + C = B ↔ C = B - A`, sign and zero rules. -/
theorem matrix_consequences {R : Type*} [CommRing R] (s : ℕ)
    (A B C : Matrix (Fin s) (Fin s) R) :
    ((A + B = A + C → B = C) ∧ (B + A = C + A → B = C)) ∧
    (-(-A) = A) ∧
    (A + C = B ↔ C = B - A) ∧
    (-(A + B) = -A - B ∧ -(A - B) = -A + B) ∧
    ((A - B) * C = A * C - B * C) ∧
    (A * (B - C) = A * B - A * C) ∧
    (0 * A = 0 ∧ A * 0 = 0) ∧
    ((-A) * B = -(A * B) ∧ (-A) * B = A * (-B)) ∧
    ((-A) * (-B) = A * B) := by
  refine ⟨⟨add_left_cancel, add_right_cancel⟩, neg_neg A, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; rw [eq_sub_iff_add_eq]; rw [add_comm]; exact h
    · intro h; rw [h]; abel
  · constructor <;> simp [sub_eq_add_neg, neg_add, add_comm]
  · simp only [Matrix.sub_mul]
  · simp only [Matrix.mul_sub]
  · simp [Matrix.zero_mul, Matrix.mul_zero]
  · constructor <;> simp [Matrix.neg_mul, Matrix.mul_neg]
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- 4. Definition: the `m`-th power of a square matrix, for `m : ℕ`, by `A ^ 0 = 1` and
`A ^ (m + 1) = A ^ m * A`. -/
noncomputable def matPowFalling {R : Type*} [Semiring R] {s : ℕ} (A : Matrix (Fin s) (Fin s) R) :
    ℕ → Matrix (Fin s) (Fin s) R
  | 0 => 1
  | k + 1 => matPowFalling A k * A

/-- 5. Example: every power of the identity matrix is the identity. -/
theorem matPow_one {R : Type*} [Semiring R] (s m : ℕ) :
    matPowFalling (1 : Matrix (Fin s) (Fin s) R) m = 1 := by
  induction m with
  | zero => rfl
  | succ k ih => show matPowFalling (1 : Matrix (Fin s) (Fin s) R) k * 1 = 1; rw [ih, mul_one]

/-- 6. Theorem: exponent laws `A ^ (l + m) = A ^ l * A ^ m` and `(A ^ l) ^ m = A ^ (l * m)`. -/
theorem matPow_add_mul {R : Type*} [Semiring R] (s : ℕ) (A : Matrix (Fin s) (Fin s) R)
    (l m : ℕ) :
    matPowFalling A (l + m) = matPowFalling A l * matPowFalling A m ∧
    matPowFalling (matPowFalling A l) m = matPowFalling A (l * m) := by
  have h1 : ∀ a b : ℕ, matPowFalling A (a + b) = matPowFalling A a * matPowFalling A b := by
    intro a b
    induction b with
    | zero => rw [Nat.add_zero]; exact (mul_one _).symm
    | succ k ih =>
      rw [Nat.add_succ]
      show matPowFalling A (a + k) * A = matPowFalling A a * (matPowFalling A k * A)
      rw [ih, mul_assoc]
  constructor
  · exact h1 l m
  · induction m with
    | zero => rfl
    | succ k ih =>
      show matPowFalling (matPowFalling A l) k * matPowFalling A l = matPowFalling A (l * (k + 1))
      rw [ih, Nat.mul_succ, ← h1]

/-- 7. Example: for two non-commuting `2 × 2` matrices and `m = 2`, `(AB)^2 ≠ A^2 B^2`. -/
theorem matPow_mul_ne :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
    A * B = !![2, 1; 1, 1] ∧ matPowFalling A 2 = !![1, 2; 0, 1] ∧
    matPowFalling B 2 = !![1, 0; 2, 1] ∧ matPowFalling (A * B) 2 = !![5, 3; 3, 2] ∧
    matPowFalling A 2 * matPowFalling B 2 = !![5, 2; 2, 1] ∧
    matPowFalling (A * B) 2 ≠ matPowFalling A 2 * matPowFalling B 2 := by
  decide

private theorem matPow_eq_pow {R : Type*} [Semiring R] {s : ℕ} (A : Matrix (Fin s) (Fin s) R)
    (n : ℕ) : matPowFalling A n = A ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ]; exact congrArg (· * A) ih
/-- 8. Theorem: if `A B = B A`, then `(A B) ^ m = A ^ m * B ^ m`. -/
theorem matPow_mul_of_commute {R : Type*} [Semiring R] (s : ℕ)
    (A B : Matrix (Fin s) (Fin s) R) (m : ℕ) (h : A * B = B * A) :
    matPowFalling (A * B) m = matPowFalling A m * matPowFalling B m := by
  rw [matPow_eq_pow, matPow_eq_pow, matPow_eq_pow]
  exact (show Commute A B from h).mul_pow m


/-- 9. Theorem: if `m` matrices pairwise commute, every product in any order equals the
product in the original order. -/
theorem prod_perm_of_pairwise_commute {R : Type*} [Semiring R] (s m : ℕ)
    (A : Fin m → Matrix (Fin s) (Fin s) R)
    (h : ∀ i j : Fin m, i ≠ j → A i * A j = A j * A i) (σ : Equiv.Perm (Fin m)) :
    (List.ofFn (fun i : Fin m => A (σ i))).prod = (List.ofFn (fun i : Fin m => A i)).prod := by
  apply List.Perm.prod_eq'
  · exact σ.ofFn_comp_perm A
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact h (σ i) (σ j) (fun h' => hij.ne (σ.injective h'))

/-! ## Falling factorials -/

/-- 10. Definition: the falling factorial `fa x n h`, equal to `1` for `n = 0`,
`fa x (n-1) h * (x - (n-1) h)` for `n ≥ 1`, and `0` for `n < 0`. -/
noncomputable def fa {A : Type*} [Ring A] (x : A) (n : ℤ) (h : A) : A :=
  if 0 ≤ n then
    Nat.rec (motive := fun _ => A) 1 (fun k ih => ih * (x - (k : A) * h)) n.toNat
  else 0

private lemma fa_eq_prod {A : Type*} [CommRing A] (x h : A) (n : ℕ) :
    fa x (n : ℤ) h = ∏ k ∈ Finset.range n, (x - (k : A) * h) := by
  rw [fa, if_pos (by positivity), Int.toNat_natCast]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]


private lemma fa_succ_rec {A : Type*} [CommRing A] (x h : A) (k : ℕ) :
    fa x ((k : ℤ) + 1) h = fa x (k : ℤ) h * (x - (k : A) * h) := by
  rw [show ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
  rw [fa_eq_prod, fa_eq_prod, Finset.prod_range_succ]

private lemma fa_self_eq_factorial (k : ℕ) :
    fa ((k : ℚ)) (k : ℤ) 1 = (k.factorial : ℚ) := by
  rw [fa_eq_prod]
  simp only [mul_one]
  have h1 : (∏ j ∈ Finset.range k, ((k : ℚ) - (j : ℚ))) = ∏ j ∈ Finset.range k, ((j : ℚ) + 1) := by
    rw [← Finset.prod_range_reflect (fun j : ℕ => ((j : ℚ) + 1)) k]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j < k := Finset.mem_range.mp hj
    have hcast : (k : ℚ) - (j : ℚ) = ((k - (j + 1) : ℕ) : ℚ) + 1 := by
      rw [Nat.cast_sub (show j + 1 ≤ k by omega), Nat.cast_add, Nat.cast_one]
      ring
    rw [show k - 1 - j = k - (j + 1) by omega, hcast]
  rw [h1]
  have h2 : (∏ j ∈ Finset.range k, ((j : ℚ) + 1)) = ((∏ j ∈ Finset.range k, (j + 1)) : ℕ) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  rw [h2, Finset.prod_range_add_one_eq_factorial, Nat.cast_factorial]


private lemma fa_nat_eq_descFactorial (a k : ℕ) :
    fa (a : ℚ) (k : ℤ) 1 = ((a.descFactorial k : ℕ) : ℚ) := by
  by_cases h : k ≤ a
  · rw [fa, if_pos (by positivity), Int.toNat_natCast]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, ← ih (by omega), Nat.cast_sub (by omega : k ≤ a)]
      simp [mul_comm]
  · rw [fa_eq_prod, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
    exact Finset.prod_eq_zero (i := a) (Finset.mem_range.mpr (by omega)) (by simp)

private lemma fa_self_eq_factorial' (k : ℕ) : fa (k : ℚ) (k : ℤ) 1 = (k.factorial : ℚ) := by
  rw [fa_nat_eq_descFactorial, Nat.descFactorial_self]

/-- 11. Example: for a nonnegative integer `n`, `fa n n 1 = n!`, and `n! = n * (n-1)!`
for positive `n`. -/
theorem fa_self_factorial (n : ℕ) :
    fa (n : ℚ) (n : ℤ) 1 = (n.factorial : ℚ) ∧
    (1 ≤ n → (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ)) := by
  have hrec : ∀ (a : ℚ) (k : ℕ), Nat.rec (motive := fun _ => ℚ) 1
      (fun k ih => ih * (a - (k : ℚ) * 1)) k = ∏ j ∈ Finset.range k, (a - (j : ℚ)) := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      have hs : Nat.rec (motive := fun _ => ℚ) 1 (fun k ih => ih * (a - (k : ℚ) * 1)) (k + 1)
          = Nat.rec (motive := fun _ => ℚ) 1 (fun k ih => ih * (a - (k : ℚ) * 1)) k
            * (a - (k : ℚ)) := by simp
      rw [hs, ih]
  constructor
  · rw [fa, if_pos (by exact_mod_cast Nat.zero_le n)]
    rw [Int.toNat_natCast, hrec]
    have h1 : (∏ j ∈ Finset.range n, ((n : ℚ) - (j : ℚ))) = ∏ j ∈ Finset.range n, ((j : ℚ) + 1) := by
      rw [← Finset.prod_range_reflect (fun j : ℕ => ((j : ℚ) + 1)) n]
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      have hcast : (n : ℚ) - (j : ℚ) = ((n - (j + 1) : ℕ) : ℚ) + 1 := by
        rw [Nat.cast_sub (show j + 1 ≤ n by omega), Nat.cast_add, Nat.cast_one]
        ring
      rw [show n - 1 - j = n - (j + 1) by omega]
      exact hcast
    have h2 : (∏ j ∈ Finset.range n, ((j : ℚ) + 1))
        = ((∏ j ∈ Finset.range n, (j + 1) : ℕ) : ℚ) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      ring
    rw [h1, h2, Finset.prod_range_add_one_eq_factorial, Nat.cast_factorial]
  · intro hn
    rw [← Nat.succ_pred_eq_of_pos hn] at *
    rw [Nat.factorial_succ]
    push_cast
    rfl

/-- 12. Theorem: if `x`, `y`, `h` commute pairwise, then `(x - i h)(y - j h) = (y - j h)(x - i h)`
for integers `i`, `j`. -/
theorem fa_sub_mul_comm {R : Type*} [CommRing R] (s : ℕ)
    (x y h : Matrix (Fin s) (Fin s) R) (hxh : x * h = h * x) (hyh : y * h = h * y)
    (hxy : x * y = y * x) (i j : ℤ) :
    (x - (i : R) • h) * (y - (j : R) • h) = (y - (j : R) • h) * (x - (i : R) • h) := by
  have hxi : ∀ i : ℤ, x * ((i : R) • h) = ((i : R) • h) * x := fun i => by
    rw [Matrix.mul_smul, Matrix.smul_mul, hxh]
  have hyj : ∀ j : ℤ, y * ((j : R) • h) = ((j : R) • h) * y := fun j => by
    rw [Matrix.mul_smul, Matrix.smul_mul, hyh]
  have hab : ∀ i j : ℤ, ((i : R) • h) * ((j : R) • h) = ((j : R) • h) * ((i : R) • h) := by
    intro i j
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm (i : R) (j : R)]
  simp only [sub_mul, mul_sub]
  rw [hxi j, hyj i, hab i j, hxy]
  abel

private lemma zsmul_int_eq_natCast_mul {A : Type*} [CommRing A] (k : ℕ) (h : A) :
    ((k : ℤ) : A) • h = (k : A) * h := by
  simp only [Int.cast_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

private lemma fa_zero {A : Type*} [Ring A] (x h : A) : fa x 0 h = 1 := by
  rw [fa, if_pos (by norm_num : (0:ℤ) ≤ 0), show (0:ℤ).toNat = 0 from rfl, Nat.rec_zero]

private lemma fa_zero_of_pos {A : Type*} [CommRing A] (h : A) (n : ℤ) (hn : 0 < n) :
    fa 0 n h = 0 := by
  have hN : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [hN, fa_eq_prod]
  have hpos : 0 < n.toNat := by omega
  exact Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr hpos) (by simp)

-- part 1
private lemma fp_one {A : Type*} [CommRing A] (x h : A) (n : ℤ) (hn : n ≠ 0) :
    fa x n h = (x - ((n - 1 : ℤ) : A) • h) * fa x (n - 1) h := by
  rcases lt_or_ge n 0 with hneg | hpos
  · rw [fa, if_neg (by omega : ¬ 0 ≤ n), fa, if_neg (by omega : ¬ 0 ≤ n - 1)]
    simp
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := ⟨n.toNat - 1, by omega⟩
    subst hk
    rw [show ((k : ℕ) + 1 : ℤ) - 1 = (k : ℤ) by ring]
    rw [fa_succ_rec]
    rw [zsmul_int_eq_natCast_mul, mul_comm]

-- part 2
private lemma fp_two {A : Type*} [CommRing A] (x h : A) (n : ℤ) (hn : n ≠ 0) :
    fa (x + h) n h = (x + h) * fa x (n - 1) h := by
  rcases lt_or_ge n 0 with hneg | hpos
  · rw [fa, if_neg (by omega : ¬ 0 ≤ n), fa, if_neg (by omega : ¬ 0 ≤ n - 1)]
    simp
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := ⟨n.toNat - 1, by omega⟩
    subst hk
    rw [show ((k : ℕ) + 1 : ℤ) - 1 = (k : ℤ) by ring]
    rw [show ((k : ℕ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [show (k : ℤ) = ((k : ℕ) : ℤ) by norm_num]
    rw [fa_eq_prod, fa_eq_prod]
    rw [Finset.prod_range_succ']
    have hterm : ∀ j : ℕ, (x + h - (↑(j + 1) : A) * h) = (x - (j : A) * h) := by
      intro j
      push_cast
      ring
    rw [Finset.prod_congr rfl (fun j _ => hterm j)]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    rw [mul_comm]

-- part 3
private lemma fp_three {A : Type*} [CommRing A] (x h : A) (n : ℤ) :
    fa (x + h) n h - fa x n h = (n : A) • (h * fa x (n - 1) h) := by
  match n with
  | (0 : ℕ) =>
    rw [show ((0:ℕ) : ℤ) - 1 = -1 by norm_num]
    rw [show ((0:ℕ) : ℤ) = 0 by norm_num]
    have hneg : fa x (-1 : ℤ) h = 0 := by
      rw [fa, if_neg (by norm_num : ¬ (0:ℤ) ≤ -1)]
    rw [fa_zero, fa_zero, hneg]
    simp
  | (k + 1 : ℕ) =>
    have h1 : (((k + 1 : ℕ)) : ℤ) ≠ 0 := by omega
    rw [fp_two x h _ h1, fp_one x h _ h1]
    rw [show (((k + 1 : ℕ)) : ℤ) - 1 = (k : ℤ) by push_cast; ring]
    rw [show (x + h) * fa x (k : ℤ) h - (x - ((k : ℤ) : A) • h) * fa x (k : ℤ) h
        = ((x + h) - (x - ((k : ℤ) : A) • h)) * fa x (k : ℤ) h from (sub_mul _ _ _).symm]
    rw [show (x + h) - (x - ((k : ℤ) : A) • h) = h + ((k : ℤ) : A) • h by abel]
    rw [show h + ((k : ℤ) : A) • h = ((k : ℤ) : A) • h + h by abel]
    have hz : ((k : ℤ) : A) • h + h = (((k + 1 : ℕ) : ℤ) : A) • h := by
      rw [show ((k : ℤ) : A) • h + h = ((k : ℤ) : A) • h + (1 : A) • h by rw [one_smul]]
      rw [← add_smul]
      rw [show ((k : ℤ) : A) + 1 = (((k + 1 : ℕ) : ℤ) : A) by push_cast; ring]
    rw [hz, smul_mul_assoc]
  | (Int.negSucc k) =>
    rw [show Int.negSucc k - 1 = Int.negSucc (k + 1) by rfl]
    rw [fa, if_neg (by omega : ¬ (0:ℤ) ≤ Int.negSucc k),
      fa, if_neg (by omega : ¬ (0:ℤ) ≤ Int.negSucc k),
      fa, if_neg (by omega : ¬ (0:ℤ) ≤ Int.negSucc (k + 1))]
    simp

-- part 4
private lemma fp_four {A : Type*} [CommRing A] (x h : A) (n : ℤ) (m : ℕ) :
    fa (x + (m : A) • h) n h - fa x n h
      = (n : A) • (h * ∑ i ∈ Finset.range m, fa (x + (i : A) • h) (n - 1) h) := by
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, mul_zero, smul_zero, Nat.cast_zero, zero_smul]
    simp only [Nat.cast_zero, zero_smul, add_zero, sub_self]
  | succ m ih =>
    have hstep : (x + ((m + 1 : ℕ) : A) • h) = (x + (m : A) • h) + h := by
      push_cast
      rw [show (↑m + 1 : A) • h = (↑m : A) • h + (1 : A) • h by rw [add_smul]]
      rw [one_smul, add_assoc]
    rw [hstep]
    rw [show fa ((x + (m : A) • h) + h) n h - fa x n h
        = (fa ((x + (m : A) • h) + h) n h - fa (x + (m : A) • h) n h)
          + (fa (x + (m : A) • h) n h - fa x n h) by abel]
    rw [fp_three, ih]
    rw [Finset.sum_range_succ, mul_add, smul_add]
    abel

-- part 5
private lemma fp_five {A : Type*} [CommRing A] (h : A) (n : ℤ) (m : ℕ) (hn : 1 ≤ n) :
    fa ((m : A) • h) n h = (n : A) • (h * ∑ i ∈ Finset.range m, fa ((i : A) • h) (n - 1) h) := by
  have h0 : fa (0 : A) n h = 0 := fa_zero_of_pos h n (by omega)
  have h4 := fp_four (0 : A) h n m
  rw [h0, zero_add] at h4
  simpa only [sub_zero, zero_add] using h4

-- part 6
private lemma fp_six {A : Type*} [CommRing A] (x h : A) (n : ℤ) :
    fa x n (-h) = fa (x + ((n - 1 : ℤ) : A) • h) n h := by
  rcases lt_trichotomy n 0 with hneg | hzero | hpos
  · rw [fa, if_neg (by omega : ¬ 0 ≤ n), fa, if_neg (by omega : ¬ 0 ≤ n)]
  · subst hzero
    rw [fa_zero, fa_zero]
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, n = N + 1 := ⟨n.toNat - 1, by
      have hle : 0 ≤ n := le_of_lt hpos
      have hn : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hle).symm
      omega⟩
    subst hN
    rw [show ((N : ℕ) + 1 : ℤ) - 1 = (N : ℤ) by ring]
    rw [show ((N : ℤ) : A) • h = (N : A) * h by rw [zsmul_int_eq_natCast_mul]]
    rw [show (((N : ℕ) + 1 : ℤ)) = ((N + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [fa_eq_prod, fa_eq_prod]
    have hL : ∀ k : ℕ, (x - (k : A) * (-h)) = (x + (k : A) * h) := by
      intro k
      rw [mul_neg, sub_neg_eq_add]
    rw [Finset.prod_congr rfl (fun k _ => hL k)]
    -- RHS: ∏ k<N+1, (x + (N:A)*h - (k:A)*h)
    have hR : ∀ k : ℕ, k < N + 1 → (x + (N : A) * h - (k : A) * h) = (x + ((N - k : ℕ) : A) * h) := by
      intro k hk
      rw [Nat.cast_sub (by omega), sub_mul]
      abel
    rw [Finset.prod_congr rfl (fun k hk => hR k (Finset.mem_range.mp hk))]
    -- now reflect: ∏ k<N+1 f(N-k) = ∏ k<N+1 f(k)
    have h := Finset.prod_range_reflect (fun j : ℕ => (x + (j : A) * h)) (N + 1)
    rw [show (N + 1) - 1 = N by omega] at h
    rw [← h]

-- part 7
private lemma fp_seven {A : Type*} [CommRing A] (x h : A) (n : ℤ) :
    fa (-x) n h = ((Int.negOnePow n : ℤˣ) : A) • fa (x + ((n - 1 : ℤ) : A) • h) n h := by
  rcases lt_or_ge n 0 with hneg | hpos
  · rw [fa, if_neg (by omega : ¬ (0:ℤ) ≤ n), fa, if_neg (by omega : ¬ (0:ℤ) ≤ n), smul_zero]
  · rcases eq_or_lt_of_le hpos with h0 | h1
    · rw [← h0]
      rw [fa_zero, fa_zero]
      simp
    · have hnat : ∃ N : ℕ, n = N + 1 := by
        refine ⟨n.toNat - 1, ?_⟩
        have hn : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hpos).symm
        omega
      obtain ⟨N, rfl⟩ := hnat
      rw [show ((N : ℕ) + 1 : ℤ) - 1 = (N : ℤ) by ring]
      rw [show (((N : ℕ) + 1 : ℤ)) = ((N + 1 : ℕ) : ℤ) by push_cast; ring]
      rw [show ((N : ℤ) : A) • h = (N : A) * h by rw [zsmul_int_eq_natCast_mul]]
      rw [fa_eq_prod, fa_eq_prod]
      rw [show (∏ j ∈ Finset.range (N + 1), (-x - (j : A) * h))
          = ∏ j ∈ Finset.range (N + 1), (-(x + (j : A) * h)) by
        apply Finset.prod_congr rfl
        intro j hj
        ring]
      rw [Finset.prod_neg]
      have hR : (∏ j ∈ Finset.range (N + 1), (x + (N : A) * h - (j : A) * h))
          = ∏ j ∈ Finset.range (N + 1), (x + (j : A) * h) := by
        rw [show (∏ j ∈ Finset.range (N + 1), (x + (j : A) * h))
            = ∏ j ∈ Finset.range (N + 1), (x + (N - j : ℕ) * h) from
          (Finset.prod_range_reflect (fun j : ℕ => (x + (j : A) * h)) (N + 1)).symm]
        apply Finset.prod_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [Nat.cast_sub (by omega)]
        rw [sub_mul]
        abel
      rw [hR]
      rw [show ((Int.negOnePow (((N + 1 : ℕ)) : ℤ) : ℤˣ) : A) = (-1 : A) ^ (N + 1) by
        rw [Int.cast_negOnePow_natCast]]
      rw [show (Finset.range (N + 1)).card = N + 1 from Finset.card_range _]
      rw [show (-1 : A) ^ (N + 1) • (∏ j ∈ Finset.range (N + 1), (x + (j : A) * h))
        = (-1 : A) ^ (N + 1) * (∏ j ∈ Finset.range (N + 1), (x + (j : A) * h)) by
      rw [smul_eq_mul]]

private lemma fa_properties_comm {A : Type*} [CommRing A] (x h : A) (hxh : x * h = h * x)
    (n : ℤ) (m : ℕ) :
    (n ≠ 0 → fa x n h = (x - ((n - 1 : ℤ) : A) • h) * fa x (n - 1) h) ∧
    (n ≠ 0 → fa (x + h) n h = (x + h) * fa x (n - 1) h) ∧
    (fa (x + h) n h - fa x n h = (n : A) • (h * fa x (n - 1) h)) ∧
    (fa (x + (m : A) • h) n h - fa x n h
      = (n : A) • (h * ∑ i ∈ Finset.range m, fa (x + (i : A) • h) (n - 1) h)) ∧
    (1 ≤ n → fa ((m : A) • h) n h
      = (n : A) • (h * ∑ i ∈ Finset.range m, fa ((i : A) • h) (n - 1) h)) ∧
    (fa x n (-h) = fa (x + ((n - 1 : ℤ) : A) • h) n h) ∧
    (fa (-x) n h = (((Int.negOnePow n : ℤˣ) : A)) • fa (x + ((n - 1 : ℤ) : A) • h) n h) :=
  ⟨fp_one x h n, fp_two x h n, fp_three x h n, fp_four x h n m, fp_five h n m, fp_six x h n,
    fp_seven x h n⟩

private lemma fa_properties_matrix {R : Type*} [CommRing R] (s : ℕ)
    (x h : Matrix (Fin s) (Fin s) R)
    (hxh : x * h = h * x) (n : ℤ) (m : ℕ) :
    (n ≠ 0 → fa x n h = (x - ((n - 1 : ℤ) : R) • h) * fa x (n - 1) h) ∧
    (n ≠ 0 → fa (x + h) n h = (x + h) * fa x (n - 1) h) ∧
    (fa (x + h) n h - fa x n h = (n : R) • (h * fa x (n - 1) h)) ∧
    (fa (x + (m : R) • h) n h - fa x n h
      = (n : R) • (h * ∑ i ∈ Finset.range m, fa (x + (i : R) • h) (n - 1) h)) ∧
    (1 ≤ n → fa ((m : R) • h) n h
      = (n : R) • (h * ∑ i ∈ Finset.range m, fa ((i : R) • h) (n - 1) h)) ∧
    (fa x n (-h) = fa (x + ((n - 1 : ℤ) : R) • h) n h) ∧
    (fa (-x) n h = (((Int.negOnePow n : ℤˣ) : R)) • fa (x + ((n - 1 : ℤ) : R) • h) n h) := by
  let e1 : Polynomial ℤ →+* Matrix (Fin s) (Fin s) R :=
    Polynomial.eval₂RingHom' (Int.castRingHom (Matrix (Fin s) (Fin s) R)) h
      (fun a => Int.cast_commute a h)
  have he1 : ∀ p : Polynomial ℤ, Commute (e1 p) x := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
        rw [map_add]
        exact hp.add_left hq
    | monomial k a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hC : e1 (Polynomial.C a) = (a : Matrix (Fin s) (Fin s) R) := map_intCast e1 a
        have hXe : e1 Polynomial.X = h := by simp [e1]
        rw [hC, hXe]
        have hhx : Commute h x := show h * x = x * h from hxh.symm
        exact (Int.cast_commute a x).mul_left (hhx.pow_left k)
  let φ : Polynomial (Polynomial ℤ) →+* Matrix (Fin s) (Fin s) R :=
    Polynomial.eval₂RingHom' e1 x he1
  have hX0 : φ (Polynomial.X : Polynomial (Polynomial ℤ)) = x := by simp [φ]
  have hX1 : φ (Polynomial.C Polynomial.X : Polynomial (Polynomial ℤ)) = h := by
    simp [φ, e1]
  have fa_φ : ∀ (a b : Polynomial (Polynomial ℤ)) (t : ℤ),
      fa (φ a) t (φ b) = φ (fa a t b) := by
    intro a b t
    have h : ∀ u : ℕ, φ (Nat.rec (motive := fun _ => Polynomial (Polynomial ℤ)) 1
        (fun k ih => ih * (a - (k : Polynomial (Polynomial ℤ)) * b)) u)
        = Nat.rec (motive := fun _ => Matrix (Fin s) (Fin s) R) 1
            (fun k ih => ih * (φ a - (k : Matrix (Fin s) (Fin s) R) * φ b)) u := by
      intro u
      induction u with
      | zero => rw [Nat.rec_zero, Nat.rec_zero, map_one]
      | succ k ih =>
        show φ (Nat.rec 1 (fun k ih => ih * (a - (k : Polynomial (Polynomial ℤ)) * b)) k
            * (a - (k : Polynomial (Polynomial ℤ)) * b))
          = Nat.rec 1 (fun k ih => ih * (φ a - (k : Matrix (Fin s) (Fin s) R) * φ b)) k
            * (φ a - (k : Matrix (Fin s) (Fin s) R) * φ b)
        rw [map_mul, ih, map_sub, map_mul]
        rw [show φ (k : Polynomial (Polynomial ℤ)) = (k : Matrix (Fin s) (Fin s) R)
          from map_natCast φ k]
    by_cases ht : 0 ≤ t
    · rw [fa, fa, if_pos ht, if_pos ht]
      exact (h t.toNat).symm
    · rw [fa, fa, if_neg ht, if_neg ht]
      exact (map_zero φ).symm
  have φ_smul : ∀ (z y : Polynomial (Polynomial ℤ)), φ (z • y) = (φ z) • φ y := by
    intro z y
    rw [smul_eq_mul, smul_eq_mul, map_mul]
  have φ_int : ∀ (z : ℤ), φ ((z : ℤ) : Polynomial (Polynomial ℤ)) = (z : Matrix (Fin s) (Fin s) R) :=
    fun z => map_intCast φ z
  have φ_nat : ∀ (z : ℕ), φ ((z : ℕ) : Polynomial (Polynomial ℤ)) = (z : Matrix (Fin s) (Fin s) R) :=
    fun z => map_natCast φ z
  have φ_units : ∀ (u : ℤˣ),
      φ ((u : ℤˣ) : Polynomial (Polynomial ℤ)) = (u : Matrix (Fin s) (Fin s) R) := by
    intro u
    rcases Int.units_eq_one_or u with hu | hu <;> rw [hu] <;> simp
  have hcastsmul : ∀ (z : ℤ) (M : Matrix (Fin s) (Fin s) R),
      ((z : ℤ) : Matrix (Fin s) (Fin s) R) • M = ((z : ℤ) : R) • M := by
    intro z M
    rw [Int.cast_smul_eq_zsmul (Matrix (Fin s) (Fin s) R) z M, Int.cast_smul_eq_zsmul R z M]
  have hncastsmul : ∀ (z : ℕ) (M : Matrix (Fin s) (Fin s) R),
      ((z : ℕ) : Matrix (Fin s) (Fin s) R) • M = ((z : ℕ) : R) • M := by
    intro z M
    rw [Nat.cast_smul_eq_nsmul (Matrix (Fin s) (Fin s) R) z M, Nat.cast_smul_eq_nsmul R z M]
  have hmain := fa_properties_comm (A := Polynomial (Polynomial ℤ))
    (Polynomial.X) (Polynomial.C Polynomial.X) (by rw [mul_comm]) n m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn
    have hv := congrArg φ (hmain.1 hn)
    simp only [map_mul, map_sub, map_add, map_neg, map_zsmul, map_intCast, map_natCast,
      map_sum, ← fa_φ, φ_smul, φ_int, φ_nat, hX0, hX1] at hv
    simpa only [hcastsmul, hncastsmul] using hv
  · intro hn
    have hv := congrArg φ (hmain.2.1 hn)
    simp only [map_mul, map_sub, map_add, map_neg, map_zsmul, map_intCast, map_natCast,
      map_sum, ← fa_φ, φ_smul, φ_int, φ_nat, hX0, hX1] at hv
    simpa only [hcastsmul, hncastsmul] using hv
  · have hv := congrArg φ hmain.2.2.1
    simp only [map_mul, map_sub, map_add, map_neg, map_zsmul, map_intCast, map_natCast,
      map_sum, ← fa_φ, φ_smul, φ_int, φ_nat, hX0, hX1] at hv
    simpa only [hcastsmul, hncastsmul] using hv
  · have hv := congrArg φ hmain.2.2.2.1
    simp only [map_mul, map_sub, map_add, map_neg, map_zsmul, map_intCast, map_natCast,
      map_sum, ← fa_φ, φ_smul, φ_int, φ_nat, hX0, hX1] at hv
    simpa only [hcastsmul, hncastsmul] using hv
  · intro hn
    have hv := congrArg φ (hmain.2.2.2.2.1 hn)
    simp only [map_mul, map_sub, map_add, map_neg, map_zsmul, map_intCast, map_natCast,
      map_sum, ← fa_φ, φ_smul, φ_int, φ_nat, hX0, hX1] at hv
    simpa only [hcastsmul, hncastsmul] using hv
  · have hv := congrArg φ hmain.2.2.2.2.2.1
    simp only [map_mul, map_sub, map_add, map_neg, map_zsmul, map_intCast, map_natCast,
      map_sum, ← fa_φ, φ_smul, φ_int, φ_nat, hX0, hX1] at hv
    simpa only [hcastsmul, hncastsmul] using hv
  · have hv := congrArg φ hmain.2.2.2.2.2.2
    simp only [map_mul, map_sub, map_add, map_neg, map_zsmul, map_intCast, map_natCast,
      map_sum, ← fa_φ, φ_smul, φ_int, φ_nat, hX0, hX1, φ_units] at hv
    simpa only [hcastsmul, hncastsmul] using hv

/-- 13. Theorem: the basic properties of falling factorials: the recurrence, the shift
recurrence, the difference formula, its telescope over `m` terms (with the `x = 0` case),
and the reflection formulas for `-h` and `-x`. -/
theorem fa_properties {R : Type*} [CommRing R] (s : ℕ) (x h : Matrix (Fin s) (Fin s) R)
    (hxh : x * h = h * x) (n : ℤ) (m : ℕ) :
    (n ≠ 0 → fa x n h = (x - ((n - 1 : ℤ) : R) • h) * fa x (n - 1) h) ∧
    (n ≠ 0 → fa (x + h) n h = (x + h) * fa x (n - 1) h) ∧
    (fa (x + h) n h - fa x n h = (n : R) • (h * fa x (n - 1) h)) ∧
    (fa (x + (m : R) • h) n h - fa x n h
      = (n : R) • (h * ∑ i ∈ Finset.range m, fa (x + (i : R) • h) (n - 1) h)) ∧
    (1 ≤ n → fa ((m : R) • h) n h
      = (n : R) • (h * ∑ i ∈ Finset.range m, fa ((i : R) • h) (n - 1) h)) ∧
    (fa x n (-h) = fa (x + ((n - 1 : ℤ) : R) • h) n h) ∧
    (fa (-x) n h
      = (((Int.negOnePow n : ℤˣ) : R)) • fa (x + ((n - 1 : ℤ) : R) • h) n h) :=
  fa_properties_matrix s x h hxh n m

/-- 14. Definition: the binomial coefficient `binom x n`, equal to
`fa x n 1 / fa n n 1` for `n ≥ 1`, `1` for `n = 0`, and `0` for `n ≤ -1`. -/
noncomputable def binom (x : ℚ) (n : ℤ) : ℚ :=
  if n = 0 then 1
  else if 0 < n then fa x n 1 / fa (n : ℚ) n 1
  else 0


private lemma binom_nat_eq_choose (a : ℕ) (b : ℕ) :
    binom (a : ℚ) (b : ℤ) = (a.choose b : ℚ) := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    rw [show ((0:ℕ):ℤ) = 0 by rfl, binom, if_pos rfl, Nat.choose_zero_right]
    norm_num
  · have htn : (b : ℤ) ≠ 0 := by omega
    have hpos : (0 : ℤ) < b := by omega
    have hcast : (((b : ℤ)) : ℚ) = (b : ℚ) := by push_cast; rfl
    rw [binom, if_neg htn, if_pos hpos, hcast, fa_nat_eq_descFactorial, fa_self_eq_factorial',
      Nat.choose_eq_descFactorial_div_factorial]
    have hdvd : b.factorial ∣ a.descFactorial b := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_right _ _
    rw [Nat.cast_div hdvd (by exact_mod_cast Nat.factorial_ne_zero b)]


/-- 15. Theorem: the basic properties of binomial coefficients, including the
recurrence, the shift recurrence, Pascal's rule, the hockey-stick sums, the negation
formula, integrality, the factorial formula and symmetry. -/
theorem binom_properties (x : ℚ) (m n : ℤ) :
    (n ≠ 0 → binom x n = binom x (n - 1) * (x - ((n : ℚ) - 1)) / (n : ℚ)) ∧
    (n ≠ 0 → binom (x + 1) n = (x + 1) / (n : ℚ) * binom x (n - 1)) ∧
    (binom (x + 1) n - binom x n = binom x (n - 1)) ∧
    (m ≥ 0 → binom (x + (m : ℚ)) n - binom x n
      = (∑ i ∈ Finset.range m.toNat, binom (x + (i : ℚ)) (n - 1))) ∧
    (m ≥ 0 → binom (x + (m : ℚ)) (m - 1) = (∑ i ∈ Finset.range m.toNat, binom (x + (i : ℚ)) i)) ∧
    (binom (-x) n = ((-1 : ℚ) ^ n) * binom (x + (n : ℚ) - 1) n) ∧
    (m ≥ 0 → ∃ z : ℕ, binom (m : ℚ) n = (z : ℚ)) ∧
    (∃ z : ℤ, binom (m : ℚ) n = (z : ℚ)) ∧
    (0 ≤ n → n ≤ m → ∃ z : ℕ, 0 < z ∧ binom (m : ℚ) n = ((m.toNat.factorial : ℚ) /
      (((m - n).toNat.factorial : ℚ) * (n.toNat.factorial : ℚ))) ∧ binom (m : ℚ) n = (z : ℚ)) ∧
    (0 ≤ m → m < n → binom (m : ℚ) n = 0) ∧
    (0 ≤ m → binom (m : ℚ) n = binom (m : ℚ) ((m : ℤ) - n)) := by
  have hfac : ∀ t : ℕ, fa (t : ℚ) (t : ℤ) 1 = (t.factorial : ℚ) := by
    intro t
    rw [fa_eq_prod]
    simp only [mul_one]
    have h1 : (∏ j ∈ Finset.range t, ((t:ℚ) - (j:ℚ))) = ∏ j ∈ Finset.range t, ((j:ℚ) + 1) := by
      rw [← Finset.prod_range_reflect (fun j : ℕ => ((j:ℚ) + 1)) t]
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : j < t := Finset.mem_range.mp hj
      rw [show t - 1 - j = t - (j+1) by omega, Nat.cast_sub (by omega : j+1 ≤ t)]
      push_cast
      ring
    rw [h1]
    have h2 : (∏ j ∈ Finset.range t, ((j:ℚ) + 1)) = ((∏ j ∈ Finset.range t, (j+1) : ℕ) : ℚ) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      ring
    rw [h2, Finset.prod_range_add_one_eq_factorial, Nat.cast_factorial]
  have hprod : ∀ y : ℚ, ∀ t : ℕ, fa y (t : ℤ) 1 = ∏ j ∈ Finset.range t, (y - (j : ℚ)) := by
    intro y t
    simpa using fa_eq_prod y (1 : ℚ) t
  have hbpos : ∀ y : ℚ, ∀ t : ℕ, binom y (t : ℤ) = fa y (t : ℤ) 1 / (t.factorial : ℚ) := by
    intro y t
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      rw [show ((0:ℕ):ℤ) = 0 by rfl, binom, if_pos rfl, fa, if_pos (le_refl _), Nat.factorial_zero,
        Nat.cast_one, div_one]
      rfl
    · rw [binom, if_neg (by omega : (t:ℤ) ≠ 0), if_pos (by exact_mod_cast ht)]
      congr 1
      exact hfac t
  have hbneg : ∀ y : ℚ, ∀ q : ℤ, q < 0 → binom y q = 0 := by
    intro y q hq
    rw [binom, if_neg (by omega : q ≠ 0), if_neg (by omega : ¬ (0:ℤ) < q)]
  have hbzero : ∀ y : ℚ, binom y 0 = 1 := fun y => by rw [binom, if_pos rfl]
  have hstep : ∀ y : ℚ, ∀ k : ℕ, fa y ((k:ℤ)+1) 1 = fa y (k:ℤ) 1 * (y - (k:ℚ)) := by
    intro y k
    rw [show ((k:ℤ)+1) = ((k+1:ℕ):ℤ) by push_cast; ring, hprod, hprod, Finset.prod_range_succ]
  have hshift : ∀ y : ℚ, ∀ t : ℕ, fa (y+1) ((t:ℤ)+1) 1 = (y+1) * fa y (t:ℤ) 1 := by
    intro y t
    rw [show ((t:ℤ)+1) = ((t+1:ℕ):ℤ) by push_cast; ring, hprod, hprod]
    exact show (∏ j ∈ Finset.range (t+1), ((y+1) - (j:ℚ))) = (y+1) * ∏ j ∈ Finset.range t, (y - (j:ℚ)) from by
      induction t with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ih, Finset.prod_range_succ]
        push_cast
        ring
  have hrec1nat : ∀ y : ℚ, ∀ t : ℕ,
      binom y ((t:ℤ)+1) = binom y (t:ℤ) * (y - (t:ℚ)) / ((t:ℚ) + 1) := by
    intro y t
    rw [show binom y ((t:ℤ)+1) = fa y ((t:ℤ)+1) 1 / ((t+1).factorial : ℚ) by
      rw [show fa y ((t:ℤ)+1) 1 = fa y ((t+1 : ℕ) : ℤ) 1 by norm_cast]
      rw [← hbpos y (t+1)]; norm_cast]
    rw [show binom y (t:ℤ) = fa y (t:ℤ) 1 / (t.factorial : ℚ) from hbpos y t]
    rw [hstep y t, Nat.factorial_succ]
    push_cast
    have ht : ((t.factorial : ℕ) : ℚ) ≠ 0 := by positivity
    have ht1 : ((t:ℚ) + 1) ≠ 0 := by positivity
    field_simp
    left
    ring
  have hrec1 : ∀ y : ℚ, ∀ n : ℤ, n ≠ 0 →
      binom y n = binom y (n - 1) * (y - ((n : ℚ) - 1)) / (n : ℚ) := by
    intro y n hn
    rcases lt_trichotomy n 0 with hn' | hn' | hn'
    · rw [hbneg _ _ hn', hbneg _ _ (by omega : n - 1 < 0)]
      ring
    · exact (hn (by omega)).elim
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = (t : ℤ) + 1 := ⟨n.toNat - 1, by omega⟩
      rw [show ((t:ℤ)+1) - 1 = (t:ℤ) by ring]
      rw [hrec1nat y t]
      congr 2
      · push_cast; ring
      · push_cast; ring
  have hrec2nat : ∀ y : ℚ, ∀ t : ℕ,
      binom (y+1) ((t:ℤ)+1) = (y+1) / ((t:ℚ) + 1) * binom y (t:ℤ) := by
    intro y t
    rw [show binom (y+1) ((t:ℤ)+1) = fa (y+1) ((t:ℤ)+1) 1 / ((t+1).factorial : ℚ) by
      rw [show fa (y+1) ((t:ℤ)+1) 1 = fa (y+1) ((t+1 : ℕ) : ℤ) 1 by norm_cast]
      rw [← hbpos (y+1) (t+1)]; norm_cast]
    rw [show binom y (t:ℤ) = fa y (t:ℤ) 1 / (t.factorial : ℚ) from hbpos y t, hshift y t, Nat.factorial_succ]
    push_cast
    have ht : ((t.factorial : ℕ) : ℚ) ≠ 0 := by positivity
    have ht1 : ((t:ℚ) + 1) ≠ 0 := by positivity
    field_simp
  have hrec2 : ∀ y : ℚ, ∀ n : ℤ, n ≠ 0 →
      binom (y + 1) n = (y + 1) / (n : ℚ) * binom y (n - 1) := by
    intro y n hn
    rcases lt_trichotomy n 0 with hn' | hn' | hn'
    · rw [hbneg _ _ hn', hbneg _ _ (by omega : n - 1 < 0)]
      ring
    · exact (hn (by omega)).elim
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = (t : ℤ) + 1 := ⟨n.toNat - 1, by omega⟩
      rw [show ((t:ℤ)+1) - 1 = (t:ℤ) by ring]
      rw [hrec2nat y t]
      congr 1
      push_cast; ring
  have hpascal : ∀ y : ℚ, ∀ n : ℤ, binom (y + 1) n - binom y n = binom y (n - 1) := by
    intro y n
    rcases eq_or_ne n 0 with hn | hn
    · subst hn
      rw [hbzero, hbzero, hbneg]
      · ring
      · norm_num
    · rw [hrec1 y n hn, hrec2 y n hn]
      have hnq : ((n : ℚ)) ≠ 0 := by exact_mod_cast hn
      field_simp
      ring
  have htelescope : ∀ (M : ℕ) (B : ℕ → ℚ),
      (∑ i ∈ Finset.range M, (B (i+1) - B i)) = B M - B 0 := by
    intro M B
    induction M with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hmain4 : ∀ M : ℕ, binom (x + (M:ℚ)) n - binom x n
      = ∑ i ∈ Finset.range M, binom (x + (i:ℚ)) (n - 1) := by
    intro M
    have hB : ∀ i : ℕ, binom (x + (i+1 : ℕ)) n - binom (x + (i : ℚ)) n
        = binom (x + (i : ℚ)) (n - 1) := by
      intro i
      rw [show x + ((i+1:ℕ) : ℚ) = (x + (i:ℚ)) + 1 by push_cast; ring]
      exact hpascal (x + (i:ℚ)) n
    rw [show (∑ i ∈ Finset.range M, binom (x + (i : ℚ)) (n - 1))
        = ∑ i ∈ Finset.range M,
          ((fun i : ℕ => binom (x + (i : ℚ)) n) (i+1) - (fun i : ℕ => binom (x + (i : ℚ)) n) i) from by
      apply Finset.sum_congr rfl
      intro i _
      rw [hB i]]
    rw [htelescope (M) (fun i => binom (x + (i:ℚ)) n), show x + ((0:ℕ) : ℚ) = x by push_cast; ring]
  have hkey : ∀ M : ℕ, binom (x + (M : ℚ)) (((M : ℤ)) - 1)
      = ∑ i ∈ Finset.range M, binom (x + (i : ℚ)) i := by
    intro M
    induction M with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      rw [show ((0:ℕ) : ℚ) = 0 by norm_num, show ((0:ℕ) : ℤ) - 1 = -1 by omega, hbneg]
      norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      rw [show ((k+1:ℕ) : ℤ) - 1 = (k : ℤ) by omega]
      rw [show x + ((k+1:ℕ) : ℚ) = (x + (k : ℚ)) + 1 by push_cast; ring]
      rw [show binom ((x + (k:ℚ)) + 1) (k : ℤ) = binom (x + (k:ℚ)) ((k:ℤ) - 1) + binom (x + (k:ℚ)) (k:ℤ) from by
        have h := hpascal (x + (k:ℚ)) (k:ℤ)
        rw [show ((x + (k:ℚ)) + 1 : ℚ) = x + (k:ℚ) + 1 by ring] at h
        linarith [h]]
  have hnegfa : ∀ t : ℕ, fa (-x) (t:ℤ) 1 = (-1 : ℚ)^t * fa (x + ((t:ℤ) - 1)) (t:ℤ) 1 := by
    intro t
    rw [hprod (-x) t, hprod (x + ((t:ℤ) - 1)) t]
    have h1 : (∏ j ∈ Finset.range t, ((-x) - (j:ℚ)))
        = (∏ j ∈ Finset.range t, (-1:ℚ)) * ∏ j ∈ Finset.range t, (x + (j:ℚ)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      ring
    have h2 : (∏ j ∈ Finset.range t, (x + (j:ℚ))) = ∏ j ∈ Finset.range t, (x + ((t:ℤ) - 1) - (j:ℚ)) := by
      rw [← Finset.prod_range_reflect (fun j => x + (j:ℚ)) t]
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : j < t := Finset.mem_range.mp hj
      rw [show ((t - 1 - j : ℕ) : ℚ) = (t:ℚ) - 1 - j from by
        rw [show t - 1 - j = t - (j+1) by omega, Nat.cast_sub (by omega : j+1 ≤ t)]
        push_cast
        ring]
      push_cast
      ring
    rw [h1, h2, Finset.prod_const, Finset.card_range]
  have hneg : binom (-x) n = ((-1 : ℚ) ^ n) * binom (x + (n : ℚ) - 1) n := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [hbneg _ _ hn, hbneg _ _ hn, mul_zero]
    · subst hn
      rw [hbzero, hbzero, mul_one, zpow_zero]
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = (t:ℤ) + 1 := ⟨n.toNat-1, by omega⟩
      have hnt : ((t:ℤ)+1) = ((t+1:ℕ):ℤ) := by push_cast; ring
      rw [hnt]
      rw [show binom (-x) (((t+1:ℕ)):ℤ) = fa (-x) (((t+1:ℕ)):ℤ) 1 / (((t+1:ℕ)).factorial : ℚ) from hbpos (-x) (t+1)]
      rw [show x + ((((t+1:ℕ)):ℤ) : ℚ) - 1 = x + (t:ℚ) by push_cast; ring]
      rw [show binom (x + (t:ℚ)) (((t+1:ℕ)):ℤ) = fa (x + (t:ℚ)) (((t+1:ℕ)):ℤ) 1 / (((t+1:ℕ)).factorial : ℚ) from hbpos (x + (t:ℚ)) (t+1)]
      rw [show fa (-x) (((t+1:ℕ)):ℤ) 1 = (-1 : ℚ)^(t+1) * fa (x + (t:ℚ)) (((t+1:ℕ)):ℤ) 1 from by
        have h := hnegfa (t+1)
        rw [show (x + ((((t+1:ℕ)):ℤ) - 1)) = x + (t:ℚ) by push_cast; ring] at h
        exact h]
      rw [show (-1 : ℚ) ^ (((t+1:ℕ)):ℤ) = (-1)^(t+1) by rw [zpow_natCast]]
      ring
  have hbin0 : ∀ y : ℚ, binom y (0:ℤ) = 1 := hbzero
  have hbinomNat : ∀ (a b : ℕ), binom (a:ℚ) (b:ℤ) = (a.choose b : ℚ) := fun a b => binom_nat_eq_choose a b
  have hint1 : ∀ (M : ℕ) (q : ℤ), ∃ z : ℕ, binom (M:ℚ) q = (z:ℚ) := by
    intro M q
    rcases lt_trichotomy q 0 with hq | hq | hq
    · exact ⟨0, by rw [hbneg _ _ hq]; norm_num⟩
    · subst hq
      exact ⟨1, by rw [hbzero]; norm_num⟩
    · obtain ⟨qt, rfl⟩ : ∃ qt : ℕ, q = qt := ⟨q.toNat, by omega⟩
      exact ⟨M.choose qt, hbinomNat M qt⟩
  have hint2 : ∀ (M : ℕ) (q : ℤ), ∃ z : ℤ, binom (M:ℚ) q = (z:ℚ) := by
    intro M q
    obtain ⟨z, hz⟩ := hint1 M q
    exact ⟨z, by rw [hz]; norm_num⟩
  have hzero_lt : ∀ (M : ℕ) (q : ℤ), (M:ℤ) < q → binom (M:ℚ) q = 0 := by
    intro M q hq
    rcases lt_trichotomy q 0 with h | h | h
    · exact hbneg _ _ h
    · subst h; omega
    · obtain ⟨qt, rfl⟩ : ∃ qt : ℕ, q = qt := ⟨q.toNat, by omega⟩
      rw [show binom (M:ℚ) ((qt:ℕ):ℤ) = (M.choose qt : ℚ) from hbinomNat M qt]
      rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hq)]
      norm_num
  have hsymm : ∀ (M : ℕ) (q : ℤ), binom (M:ℚ) q = binom (M:ℚ) ((M:ℤ) - q) := by
    intro M q
    rcases lt_trichotomy q 0 with hq | hq | hq
    · rw [hbneg _ _ hq, hzero_lt M _ (by omega)]
    · subst hq
      rw [hbzero, show ((M:ℤ) - 0) = (M:ℤ) by ring, show binom (M:ℚ) (M:ℤ) = 1 from by
        rw [show binom (M:ℚ) (M:ℤ) = (M.choose M : ℚ) from hbinomNat M M, Nat.choose_self]
        norm_num]
    · rcases le_or_lt q (M:ℤ) with hqM | hqM
      · obtain ⟨qt, rfl⟩ : ∃ qt : ℕ, q = qt := ⟨q.toNat, by omega⟩
        rw [show binom (M:ℚ) ((qt:ℕ):ℤ) = (M.choose qt : ℚ) from hbinomNat M qt]
        rw [show ((M:ℤ) - (qt:ℤ)) = ((M - qt : ℕ) : ℤ) by omega]
        rw [show binom (M:ℚ) (((M - qt : ℕ) : ℤ)) = (M.choose (M - qt) : ℚ) from hbinomNat M (M - qt)]
        congr 1
        exact (Nat.choose_symm (by omega)).symm
      · rw [hzero_lt M _ hqM]
        rw [hbneg _ _ (by omega : ((M:ℤ) - q) < 0)]
  have hdivNat : ∀ (m n : ℕ), ∃ z : ℤ, fa (m:ℚ) (n:ℤ) 1 = (n.factorial : ℚ) * (z:ℚ) := by
    intro m n
    rw [show fa (m:ℚ) (n:ℤ) 1 = ∏ j ∈ Finset.range n, ((m:ℚ) - (j:ℚ)) from hprod m n]
    rcases le_or_lt n m with h | h
    · refine ⟨(m.choose n : ℤ), ?_⟩
      rw [show (∏ j ∈ Finset.range n, ((m:ℚ) - (j:ℚ))) = ((∏ j ∈ Finset.range n, (m - j) : ℕ) : ℚ) by
        rw [Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [Nat.cast_sub (by omega : j ≤ m)]]
      rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      ring
    · refine ⟨0, ?_⟩
      rw [show (∏ j ∈ Finset.range n, ((m:ℚ) - (j:ℚ))) = 0 from
        Finset.prod_eq_zero (i := m) (Finset.mem_range.mpr h) (by simp)]
      norm_num

  have hdivGen : ∀ (M : ℤ) (t : ℕ), ∃ z : ℤ, fa (M:ℚ) (t:ℤ) 1 = (t.factorial : ℚ) * (z:ℚ) := by
    intro M t
    rcases lt_or_ge M 0 with hM | hM
    · have hneg : fa (M:ℚ) (t:ℤ) 1 = (-1)^t * (∏ k ∈ Finset.range t, ((k:ℚ) - (M:ℚ))) := by
        rw [show fa (M:ℚ) (t:ℤ) 1 = ∏ k ∈ Finset.range t, ((M:ℚ) - (k:ℚ)) from hprod M t]
        conv_lhs => rw [show (∏ k ∈ Finset.range t, ((M:ℚ) - (k:ℚ))) = ∏ k ∈ Finset.range t, (-((k:ℚ) - (M:ℚ))) by
          apply Finset.prod_congr rfl
          intro k _
          ring]
        rw [show (∏ k ∈ Finset.range t, (-((k:ℚ) - (M:ℚ)))) = (-1)^t * ∏ k ∈ Finset.range t, ((k:ℚ) - (M:ℚ)) by
          rw [show (∏ k ∈ Finset.range t, (-((k:ℚ) - (M:ℚ)))) = ∏ k ∈ Finset.range t, ((-1) * ((k:ℚ) - (M:ℚ))) by
            apply Finset.prod_congr rfl
            intro k _
            ring]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]]
      have hkey : (∏ k ∈ Finset.range t, ((k:ℚ) - (M:ℚ))) = ((((-M).toNat).ascFactorial t : ℕ) : ℚ) := by
        rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [show ((-M).toNat + k) = ((-M) + (k:ℤ)).toNat by
          have h1 : ((-M).toNat : ℤ) = -M := Int.toNat_of_nonneg (by omega)
          have h2 : ((-M) + (k:ℤ)) = (((-M).toNat + k : ℕ) : ℤ) := by push_cast [h1]; ring
          rw [h2, Int.toNat_natCast]]
        rw [show ((((-M) + k).toNat : ℕ) : ℚ) = (-M + k : ℤ) by
          have hh : ((((-M) + k).toNat : ℕ) : ℤ) = (-M) + k := Int.toNat_of_nonneg (by omega)
          exact_mod_cast hh]
        push_cast
        ring
      obtain ⟨c, hc⟩ := Nat.factorial_dvd_ascFactorial (-M).toNat t
      refine ⟨(-1)^t * (c:ℤ), ?_⟩
      have hneg' : fa (M:ℚ) (t:ℤ) 1 = (-1)^t * (∏ k ∈ Finset.range t, ((k:ℚ) - (M:ℚ))) := hneg
      rw [hneg', hkey, hc]
      push_cast
      ring
    · rw [show M = (M.toNat : ℤ) by rw [Int.toNat_of_nonneg hM]]
      obtain ⟨z, hz⟩ := hdivNat M.toNat t
      exact ⟨z, hz⟩

  refine ⟨hrec1 x n, hrec2 x n, hpascal x n, ?_, ?_, hneg, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    rw [ge_iff_le] at hm
    rw [show x + (m:ℚ) = x + ((m.toNat):ℚ) by
      rw [show (m:ℚ) = ((m.toNat):ℚ) by
        have h : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
        exact_mod_cast h.symm]]
    exact hmain4 m.toNat
  · intro hm
    have hmq : (m : ℚ) = ((m.toNat) : ℚ) := by
      have h : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
      exact_mod_cast h.symm
    have hmz : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
    rw [show x + (m : ℚ) = x + ((m.toNat) : ℚ) by rw [hmq], show (m - 1 : ℤ) = ((m.toNat : ℕ) : ℤ) - 1 by
      rw [hmz]]
    exact hkey m.toNat
  · intro hm
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = M := ⟨m.toNat, by rw [Int.toNat_of_nonneg hm]⟩
    exact hint1 M n
  · -- m arbitrary: binom (m:Q) n = fa (m:Q) (n:Z) 1 / n! = z for n >= 0, else 0
    have hident : ∀ (M : ℤ) (t : ℕ), binom (M:ℚ) (t:ℤ) = fa (M:ℚ) (t:ℤ) 1 / (t.factorial : ℚ) :=
      fun M t => hbpos M t
    · by_cases hn : n < 0
      · exact ⟨0, by rw [hbneg _ _ hn]; norm_num⟩
      · by_cases h0 : n = 0
        · subst h0
          exact ⟨1, by rw [hbzero]; norm_num⟩
        · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t := ⟨n.toNat, by rw [Int.toNat_of_nonneg (by omega)]⟩
          obtain ⟨z, hz⟩ := hdivGen m t
          refine ⟨z, ?_⟩
          rw [hident m t, hz]
          have hf : ((t.factorial : ℚ)) ≠ 0 := by positivity
          field_simp
  · intro hn hnm
    obtain ⟨N, rfl⟩ : ∃ N : ℕ, m = N := ⟨m.toNat, by rw [Int.toNat_of_nonneg (by omega : 0 ≤ m)]⟩
    obtain ⟨qt, rfl⟩ : ∃ qt : ℕ, n = qt := ⟨n.toNat, by rw [Int.toNat_of_nonneg hn]⟩
    have hqN : qt ≤ N := by exact_mod_cast hnm
    have h2 := Nat.choose_mul_factorial_mul_factorial hqN
    have hmain : binom (N:ℚ) (qt:ℤ)
        = (N.factorial : ℚ) / (((N - qt).factorial : ℚ) * (qt.factorial : ℚ)) := by
      rw [show binom (N:ℚ) (qt:ℤ) = (N.choose qt : ℚ) from binom_nat_eq_choose N qt]
      have h3 : (N.choose qt : ℚ) * ((N - qt).factorial : ℚ) * (qt.factorial : ℚ) = (N.factorial : ℚ) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul,
          show N.choose qt * (N - qt).factorial * qt.factorial = N.factorial by
            rw [← h2]; ring]
      have hq : ((qt.factorial : ℚ)) ≠ 0 := by positivity
      have hNq : (((N - qt).factorial : ℚ)) ≠ 0 := by positivity
      field_simp
      rw [← h3]
      ring
    have hmainZ : binom (N:ℚ) (qt:ℤ) = ((N.choose qt : ℕ) : ℚ) := binom_nat_eq_choose N qt
    rw [show ((N:ℤ)).toNat = N from by omega,
      show ((N:ℤ) - (qt:ℤ)).toNat = N - qt from by omega,
      show ((qt:ℤ)).toNat = qt from by omega]
    have hstep1 : (∃ z : ℕ, 0 < z ∧ binom (N:ℚ) (qt:ℤ)
        = ((N.factorial : ℚ) / (((N - qt).factorial : ℚ) * (qt.factorial : ℚ))) ∧ binom (N:ℚ) (qt:ℤ) = (z:ℚ)) :=
      ⟨N.choose qt, Nat.choose_pos hqN, hmain, by rw [hmainZ]⟩
    have hstep2 : ∃ z : ℤ, binom (N:ℚ) (qt:ℤ) = (z:ℚ) :=
      ⟨(N.choose qt : ℤ), by rw [hmainZ]; push_cast; ring⟩
    have hz : binom (N:ℚ) (qt:ℤ) = (N.choose qt : ℚ) := binom_nat_eq_choose N qt
    have hz2 : binom (((N:ℤ)).toNat : ℚ) (qt:ℤ) = (N.choose qt : ℚ) := by
      rw [show ((N:ℤ)).toNat = N from by omega]
      exact hz
    refine ⟨N.choose qt, Nat.choose_pos hqN, hmain, ?_⟩
    exact hz2
  · intro hm hmn
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = M := ⟨m.toNat, by rw [Int.toNat_of_nonneg hm]⟩
    exact hzero_lt M n (by exact_mod_cast hmn)
  · intro hm
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = M := ⟨m.toNat, by rw [Int.toNat_of_nonneg hm]⟩
    exact hsymm M n

/-- Special case `x = 0` of item 15(4): for `n ≥ 1`,
`binom m n = ∑_{0 ≤ i < m} binom i (n - 1)`. -/
theorem binom_hockey_stick_x0 (m : ℕ) (n : ℤ) (hn : 1 ≤ n) :
    binom (m : ℚ) n = ∑ i ∈ Finset.range m, binom (i : ℚ) (n - 1) := by
  have h := (binom_properties 0 (m : ℤ) n).2.2.2.1 (by positivity)
  have hz : binom (0 : ℚ) n = 0 :=
    (binom_properties (0 : ℚ) (0 : ℤ) n).2.2.2.2.2.2.2.2.2.1 (by norm_num) (by omega)
  rw [zero_add, hz, sub_zero] at h
  simpa using h

/- Auxiliary lemmas for the binomial convolution of commuting matrices. -/
private lemma afa_zero {A : Type*} [Ring A] (x h : A) : fa x 0 h = 1 := by
  rw [fa, if_pos (by norm_num : (0:ℤ) ≤ 0), show (0:ℤ).toNat = 0 from rfl, Nat.rec_zero]

private lemma afa_succ {A : Type*} [Ring A] (x h : A) (k : ℕ) :
    fa x ((k:ℤ)+1) h = fa x (k:ℤ) h * (x - (k:A) * h) := by
  rw [show ((k:ℤ)+1) = ((k+1:ℕ):ℤ) by push_cast; ring]
  simp only [fa]
  rw [if_pos (by positivity : (0:ℤ) ≤ ((k+1:ℕ):ℤ)), if_pos (by positivity : (0:ℤ) ≤ (k:ℤ))]
  rw [show (((k+1:ℕ):ℤ)).toNat = k+1 by omega, show (k:ℤ).toNat = k by omega]

/-- 16. Theorem: the binomial-type convolution for commuting matrices:
`fa (x + y) m h = ∑ binom m i * fa x (m - i) h * fa y i h`. -/
theorem fa_add_convolution {R : Type*} [CommRing R] (s : ℕ) (x y h : Matrix (Fin s) (Fin s) R)
    (hxh : x * h = h * x) (hyh : y * h = h * y) (hxy : x * y = y * x) (m : ℕ) :
    fa (x + y) (m : ℤ) h
      = ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : R) • (fa x ((m : ℤ) - i) h * fa y i h) := by
  have hmatmul : ∀ (k : ℕ) (M : Matrix (Fin s) (Fin s) R),
      (k : Matrix (Fin s) (Fin s) R) * M = (k:R) • M := by
    intro k M
    rw [show (k : Matrix (Fin s) (Fin s) R) = k • (1 : Matrix (Fin s) (Fin s) R) by simp,
      smul_mul, one_mul, Nat.cast_smul_eq_nsmul R k M]
  have hcomm : ∀ (i : ℕ) (a : ℤ),
      (x - (a:R) • h) * fa y (i:ℤ) h = fa y (i:ℤ) h * (x - (a:R) • h) := by
    intro i
    induction i with
    | zero =>
      intro a
      rw [show ((0:ℕ):ℤ) = 0 by rfl, afa_zero, mul_one, one_mul]
    | succ k ih =>
      intro a
      rw [show ((k+1:ℕ):ℤ) = (k:ℤ)+1 by push_cast; ring, afa_succ]
      have h1 : ((k : Matrix (Fin s) (Fin s) R)) * h = ((k:ℤ):R) • h := by
        rw [hmatmul k h]
        push_cast
        ring
      rw [h1]
      calc (x - (a:R) • h) * (fa y (k:ℤ) h * (y - ((k:ℤ):R) • h))
          = ((x - (a:R) • h) * fa y (k:ℤ) h) * (y - ((k:ℤ):R) • h) := by rw [mul_assoc]
        _ = (fa y (k:ℤ) h * (x - (a:R) • h)) * (y - ((k:ℤ):R) • h) := by rw [ih a]
        _ = fa y (k:ℤ) h * ((x - (a:R) • h) * (y - ((k:ℤ):R) • h)) := by rw [mul_assoc]
        _ = fa y (k:ℤ) h * ((y - ((k:ℤ):R) • h) * (x - (a:R) • h)) := by
              rw [fa_sub_mul_comm s x y h hxh hyh hxy a (k:ℤ)]
        _ = fa y (k:ℤ) h * (y - ((k:ℤ):R) • h) * (x - (a:R) • h) := by rw [← mul_assoc]
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    simp [afa_zero]
  | succ m ih =>
    rw [show (((m+1:ℕ)):ℤ) = (m:ℤ)+1 by push_cast; ring, afa_succ, hmatmul, ih,
      Finset.sum_mul]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        ((Nat.choose m i : R) • (fa x ((m : ℤ) - (i:ℤ)) h * fa y (i:ℤ) h))
            * (x + y - (m:R) • h)
        = (Nat.choose m i : R) • (fa x ((((m+1:ℕ)) : ℤ) - (i : ℤ)) h * fa y (i:ℤ) h)
          + (Nat.choose m i : R) • (fa x ((m : ℤ) - (i:ℤ)) h * fa y (((i+1:ℕ)) : ℤ) h) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have him : i ≤ m := by omega
      have hsum : x + y - (m:R) • h = (x - ((m-i:ℕ):R) • h) + (y - (i:R) • h) := by
        have hcast : ((m:R)) = ((m-i:ℕ):R) + (i:R) := by rw [← Nat.cast_add, Nat.sub_add_cancel him]
        rw [hcast, add_smul]
        abel
      have hfx : fa x ((((m+1:ℕ)) : ℤ) - (i : ℤ)) h
          = fa x ((m : ℤ) - (i:ℤ)) h * (x - ((m-i:ℕ):R) • h) := by
        rw [show ((((m+1:ℕ)) : ℤ) - (i : ℤ)) = ((((m-i:ℕ)) : ℤ)) + 1 by push_cast; omega]
        rw [afa_succ, hmatmul]
        rw [show ((m:ℤ) - (i:ℤ)) = (((m-i:ℕ)):ℤ) by rw [Nat.cast_sub him]]
      have hki : fa x ((m : ℤ) - (i:ℤ)) h = fa x (((m-i:ℕ)):ℤ) h := by rw [Nat.cast_sub him]
      have hcomm_nat : ∀ (a : ℕ),
          (x - (a:R) • h) * fa y (i:ℤ) h = fa y (i:ℤ) h * (x - (a:R) • h) := by
        intro a
        rw [show ((a:ℕ):R) = ((a:ℤ):R) by push_cast; ring]
        exact hcomm i a
      rw [hsum, mul_add, smul_mul_assoc, smul_mul_assoc, hfx]
      congr 1
      · rw [hki, mul_assoc, ← hcomm_nat (m-i), ← mul_assoc]
      · rw [mul_assoc,
          show (y - (i:R) • h) = (y - (i:Matrix (Fin s) (Fin s) R) * h) by rw [hmatmul],
          ← afa_succ]
        rw [show (((i+1:ℕ)):ℤ) = ((i:ℕ):ℤ)+1 by push_cast; ring]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- S := ∑ j, C(m,j) • (fa x ((m+1)-j) * fa y j)
    have hV : (∑ j ∈ Finset.range (m + 1),
        (Nat.choose m (j+1) : R) • (fa x ((m : ℤ) - (j:ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h))
        = (∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : R) • (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j:ℤ) h))
          - fa x (((m+1:ℕ)) : ℤ) h := by
      have hsplit := Finset.sum_range_succ'
        (fun j => (Nat.choose m j : R) • (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j:ℤ) h)) m
      rw [hsplit]
      have hF0 : (fun j => (Nat.choose m j : R) •
          (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j:ℤ) h)) 0
          = fa x (((m+1:ℕ)) : ℤ) h := by
        show (Nat.choose m 0 : R) •
            (fa x ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) h * fa y ((0:ℕ):ℤ) h) = _
        rw [Nat.choose_zero_right]
        rw [show ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) = ((m+1:ℕ):ℤ) by ring,
          show ((0:ℕ):ℤ) = (0:ℤ) by rfl, afa_zero, mul_one,
          Nat.cast_smul_eq_nsmul, one_smul]
      rw [show (∑ k ∈ Finset.range m,
          (fun j => (Nat.choose m j : R) •
            (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j:ℤ) h)) (k + 1))
          + (fun j => (Nat.choose m j : R) •
            (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j:ℤ) h)) 0
          = (∑ k ∈ Finset.range m,
            (Nat.choose m (k+1) : R) •
              (fa x ((((m+1:ℕ)) : ℤ) - ((k+1:ℕ) : ℤ)) h * fa y ((k+1:ℕ):ℤ) h))
          + fa x (((m+1:ℕ)) : ℤ) h from by rw [hF0]]
      have hsum2 : (∑ k ∈ Finset.range m,
          (Nat.choose m (k+1) : R) •
            (fa x ((((m+1:ℕ)) : ℤ) - ((k+1:ℕ) : ℤ)) h * fa y ((k+1:ℕ):ℤ) h))
          = ∑ j ∈ Finset.range (m + 1),
            (Nat.choose m (j+1) : R) • (fa x ((m : ℤ) - (j:ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h) := by
        rw [Finset.sum_range_succ]
        rw [show (Nat.choose m (m+1) : R) = 0 by
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]]
        simp only [zero_smul, add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hjm : j ≤ m := by omega
        rw [show ((((m+1:ℕ)) : ℤ) - (((j+1:ℕ)) : ℤ)) = ((m : ℤ) - (j : ℤ)) by push_cast; ring]
      rw [hsum2]
      abel
    have htarget : (∑ j ∈ Finset.range (m + 1 + 1),
        (Nat.choose (m+1) j : R) • (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j:ℤ) h))
        = fa x (((m+1:ℕ)) : ℤ) h
          + (∑ j ∈ Finset.range (m + 1),
              (Nat.choose m j : R) • (fa x ((m : ℤ) - (j:ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h))
          + (∑ j ∈ Finset.range (m + 1),
              (Nat.choose m (j+1) : R) • (fa x ((m : ℤ) - (j:ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)) := by
      rw [Finset.sum_range_succ']
      have h0 : (fun j => (Nat.choose (m+1) j : R) •
            (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j:ℤ) h)) 0
          = fa x (((m+1:ℕ)) : ℤ) h := by
        show (Nat.choose (m+1) 0 : R) •
            (fa x ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) h * fa y ((0:ℕ):ℤ) h) = _
        rw [Nat.choose_zero_right]
        rw [show ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) = ((m+1:ℕ):ℤ) by ring,
          show ((0:ℕ):ℤ) = (0:ℤ) by rfl, afa_zero, mul_one,
          Nat.cast_smul_eq_nsmul, one_smul]
      simp only [h0]
      have hcongr : (∑ k ∈ Finset.range (m + 1),
          (fun j => (Nat.choose (m+1) j : R) •
            (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j:ℤ) h)) (k + 1))
          = (∑ j ∈ Finset.range (m + 1),
              (Nat.choose m j : R) • (fa x ((m : ℤ) - (j:ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h))
            + (∑ j ∈ Finset.range (m + 1),
              (Nat.choose m (j+1) : R) • (fa x ((m : ℤ) - (j:ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        show (Nat.choose (m+1) (j+1) : R) •
            (fa x ((((m+1:ℕ)) : ℤ) - (((j+1:ℕ)) : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)
          = (Nat.choose m j : R) • (fa x ((m : ℤ) - (j:ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)
            + (Nat.choose m (j+1) : R) • (fa x ((m : ℤ) - (j:ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)
        rw [show ((((m+1:ℕ)) : ℤ) - (((j+1:ℕ)) : ℤ)) = ((m : ℤ) - (j : ℤ)) by push_cast; ring]
        rw [show (m+1).choose (j+1) = m.choose j + m.choose (j+1) from Nat.choose_succ_succ' m j,
          Nat.cast_add, add_smul]
      rw [hcongr]
      abel
    rw [show ((m:ℤ) + 1) = (((m+1:ℕ)):ℤ) by push_cast; ring]
    rw [htarget, hV]
    abel

/- Auxiliary lemmas for the binomial (Zhū--Vandermonde) convolution. -/
private lemma lfa_zero (x : ℚ) : fa x (0:ℤ) 1 = 1 := by
  rw [fa, if_pos (by norm_num : (0:ℤ) ≤ 0),
    show (0:ℤ).toNat = 0 from rfl, Nat.rec_zero]

private lemma lfa_step (x : ℚ) (k : ℕ) : fa x ((k+1:ℕ):ℤ) 1 = fa x (k:ℤ) 1 * (x - k) := by
  rw [show ((k+1:ℕ):ℤ) = ((k:ℤ)+1) by push_cast; ring]
  simp only [fa]
  rw [if_pos (by positivity : (0:ℤ) ≤ (k:ℤ)+1), if_pos (by positivity : (0:ℤ) ≤ (k:ℤ))]
  rw [show ((k:ℤ)+1).toNat = k+1 by omega, show (k:ℤ).toNat = k by omega]
  have := Nat.rec_add_one 1 (fun k ih => ih * (x - (k:ℚ) * 1)) k
  simp at this ⊢

private lemma lfa_eq_prod (x : ℚ) (n : ℕ) : fa x (n:ℤ) 1 = ∏ k ∈ Finset.range n, (x - (k:ℚ)) := by
  induction n with
  | zero =>
    rw [show ((0:ℕ):ℤ) = 0 by norm_num, lfa_zero, Finset.prod_range_zero]
  | succ k ih =>
    rw [lfa_step, ih, Finset.prod_range_succ]

private lemma lfa_self (k : ℕ) : fa ((k:ℚ)) (k:ℤ) 1 = (k.factorial : ℚ) := by
  rw [lfa_eq_prod]
  have h1 : (∏ j ∈ Finset.range k, ((k:ℚ) - (j:ℚ))) = ∏ j ∈ Finset.range k, ((j:ℚ) + 1) := by
    rw [← Finset.prod_range_reflect (fun j : ℕ => ((j:ℚ) + 1)) k]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hjk : j + 1 ≤ k := by omega
    have hcast : (k : ℚ) - (j : ℚ) = ((k - (j + 1) : ℕ) : ℚ) + 1 := by
      rw [Nat.cast_sub hjk, Nat.cast_add, Nat.cast_one]
      ring
    rw [show k - 1 - j = k - (j + 1) by omega, hcast]
  rw [h1]
  have h2 : (∏ j ∈ Finset.range k, ((j:ℚ) + 1)) = ((∏ j ∈ Finset.range k, (j + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  rw [h2, Finset.prod_range_add_one_eq_factorial, Nat.cast_factorial]

private lemma lfa_ne_zero (k : ℕ) : fa ((k:ℚ)) (k:ℤ) 1 ≠ 0 := by
  rw [lfa_self]
  exact_mod_cast Nat.factorial_ne_zero k

private lemma lbinom_zero (x : ℚ) : binom x 0 = 1 := by rw [binom, if_pos rfl]

-- The key convolution: (x+y)_m = ∑ choose m i (x)_{m-i} (y)_i
private lemma lfa_add_conv (x y : ℚ) (m : ℕ) :
    fa (x + y) (m : ℤ) 1
      = ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℚ) * (fa x ((m : ℤ) - i) 1 * fa y (i : ℤ) 1) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    simp [lfa_zero]
  | succ m ih =>
    rw [lfa_step (x + y) m, ih, Finset.sum_mul]
    -- LHS = ∑ i ∈ range(m+1), choose m i (x)_{m-i}(y)_i ((x-(m-i)) + (y-i))
    have hterm : ∀ i ∈ Finset.range (m + 1),
        (Nat.choose m i : ℚ) * (fa x ((m : ℤ) - (i : ℤ)) 1 * fa y (i : ℤ) 1)
            * (x + y - ↑m)
        = (Nat.choose m i : ℚ) * (fa x ((((m+1:ℕ)) : ℤ) - (i : ℤ)) 1 * fa y (i : ℤ) 1)
          + (Nat.choose m i : ℚ) * (fa x ((m : ℤ) - (i : ℤ)) 1 * fa y (((i+1:ℕ)) : ℤ) 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have him : i ≤ m := by omega
      have h1 : fa x ((((m+1:ℕ)) : ℤ) - (i : ℤ)) 1
          = fa x ((m : ℤ) - (i : ℤ)) 1 * (x - ((m - i : ℕ) : ℚ)) := by
        rw [show ((((m+1:ℕ)) : ℤ) - (i : ℤ)) = (((m-i)+1 : ℕ) : ℤ) by
          push_cast
          omega]
        rw [lfa_step]
        rw [show ((m:ℤ) - (i:ℤ)) = ((m-i:ℕ):ℤ) by rw [Nat.cast_sub him]]
      have h2 : fa y (((i+1:ℕ)) : ℤ) 1 = fa y (i : ℤ) 1 * (y - i) := lfa_step y i
      rw [h1, h2]
      have hcast : ((m - i : ℕ) : ℚ) = (m : ℚ) - i := by
        rw [Nat.cast_sub him]
      rw [hcast]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- S := ∑ i, choose m i (x)_{m+1-i} (y)_i
    -- U := ∑ i, choose m i (x)_{m-i} (y)_{i+1}
    -- RHS (target) = ∑ j ∈ range(m+2), choose (m+1) j (x)_{m+1-j} (y)_j
    -- Show target = fa x(m+1) + U + V where V = ∑ j, choose m (j+1) (x)_{m-j} (y)_{j+1},
    -- and V = S - fa x(m+1).
    have hV : (∑ j ∈ Finset.range (m + 1),
        (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1))
        = (∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℚ) * (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) 1 * fa y (j : ℤ) 1))
          - fa x (((m+1:ℕ)) : ℤ) 1 := by
      have hsplit := Finset.sum_range_succ'
        (fun j => (Nat.choose m j : ℚ) * (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) 1 * fa y (j : ℤ) 1)) m
      rw [hsplit]
      -- sum over range m of F(j+1) + F 0
      have hF0 : (Nat.choose m 0 : ℚ) *
          (fa x ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) 1 * fa y ((0:ℕ):ℤ) 1)
          = fa x (((m+1:ℕ)) : ℤ) 1 := by
        rw [Nat.choose_zero_right]
        rw [show ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) = ((m+1:ℕ):ℤ) by ring]
        rw [show ((0:ℕ):ℤ) = (0:ℤ) by rfl, lfa_zero]
        norm_num
      rw [hF0]
      have hleft : (∑ j ∈ Finset.range (m + 1),
          (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1))
          = ∑ j ∈ Finset.range m,
            (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1) := by
        rw [Finset.sum_range_succ]
        rw [show (Nat.choose m (m+1) : ℚ) = 0 by rw [Nat.choose_eq_zero_of_lt (by omega)]; norm_num]
        ring
      rw [hleft]
      have hcastj : ∀ j ∈ Finset.range m,
          (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1)
          = (Nat.choose m (j+1) : ℚ) *
            (fa x ((((m+1:ℕ)) : ℤ) - ((j+1:ℕ) : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1) := by
        intro j hj
        rw [show (((m+1:ℕ)) : ℤ) - ((j+1:ℕ) : ℤ) = ((m : ℤ) - (j : ℤ)) by push_cast; ring]
      rw [Finset.sum_congr rfl hcastj]
      ring
    -- target expansion
    have htarget : (∑ j ∈ Finset.range (m + 1 + 1),
        (Nat.choose (m+1) j : ℚ) * (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) 1 * fa y (j : ℤ) 1))
        = fa x (((m+1:ℕ)) : ℤ) 1
          + (∑ j ∈ Finset.range (m + 1),
              (Nat.choose m j : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1))
          + (∑ j ∈ Finset.range (m + 1),
              (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1)) := by
      rw [Finset.sum_range_succ']
      have hf0 : (Nat.choose (m+1) 0 : ℚ) *
          (fa x ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) 1 * fa y ((0:ℕ):ℤ) 1)
          = fa x (((m+1:ℕ)) : ℤ) 1 := by
        rw [Nat.choose_zero_right]
        rw [show ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) = ((m+1:ℕ):ℤ) by ring]
        rw [show ((0:ℕ):ℤ) = (0:ℤ) by rfl, lfa_zero]
        norm_num
      rw [hf0]
      have hcongr : ∀ j ∈ Finset.range (m + 1),
          (fun j => (Nat.choose (m+1) j : ℚ) *
            (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) 1 * fa y (j : ℤ) 1)) (j+1)
          = (Nat.choose m j : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1)
            + (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hjm : j ≤ m := by omega
        show (Nat.choose (m+1) (j+1) : ℚ) *
            (fa x ((((m+1:ℕ)) : ℤ) - ((j+1:ℕ) : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1)
          = (Nat.choose m j : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1)
            + (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) 1 * fa y (((j+1:ℕ)) : ℤ) 1)
        rw [show (m+1).choose (j+1) = m.choose j + m.choose (j+1) from Nat.choose_succ_succ' m j,
          Nat.cast_add]
        rw [show (((m+1:ℕ)) : ℤ) - ((j+1:ℕ) : ℤ) = ((m : ℤ) - (j : ℤ)) by push_cast; ring]
        ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
      ring
    rw [htarget, hV]
    ring

private lemma lbinom_fa (z : ℚ) (k : ℕ) :
    binom z (k:ℤ) = fa z (k:ℤ) 1 / (k.factorial : ℚ) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [show ((0:ℕ):ℤ) = 0 by rfl, lbinom_zero, lfa_zero]
    norm_num
  · rw [binom, if_neg (by omega : ((k:ℕ):ℤ) ≠ 0),
      if_pos (by exact_mod_cast hk : (0:ℤ) < (k:ℤ))]
    rw [show (((k:ℕ):ℤ) : ℚ) = (k:ℚ) by push_cast; ring, lfa_self]

private lemma lchoose_fact (m i : ℕ) (him : i ≤ m) :
    (Nat.choose m i : ℚ)
      = (m.factorial : ℚ) / ((i.factorial : ℚ) * ((m-i).factorial : ℚ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial him
  have hcast := congrArg (fun t : ℕ => (t : ℚ)) h
  push_cast at hcast
  have hi0 : ((i.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hmi0 : (((m - i).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp at hcast ⊢
  linarith [hcast]

/-- 17. Theorem (Zhū--Vandermonde identity): for numbers `x`, `y` and nonnegative `m`,
`binom (x + y) m = ∑ binom x (m - i) * binom y i`. -/
theorem binom_add (x y : ℚ) (m : ℕ) :
    binom (x + y) (m : ℤ)
      = ∑ i ∈ Finset.range (m + 1), binom x ((m : ℤ) - i) * binom y i := by
  have hmfact : ((m.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hmain : (∑ i ∈ Finset.range (m + 1),
      binom x ((m : ℤ) - i) * binom y i) * (m.factorial : ℚ)
      = fa (x + y) (m : ℤ) 1 := by
    rw [Finset.sum_mul, lfa_add_conv]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have him : i ≤ m := by omega
    rw [show ((m : ℤ) - (i : ℤ)) = ((m-i:ℕ):ℤ) by rw [Nat.cast_sub him]]
    rw [lbinom_fa, lbinom_fa, lchoose_fact m i him, Nat.cast_sub him]
    have hi0 : ((i.factorial : ℕ) : ℚ) ≠ 0 := by positivity
    have hmi0 : (((m - i).factorial : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  rw [lbinom_fa]
  rw [div_eq_iff hmfact]
  rw [hmain]


/-- 18. Theorem (binomial expansion): for commuting square matrices,
`(x + y) ^ m = ∑ binom m i • (x ^ (m - i) * y ^ i)`. -/
theorem matPow_add {R : Type*} [CommRing R] (s : ℕ) (x y : Matrix (Fin s) (Fin s) R)
    (hxy : x * y = y * x) (m : ℕ) :
    matPowFalling (x + y) m
      = ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : R) • (matPowFalling x (m - i) * matPowFalling y i) := by
  simp only [matPow_eq_pow]
  rw [(show Commute x y from hxy).add_pow]
  have h : ∀ i ∈ Finset.range (m + 1),
      (Nat.choose m i : R) • (x ^ (m - i) * y ^ i)
        = x ^ (m - i) * y ^ i * (Nat.choose m i : Matrix (Fin s) (Fin s) R) := by
    intro i hi
    rw [Matrix.smul_eq_mul_diagonal]
    congr 2
  rw [Finset.sum_congr rfl h]
  have key : (∑ i ∈ Finset.range (m + 1),
      x ^ (m - i) * y ^ i * (Nat.choose m i : Matrix (Fin s) (Fin s) R))
      = ∑ i ∈ Finset.range (m + 1),
      x ^ i * y ^ (m - i) * (Nat.choose m i : Matrix (Fin s) (Fin s) R) := by
    have := Finset.sum_range_reflect
      (fun j => x ^ j * y ^ (m - j) * (Nat.choose m j : Matrix (Fin s) (Fin s) R)) (m + 1)
    rw [show (m + 1) - 1 = m by omega] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show m - (m - i) = i by omega, Nat.choose_symm (by omega : i ≤ m)]
  rw [key]

/-- 19. Example: expanding `(A + B) ^ 2` by the binomial formula works exactly when
`A B = B A`; the difference from the expansion is `B A - A B`. -/
theorem matPow_add_two {R : Type*} [CommRing R] (s : ℕ) (A B : Matrix (Fin s) (Fin s) R) :
    matPowFalling (A + B) 2 - ((Nat.choose 2 0 : R) • (matPowFalling A 2 * matPowFalling B 0)
      + (Nat.choose 2 1 : R) • (matPowFalling A 1 * matPowFalling B 1)
      + (Nat.choose 2 2 : R) • (matPowFalling A 0 * matPowFalling B 2)) = B * A - A * B := by
  simp only [matPow_eq_pow]
  norm_num [Nat.choose, pow_two, pow_one, pow_zero]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, two_smul]
  abel

/-- Iff form of item 19: expanding `(A + B)^2` by the binomial formula (i.e. `(A + B)^2`
equals the three-term expansion) holds if and only if `A * B = B * A`. -/
theorem matPow_add_two_iff_commute {R : Type*} [CommRing R] (s : ℕ)
    (A B : Matrix (Fin s) (Fin s) R) :
    matPowFalling (A + B) 2 = ((Nat.choose 2 0 : R) • (matPowFalling A 2 * matPowFalling B 0)
      + (Nat.choose 2 1 : R) • (matPowFalling A 1 * matPowFalling B 1)
      + (Nat.choose 2 2 : R) • (matPowFalling A 0 * matPowFalling B 2)) ↔ A * B = B * A := by
  rw [← sub_eq_zero, matPow_add_two, sub_eq_zero]
  exact eq_comm

/-- 20. Theorem: in each column of the triangle, entries are nondecreasing. -/
theorem binom_mono_col (m n : ℕ) : binom (m : ℚ) (n : ℤ) ≤ binom (m + 1 : ℚ) (n : ℤ) := by
  have h' : ((m + 1 : ℕ) : ℚ) = ((m : ℕ) : ℚ) + 1 := by push_cast; ring
  rw [binom_nat_eq_choose]
  rw [show binom ((m : ℚ) + 1) (n : ℤ) = (m + 1).choose n by rw [← h']; exact binom_nat_eq_choose _ _]
  exact_mod_cast Nat.choose_le_succ m n

/-- 21. Theorem: in each row of the triangle, entries first increase then decrease. -/
theorem binom_row_unimodal (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (1 ≤ n → 2 * n < m + 1 → binom (m : ℚ) ((n : ℤ) - 1) < binom (m : ℚ) n) ∧
    (2 * n = m + 1 → binom (m : ℚ) ((n : ℤ) - 1) = binom (m : ℚ) n) ∧
    (m + 1 < 2 * n → n ≤ m → binom (m : ℚ) ((n : ℤ) - 1) > binom (m : ℚ) n) ∧
    (m < n → binom (m : ℚ) n = 0) := by
  have hlast : ∀ (m n : ℕ), m < n → binom (m : ℚ) (n : ℤ) = 0 := by
    intro m n hmn
    rw [binom, if_neg (by omega), if_pos (by omega)]
    have hfa : fa (m : ℚ) (n : ℤ) 1 = (∏ k ∈ Finset.range n, ((m : ℚ) - (k : ℚ))) := by
      rw [fa_eq_prod]
      apply Finset.prod_congr rfl
      intro k _
      rw [mul_one]
    rw [hfa]
    have hz : (∏ k ∈ Finset.range n, ((m : ℚ) - (k : ℚ))) = 0 :=
      Finset.prod_eq_zero (i := m) (Finset.mem_range.mpr hmn) (by simp)
    rw [hz, zero_div]
  have heq : ∀ (m n : ℕ), 0 < n → binom (m : ℚ) ((n : ℤ) - 1) = binom (m : ℚ) ((n - 1 : ℕ) : ℤ) := by
    intro m n hn
    congr 1
    omega
  have ratio : ∀ (m n : ℕ), 0 < n → (m.choose n) * n = m.choose (n-1) * (m - (n-1)) := by
    intro m n hn
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    conv_lhs => rw [← hsub]
    exact Nat.choose_succ_right_eq m (n-1)
  refine ⟨?_, ?_, ?_, hlast m n⟩
  · intro h1 h2
    rw [heq m n hn]
    rw [binom_nat_eq_choose, binom_nat_eq_choose]
    have key := ratio m n hn
    have hgt : n < m - (n - 1) := by omega
    have hpos : 0 < m.choose (n-1) := Nat.choose_pos (by omega)
    have h3 : m.choose (n-1) < m.choose n := by nlinarith [key, hpos]
    exact_mod_cast h3
  · intro h2
    rw [heq m n hn]
    rw [binom_nat_eq_choose, binom_nat_eq_choose]
    have key := ratio m n hn
    have heq2 : m - (n-1) = n := by omega
    rw [heq2] at key
    have h2' : m.choose (n-1) = m.choose n := Nat.eq_of_mul_eq_mul_right (by omega) key.symm
    exact_mod_cast h2'
  · intro h1 h2
    rw [heq m n hn]
    rw [binom_nat_eq_choose, binom_nat_eq_choose]
    have key := ratio m n hn
    have hlt : m - (n - 1) < n := by omega
    have hpos : 0 < m.choose n := Nat.choose_pos (by omega)
    have h3 : m.choose n < m.choose (n-1) := by nlinarith [key, hpos]
    exact_mod_cast h3

/-- 22. Theorem: the sum of the nonzero entries in row `m + 1` of the triangle is `2 ^ m`. -/
theorem binom_row_sum (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), binom (m : ℚ) i = (2 : ℚ) ^ m := by
  rw [Finset.sum_congr rfl (g := fun i => ((m.choose i : ℕ) : ℚ)) ?_]
  · rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [binom_nat_eq_choose]

/-- 23. Theorem: the alternating-sum identity
`∑_{i < k} (-1)^i binom x i = (-1)^(k-1) binom (x-1) (k-1)` (first clause), and hence
the alternating row sums of the triangle. Its second clause specializes `x = k`; the
general row-`m` formula `∑_{i < k} (-1)^i binom m i = (-1)^(k-1) binom (m-1) (k-1)` is
`binom_alternating_row`. -/
theorem binom_alternating_sum (x : ℚ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ((-1 : ℚ) ^ i) * binom x i
      = ((-1 : ℚ) ^ (k - 1)) * binom (x - 1) ((k : ℤ) - 1) ∧
    ∑ i ∈ Finset.range k, ((-1 : ℚ) ^ i) * binom (k : ℚ) i
      = ((-1 : ℚ) ^ (k - 1)) * binom ((k : ℚ) - 1) ((k : ℤ) - 1) ∧
    (1 ≤ k → ∑ i ∈ Finset.range (k + 1), ((-1 : ℚ) ^ i) * binom (k : ℚ) i = 0) := by
  have hb0 : ∀ y : ℚ, binom y 0 = 1 := fun y => by rw [binom, if_pos rfl]
  have hbneg : ∀ y : ℚ, binom y (-1) = 0 := fun y => by
    rw [binom, if_neg (by norm_num), if_neg (by norm_num)]
  have hP : ∀ (y : ℚ) (j : ℕ), ∑ i ∈ Finset.range (j + 1), ((-1 : ℚ) ^ i) * binom y i
      = (-1) ^ j * binom (y - 1) (j : ℤ) := by
    intro y j
    have hpas : ∀ u : ℤ, binom y (u + 1) = binom (y - 1) u + binom (y - 1) (u + 1) := by
      intro u
      have h3 := (binom_properties (y - 1) 0 (u + 1)).2.2.1
      rw [show (y - 1) + 1 = y by ring, show (u + 1) - 1 = u by ring] at h3
      linarith [h3]
    induction j with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
        show ((0:ℕ):ℤ) = 0 by rfl, hb0, hb0]
      norm_num
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      rw [show ((-1 : ℚ) ^ (j + 1)) = (-1) ^ j * (-1) by ring]
      rw [show (((j+1 : ℕ)) : ℤ) = (j : ℤ) + 1 by push_cast; ring]
      rw [hpas (j : ℤ)]
      ring
  constructor
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [Finset.range_zero, Finset.sum_empty, show ((0:ℕ):ℤ) - 1 = -1 by omega, hbneg,
        mul_zero]
    · have h := hP x (k - 1)
      rw [Nat.sub_add_cancel hk] at h
      convert h using 2
      rw [Nat.cast_sub hk]
      push_cast
      ring
  constructor
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [Finset.range_zero, Finset.sum_empty, show ((0:ℕ):ℤ) - 1 = -1 by omega, hbneg,
        mul_zero]
    · have h := hP (k : ℚ) (k - 1)
      rw [Nat.sub_add_cancel hk] at h
      convert h using 2
      rw [Nat.cast_sub hk]
      push_cast
      ring
  · intro hk
    have h := hP (k : ℚ) k
    rw [h]
    have hk1 : ((k : ℚ) - 1) = ((k - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hk]; push_cast; ring
    have hz : binom ((k : ℚ) - 1) (k : ℤ) = 0 := by
      rw [hk1, show (k : ℤ) = ((k : ℕ) : ℤ) by rfl, binom_nat_eq_choose,
        Nat.choose_eq_zero_of_lt (by omega)]
      norm_num
    rw [hz, mul_zero]

/-- General row-`m` form of the second clause of item 23 (replacing `x = k` by an
arbitrary nonnegative row index `m`): `∑_{0 ≤ i < k} (-1)^i binom m i =
(-1)^(k-1) binom (m-1) (k-1)`. -/
theorem binom_alternating_row (m k : ℕ) :
    ∑ i ∈ Finset.range k, ((-1 : ℚ) ^ i) * binom (m : ℚ) i
      = (-1 : ℚ) ^ (k - 1) * binom ((m : ℚ) - 1) ((k : ℤ) - 1) :=
  (binom_alternating_sum (m : ℚ) k).1

/-- 24. Example: the convolution identity
`∑_{i ≤ n} binom (x+i) i * binom (y+n-i) (n-i) = binom (x+y+n+1) n`. -/
theorem binom_convolution_example (x y : ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), binom (x + i) i * binom (y + ((n : ℚ) - i)) ((n : ℤ) - i)
      = binom (x + y + n + 1) n := by
  have hneg : ∀ (z : ℚ) (k : ℕ),
      binom (-z) (k : ℤ) = (-1 : ℚ) ^ k * binom (z + (k : ℚ) - 1) (k : ℤ) := by
    intro z k
    have h := (binom_properties z 0 (k : ℤ)).2.2.2.2.2.1
    simpa only [zpow_natCast] using h
  have hswap : ∀ (z : ℚ) (k : ℕ),
      (-1 : ℚ) ^ k * binom (-z - 1) (k : ℤ) = binom (z + k) (k : ℤ) := by
    intro z k
    have h := hneg (z + 1) k
    rw [show -(z + 1) = -z - 1 by ring,
      show (z + 1) + (k : ℚ) - 1 = z + k by ring] at h
    rw [h, ← mul_assoc, ← mul_pow, show (-1 : ℚ) * (-1) = 1 by norm_num, one_pow, one_mul]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      binom (x + (i : ℚ)) (i : ℤ) * binom (y + ((n : ℚ) - i)) ((n : ℤ) - i)
        = (-1 : ℚ) ^ n * (binom (-x - 1) (i : ℤ) * binom (-y - 1) ((n : ℤ) - i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : i ≤ n := by omega
    rw [show ((n : ℤ) - i) = ((n - i : ℕ) : ℤ) by omega]
    rw [show y + ((n : ℚ) - i) = y + ((n - i : ℕ) : ℚ) by
      rw [Nat.cast_sub hi']]
    have h1 : binom (x + (i : ℚ)) (i : ℤ) = (-1 : ℚ) ^ i * binom (-x - 1) (i : ℤ) := by
      rw [← hswap x i, mul_comm]
    have h2 : binom (y + ((n - i : ℕ) : ℚ)) (((n - i : ℕ)) : ℤ)
        = (-1 : ℚ) ^ (n - i) * binom (-y - 1) (((n - i : ℕ)) : ℤ) := by
      rw [← hswap y (n - i), mul_comm]
    rw [h1, h2]
    have hp : (-1 : ℚ) ^ i * (-1) ^ (n - i) = (-1) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hi']
    show (-1 : ℚ) ^ i * binom (-x - 1) (i : ℤ)
          * ((-1) ^ (n - i) * binom (-y - 1) ((n - i : ℕ) : ℤ))
        = (-1 : ℚ) ^ n * (binom (-x - 1) (i : ℤ) * binom (-y - 1) ((n - i : ℕ) : ℤ))
    rw [← hp]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hconv : (∑ i ∈ Finset.range (n + 1),
      binom (-x - 1) (i : ℤ) * binom (-y - 1) ((n : ℤ) - i))
      = binom (-x - 1 + -y - 1) (n : ℤ) := by
    have h := binom_add (-y - 1) (-x - 1) n
    rw [show -y - 1 + (-x - 1) = -x - 1 + -y - 1 by ring] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm]
  rw [hconv]
  rw [show -x - 1 + -y - 1 = -(x + y + 2) by ring, hneg (x + y + 2) n,
    show x + y + 2 + (n : ℚ) - 1 = x + y + n + 1 by ring]
  rw [← mul_assoc, ← mul_pow, show (-1 : ℚ) * (-1) = 1 by norm_num, one_pow, one_mul]

/-- 25. Example: `∑_{i < k} (-1)^i / (i+1) * binom x i = (1 - (-1)^k binom x k) / (x + 1)`
for `x ≠ -1`, with `∑_{i < k} (-1)^i/(i+1) binom (-1) i = ∑_{j=1}^{k} 1/j`, and for a
nonnegative integer `n`, `∑_{i ≤ n} (-1)^i/(i+1) binom n i = 1/(n+1)`. -/
theorem binom_inv_sum_example (x : ℚ) (k : ℕ) :
    (x = -1 → ∑ i ∈ Finset.range k, ((-1 : ℚ) ^ i) / (i + 1) * binom x i
      = ∑ j ∈ Finset.range k, 1 / ((j : ℚ) + 1)) ∧
    (x ≠ -1 → ∑ i ∈ Finset.range k, ((-1 : ℚ) ^ i) / (i + 1) * binom x i
      = (1 - ((-1 : ℚ) ^ k) * binom x k) / (x + 1)) ∧
    (∑ i ∈ Finset.range (k + 1), ((-1 : ℚ) ^ i) / (i + 1) * binom (k : ℚ) i
      = 1 / ((k : ℚ) + 1)) := by
  have hmain : ∀ (y : ℚ) (m : ℕ), y ≠ -1 →
      ∑ i ∈ Finset.range m, ((-1 : ℚ) ^ i) / (i + 1) * binom y i
      = (1 - ((-1 : ℚ) ^ m) * binom y m) / (y + 1) := by
    intro y m hy
    induction m with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
      rw [show binom y ((0:ℕ) : ℤ) = 1 from by rw [show ((0:ℕ):ℤ) = 0 by rfl, binom, if_pos rfl]]
      rw [sub_self, zero_div]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hrec := (binom_properties y 0 ((m : ℤ) + 1)).1 (by omega : ((m : ℤ) + 1) ≠ 0)
      rw [show ((m : ℤ) + 1) - 1 = (m : ℤ) by ring] at hrec
      rw [show (((m : ℤ) + 1 : ℤ) : ℚ) = (m : ℚ) + 1 by push_cast; ring] at hrec
      rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, hrec]
      have hy1 : y + 1 ≠ 0 := by
        intro h
        apply hy
        linarith
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      ring
  have hself : ∀ i : ℕ, binom ((i : ℚ)) (i : ℤ) = 1 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [show ((0:ℕ) : ℤ) = 0 by rfl, binom, if_pos rfl]
    · rw [binom, if_neg (by omega : (i : ℤ) ≠ 0), if_pos (by positivity : (0:ℤ) < (i:ℤ))]
      have hnz : fa ((i : ℚ)) (i : ℤ) 1 ≠ 0 := by
        rw [(fa_self_factorial i).1]
        positivity
      exact div_self hnz
  have hb : ∀ i : ℕ, binom (-1) (i : ℤ) = (-1 : ℚ) ^ i := by
    intro i
    have h := (binom_properties 1 0 (i : ℤ)).2.2.2.2.2.1
    rw [show (-1 : ℚ) = -(1 : ℚ) by ring] at h
    push_cast at h
    rw [show (1 : ℚ) + (i : ℚ) - 1 = (i : ℚ) by ring] at h
    rw [h, hself, mul_one, zpow_natCast]
  refine ⟨?_, hmain x k, ?_⟩
  · intro hx
    subst hx
    apply Finset.sum_congr rfl
    intro i hi
    rw [hb i]
    have h2 : (-1 : ℚ) ^ i * (-1) ^ i = 1 := by
      rw [← mul_pow]
      norm_num
    have hi1 : ((i : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    exact h2
  · have hk : (k : ℚ) ≠ -1 := by
      have h : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      intro h'
      rw [h'] at h
      norm_num at h
    rw [hmain (k : ℚ) (k + 1) hk]
    have hz : binom (k : ℚ) ((k + 1 : ℕ) : ℤ) = 0 :=
      (binom_properties 0 (k : ℤ) ((k + 1 : ℕ) : ℤ)).2.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
    rw [hz, mul_zero, sub_zero]

/-- 26. Theorem: for positive `n`,
`∑_{i=1}^n (-1)^(i-1)/i * binom n i = ∑_{l=1}^n 1/l`. -/
theorem binom_harmonic (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, ((-1 : ℚ) ^ (i - 1)) / (i : ℚ) * binom (n : ℚ) i
      = ∑ l ∈ Finset.Icc 1 n, 1 / (l : ℚ) := by
  -- Auxiliary identity: `∑_{j=0}^{m} (-1)^j/(j+1) binom m j = 1/(m+1)`.
  have hA : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), ((-1 : ℚ) ^ j) / (j + 1) * binom (m : ℚ) j)
      = 1 / (m + 1) := by
    intro m
    have hb : ∀ j : ℕ, binom (m : ℚ) j = ((m.choose j : ℕ) : ℚ) := fun j => binom_nat_eq_choose m j
    simp only [hb]
    have hrow : (∑ k ∈ Finset.range (m + 2), ((-1 : ℚ) ^ k) * (((m + 1).choose k : ℕ) : ℚ))
        = 0 := by
      have h := Int.alternating_sum_range_choose (n := m + 1)
      rw [if_neg (by omega : m + 1 ≠ 0)] at h
      have h' : ((∑ k ∈ Finset.range (m + 2), ((-1) ^ k * (m + 1).choose k : ℤ)) : ℚ) = 0 := by
        exact_mod_cast h
      push_cast at h'
      exact h'
    have hsum : (∑ j ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ j) * (((m + 1).choose (j + 1) : ℕ) : ℚ)) = 1 := by
      rw [Finset.sum_range_succ'] at hrow
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one] at hrow
      have hneg : (∑ j ∈ Finset.range (m + 1),
            ((-1 : ℚ) ^ (j + 1)) * (((m + 1).choose (j + 1) : ℕ) : ℚ))
          = -(∑ j ∈ Finset.range (m + 1),
            ((-1 : ℚ) ^ j) * (((m + 1).choose (j + 1) : ℕ) : ℚ)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [pow_succ]; ring
      linarith
    have hkey : ((m : ℚ) + 1) * (∑ j ∈ Finset.range (m + 1),
          ((-1 : ℚ) ^ j) / (j + 1) * ((m.choose j : ℕ) : ℚ))
        = ∑ j ∈ Finset.range (m + 1),
          ((-1 : ℚ) ^ j) * (((m + 1).choose (j + 1) : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hchoose : ((m : ℚ) + 1) * (m.choose j : ℚ)
          = (((m + 1).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1) := by
        have h2 := congrArg (fun x : ℕ => (x : ℚ)) (Nat.succ_mul_choose_eq m j)
        push_cast at h2
        exact h2
      have e : ((m : ℚ) + 1) * ((-1 : ℚ) ^ j / ((j : ℚ) + 1) * (m.choose j : ℚ))
          = ((-1 : ℚ) ^ j / ((j : ℚ) + 1)) * (((m : ℚ) + 1) * (m.choose j : ℚ)) := by
        ring
      rw [e, hchoose]
      field_simp
      ring
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hfin : ((m : ℚ) + 1) * (∑ j ∈ Finset.range (m + 1),
          ((-1 : ℚ) ^ j) / (j + 1) * ((m.choose j : ℕ) : ℚ)) = 1 := by
      rw [hkey, hsum]
    rw [eq_div_iff hm1]
    rw [mul_comm]
    exact hfin
  -- The identity also holds for `n = 0`; `hn` is part of the requested signature.
  have _ : 1 ≤ n := hn
  have hL : ∀ m : ℕ, (∑ j ∈ Finset.range m, ((-1 : ℚ) ^ j) / (j + 1) * binom (m : ℚ) (j + 1))
      = ∑ l ∈ Finset.Icc 1 m, 1 / (l : ℚ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [show ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 by push_cast; ring]
      have hbmm : binom ((m : ℚ) + 1) ((m : ℤ) + 1) = 1 := by
        rw [show ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) by push_cast; ring,
          show ((m : ℤ) + 1) = (((m + 1 : ℕ)) : ℤ) by push_cast; ring,
          binom_nat_eq_choose, Nat.choose_self]
        norm_num
      have hsplit : (∑ j ∈ Finset.range m,
            ((-1 : ℚ) ^ j) / (j + 1) * binom ((m : ℚ) + 1) (j + 1))
          = (∑ j ∈ Finset.range m, ((-1 : ℚ) ^ j) / (j + 1) * binom (m : ℚ) (j + 1))
            + (∑ j ∈ Finset.range m, ((-1 : ℚ) ^ j) / (j + 1) * binom (m : ℚ) j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hp := (binom_properties (m : ℚ) 0 ((j : ℤ) + 1)).2.2.1
        rw [show ((j : ℤ) + 1) - 1 = (j : ℤ) by ring] at hp
        have hp' : binom ((m : ℚ) + 1) ((j : ℤ) + 1)
            = binom (m : ℚ) ((j : ℤ) + 1) + binom (m : ℚ) j := by linarith
        rw [hp']
        ring
      have hAm : (∑ j ∈ Finset.range m, ((-1 : ℚ) ^ j) / (j + 1) * binom (m : ℚ) j)
          = 1 / (m + 1) - ((-1 : ℚ) ^ m) / (m + 1) := by
        have h := hA m
        rw [Finset.sum_range_succ] at h
        have hbmm' : binom (m : ℚ) ((m : ℕ) : ℤ) = 1 := by
          rw [binom_nat_eq_choose, Nat.choose_self]
          norm_num
        rw [hbmm', mul_one] at h
        linarith
      rw [hsplit, hAm, ih, hbmm, mul_one]
      ring
  have hconv : (∑ i ∈ Finset.Icc 1 n, ((-1 : ℚ) ^ (i - 1)) / (i : ℚ) * binom (n : ℚ) i)
      = ∑ j ∈ Finset.range n, ((-1 : ℚ) ^ j) / (j + 1) * binom (n : ℚ) (j + 1) := by
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from (Finset.Ico_add_one_right_eq_Icc 1 n).symm,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show 1 + j = j + 1 by omega, show j + 1 - 1 = j by omega,
      show ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 by push_cast; ring,
      show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring]
  rw [hconv]
  exact hL n

/-- 27. Theorem: the sum of the squares of the nonzero entries in row `m + 1` of the
triangle is `binom (2m) m`. -/
theorem binom_row_sq_sum (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (binom (m : ℚ) i) ^ 2 = binom (2 * m : ℚ) m := by
  have h : (∑ i ∈ Finset.range (m + 1), (m.choose i) * (m.choose (m - i))) = (2 * m).choose m := by
    rw [show 2 * m = m + m by ring, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => m.choose a * m.choose b)]
  rw [show ∑ i ∈ Finset.range (m + 1), (binom (m : ℚ) i) ^ 2
      = ∑ i ∈ Finset.range (m + 1), (((m.choose i) ^ 2 : ℕ) : ℚ) from
    Finset.sum_congr rfl fun i _ => by rw [binom_nat_eq_choose]; push_cast; ring]
  rw [show binom (2 * (m : ℚ)) (m : ℤ) = ((2 * m).choose m : ℚ) by
    rw [show (2 * (m : ℚ)) = ((2 * m : ℕ) : ℚ) by push_cast; ring, binom_nat_eq_choose]]
  rw [← h, ← Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [pow_two, Nat.choose_symm (by omega : i ≤ m)]

/-- 28. Theorem: for every positive `m`, `binom (2m) m / 2` is a positive integer. -/
theorem binom_central_half (m : ℕ) (hm : 0 < m) :
    ∃ z : ℕ, 0 < z ∧ binom (2 * m : ℚ) m / 2 = (z : ℚ) := by
  rw [show binom (2 * m : ℚ) m = (((2 * m).choose m : ℕ) : ℚ) by
    rw [show (2 * m : ℚ) = ((2 * m : ℕ) : ℚ) by push_cast; ring, binom_nat_eq_choose]]
  have h := Nat.two_dvd_centralBinom_of_one_le hm
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  obtain ⟨z, hz⟩ := h
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  refine ⟨z, by omega, ?_⟩
  rw [hz]
  push_cast
  ring
/-- 29. Theorem: for every `m`, `binom (2m) m / (m + 1)` is a positive integer. -/
theorem binom_central_catalan (m : ℕ) :
    ∃ z : ℕ, 0 < z ∧ binom (2 * m : ℚ) m / ((m : ℚ) + 1) = (z : ℚ) := by
  rw [show binom (2 * m : ℚ) m = (((2 * m).choose m : ℕ) : ℚ) by
    rw [show (2 * m : ℚ) = ((2 * m : ℕ) : ℚ) by push_cast; ring, binom_nat_eq_choose]]
  obtain ⟨z, hz⟩ := Nat.succ_dvd_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at hz
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hzpos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h0 | h
    · rw [h0, mul_zero] at hz
      omega
    · exact h
  refine ⟨z, hzpos, ?_⟩
  rw [hz]
  push_cast
  field_simp

/-- 30. Theorem: with `c m = binom (2m) m / (m + 1)`, `c (m+1) = ∑_{i ≤ m} c i * c (m-i)`. -/
theorem catalan_recurrence (m : ℕ) :
    binom (2 * (m + 1) : ℚ) (m + 1) / ((m : ℚ) + 2)
      = ∑ i ∈ Finset.range (m + 1),
          (binom (2 * i : ℚ) i / ((i : ℚ) + 1)) *
          (binom (2 * (m - i) : ℚ) (m - i) / (((m - i) : ℚ) + 1)) := by
  have hterm : ∀ i : ℕ, binom (2 * i : ℚ) i / ((i : ℚ) + 1) = (catalan i : ℚ) := by
    intro i
    rw [show binom (2 * i : ℚ) i = ((Nat.centralBinom i : ℕ) : ℚ) by
      rw [show (2 * i : ℚ) = ((2 * i : ℕ) : ℚ) by push_cast; ring, binom_nat_eq_choose,
        Nat.centralBinom_eq_two_mul_choose]]
    rw [← Nat.cast_succ, catalan_eq_centralBinom_div,
      Nat.cast_div (Nat.succ_dvd_centralBinom i) (by positivity)]
  have hL : binom (2 * (m + 1) : ℚ) (m + 1) / ((m : ℚ) + 2) = (catalan (m + 1) : ℚ) := by
    rw [show binom (2 * (m + 1) : ℚ) (m + 1) = ((Nat.centralBinom (m + 1) : ℕ) : ℚ) by
      rw [show (2 * (m + 1) : ℚ) = ((2 * (m + 1) : ℕ) : ℚ) by push_cast; ring]
      rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      rw [binom_nat_eq_choose, Nat.centralBinom_eq_two_mul_choose]]
    rw [show ((m : ℚ) + 2) = (((m + 1 : ℕ)) : ℚ) + 1 by push_cast; ring,
      ← Nat.cast_succ, catalan_eq_centralBinom_div,
      Nat.cast_div (Nat.succ_dvd_centralBinom (m + 1)) (by positivity)]
  rw [hL]
  rw [show ∑ i ∈ Finset.range (m + 1),
        (binom (2 * i : ℚ) i / ((i : ℚ) + 1))
        * (binom (2 * (m - i) : ℚ) (m - i) / (((m - i) : ℚ) + 1))
      = ∑ i ∈ Finset.range (m + 1), (catalan i : ℚ) * (catalan (m - i) : ℚ) by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hterm i]
    rw [show binom (2 * (m - i) : ℚ) (m - i) / (((m - i) : ℚ) + 1)
        = binom (2 * ((m - i : ℕ)) : ℚ) ((m - i : ℕ)) / (((m - i : ℕ) : ℚ) + 1) by
      have hq : ((m - i : ℕ) : ℚ) = (m : ℚ) - (i : ℚ) := by
        rw [Nat.cast_sub (by omega : i ≤ m)]
      have hz : ((m - i : ℕ) : ℤ) = (m : ℤ) - (i : ℤ) := by
        rw [Nat.cast_sub (by omega : i ≤ m)]
      rw [hq, hz]]
    rw [hterm (m - i)]]
  rw [show ∑ i ∈ Finset.range (m + 1), (catalan i : ℚ) * (catalan (m - i) : ℚ)
      = ((∑ i ∈ Finset.range (m + 1), catalan i * catalan (m - i) : ℕ) : ℚ) by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    push_cast
    ring]
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => catalan x * catalan y),
    ← catalan_succ']
private lemma central_eq_neg_half : ∀ i : ℕ,
    ((Nat.choose (2*i) i : ℕ) : ℚ) = (-4:ℚ)^i * binom (-1/2) i := by
  intro i
  induction i with
  | zero =>
    rw [Nat.choose_self, pow_zero, one_mul]
    exact (show binom (-1/2) (0:ℤ) = 1 by rw [binom, if_pos rfl]).symm
  | succ i ih =>
    have hrec : binom (-1/2) ((i:ℤ)+1) = binom (-1/2) (i:ℤ) * ((-1/2 : ℚ) - i) / ((i:ℚ)+1) := by
      have h := (binom_properties (-1/2) 0 ((i:ℤ)+1)).1 (by omega : ((i:ℤ)+1) ≠ 0)
      rw [show ((i:ℤ)+1) - 1 = (i:ℤ) by ring] at h
      push_cast at h
      convert h using 2 <;> ring
    have hnat : ((i:ℕ)+1) * Nat.choose (2*(i+1)) (i+1) = 2 * (2*i+1) * Nat.choose (2*i) i := by
      have h := Nat.succ_mul_centralBinom_succ i
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
      rw [show 2*(i+1) = 2*i+2 by ring, show 2*i+2 = 2*(i+1) by ring] at h
      exact h
    have hcast : (((Nat.choose (2*(i+1)) (i+1) : ℕ)) : ℚ)
        = ((Nat.choose (2*i) i : ℕ) : ℚ) * (2*(2*(i:ℚ)+1))/((i:ℚ)+1) := by
      have h1 : ((i:ℚ)+1) * (((Nat.choose (2*(i+1)) (i+1) : ℕ)) : ℚ)
          = 2 * (2*(i:ℚ)+1) * ((Nat.choose (2*i) i : ℕ) : ℚ) := by
        rw [show ((i:ℚ)+1) = ((i+1:ℕ):ℚ) by push_cast; ring, ← Nat.cast_mul, hnat]
        push_cast
        ring
      have hne : ((i:ℚ)+1) ≠ 0 := by positivity
      field_simp
      linarith [h1]
    have hb : binom (-1/2) ↑(i + 1) = binom (-1/2) ↑i * (-1/2 - ↑i) / (↑i + 1) := by
      conv_lhs => rw [show ((i+1:ℕ):ℤ) = (i:ℤ)+1 by push_cast; ring]
      exact hrec
    rw [hcast, ih, hb, pow_succ]
    have hne : ((i:ℚ)+1) ≠ 0 := by positivity
    field_simp
    ring

private lemma binom_neg_one_eq : ∀ m : ℕ, binom (-1) (m:ℤ) = (-1)^m := by
  intro m
  induction m with
  | zero => rw [Nat.cast_zero, binom, if_pos rfl]; norm_num
  | succ k ih =>
    rw [show ((k+1:ℕ):ℤ) = (k:ℤ)+1 by push_cast; ring,
      (binom_properties (-1) 0 ((k:ℤ)+1)).1 (by omega : ((k:ℤ)+1) ≠ 0),
      show ((↑k + 1 - 1 : ℤ)) = (k:ℤ) by ring,
      ih, pow_succ]
    have : ((k:ℚ)+1) ≠ 0 := by positivity
    field_simp
    ring

/-- 31. Theorem: `4 ^ m = ∑_{i ≤ m} binom (2i) i * binom (2(m-i)) (m-i)`. -/
theorem four_pow_eq_sum (m : ℕ) :
    (4 : ℚ) ^ m = ∑ i ∈ Finset.range (m + 1),
      binom (2 * i : ℚ) i * binom (2 * (m - i) : ℚ) (m - i) := by
  have hterm : ∀ i ∈ Finset.range (m + 1),
      binom (2 * (i:ℚ)) i * binom (((m : ℚ) - i) * 2) ((m : ℤ) - i)
      = ((-4:ℚ)^i * binom (-1/2) i) * ((-4)^(m - i) * binom (-1/2) (m - i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← central_eq_neg_half i]
    rw [show ((m : ℤ) - (i : ℤ)) = ((m - i : ℕ) : ℤ) by rw [Nat.cast_sub (by omega : i ≤ m)],
      show ((m : ℚ) - i) * 2 = (2 * ((m - i : ℕ) : ℚ)) by
        rw [show ((m : ℚ) - i) = ((m - i : ℕ) : ℚ) by rw [Nat.cast_sub (by omega : i ≤ m)]]; ring]
    rw [← central_eq_neg_half (m - i)]
    rw [show ((2 * (i:ℚ)) : ℚ) = ((2 * i : ℕ) : ℚ) by push_cast; ring]
    congr 1
    · exact binom_nat_eq_choose (2 * i) i
    · convert binom_nat_eq_choose (2 * (m - i)) (m - i) using 2 <;> push_cast <;> ring
  have hsum : (∑ i ∈ Finset.range (m + 1),
      ((-4:ℚ)^i * binom (-1/2) i) * ((-4)^(m - i) * binom (-1/2) (m - i)))
      = ∑ i ∈ Finset.range (m + 1),
        ((binom (-1/2) (m - i) * binom (-1/2) i) * ((-4)^m)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hpow : (-4:ℚ)^i * (-4)^(m - i) = (-4)^m := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    calc (-4:ℚ)^i * binom (-1/2) i * ((-4)^(m - i) * binom (-1/2) (m - i))
        = ((-4)^i * (-4)^(m - i)) * (binom (-1/2) i * binom (-1/2) (m - i)) := by ring
      _ = binom (-1/2) (m - i) * binom (-1/2) i * (-4)^m := by rw [hpow]; ring
  rw [show (∑ i ∈ Finset.range (m + 1),
      binom (2 * i : ℚ) i * binom (2 * (m - i) : ℚ) (m - i))
      = ∑ i ∈ Finset.range (m + 1),
        binom (2 * (i:ℚ)) i * binom (((m : ℚ) - i) * 2) ((m : ℤ) - i) by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show ((m : ℚ) - i) * 2 = (2 * ((m : ℚ) - i)) by ring]]
  rw [Finset.sum_congr rfl hterm, hsum]
  rw [← Finset.sum_mul]
  rw [← binom_add (-1/2) (-1/2) m]
  rw [show (-1/2 : ℚ) + -1/2 = -1 by ring]
  rw [binom_neg_one_eq m]
  rw [show (-4:ℚ) = (-1)*4 by ring, mul_pow]
  rw [show (-1:ℚ)^m * ((-1)^m * 4^m) = ((-1)*(-1))^m * 4^m by rw [mul_pow, mul_assoc, ← mul_pow]]
  rw [show (-1:ℚ)*(-1) = 1 by ring, one_pow, one_mul]

/-- 32. Theorem: the hockey-stick sums `∑_{i < k} binom i n = binom k (n+1)` and
`∑_{i < k} binom (n+i) n = binom (n+k) (n+1)`. -/
theorem binom_hockey_stick (n k : ℕ) :
    (∑ i ∈ Finset.range k, binom (i : ℚ) n = binom (k : ℚ) ((n : ℤ) + 1)) ∧
    (∑ i ∈ Finset.range k, binom ((n + i : ℕ) : ℚ) n = binom ((n + k : ℕ) : ℚ) ((n : ℤ) + 1)) := by
  constructor
  · rw [show ∑ i ∈ Finset.range k, binom (i : ℚ) n = ∑ i ∈ Finset.range k, ((i.choose n : ℕ) : ℚ) from
      Finset.sum_congr rfl fun i _ => binom_nat_eq_choose i n]
    rw [← Nat.cast_sum, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [binom_nat_eq_choose, Nat.cast_inj]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
  · rw [show ∑ i ∈ Finset.range k, binom ((n + i : ℕ) : ℚ) n
        = ∑ i ∈ Finset.range k, (((n + i).choose n : ℕ) : ℚ) from
      Finset.sum_congr rfl fun i _ => binom_nat_eq_choose _ _]
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [← Nat.cast_sum, binom_nat_eq_choose, Nat.cast_inj]
    induction k with
    | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show n + (k + 1) = (n + k) + 1 by omega,
        show (n + k) + 1 = (n + k).succ by omega, show n + 1 = n.succ by omega,
        Nat.choose_succ_succ]
      ring

/- Auxiliary lemmas for the diagonal sum. -/
private lemma binom_zero (x : ℚ) : binom x 0 = 1 := by rw [binom, if_pos rfl]

private lemma binom_neg_one (x : ℚ) : binom x (-1) = 0 := by
  rw [binom, if_neg (by norm_num : (-1:ℤ) ≠ 0), if_neg (by norm_num : ¬ (0:ℤ) < -1)]

/-- 33. Theorem: the diagonal sum `∑_{j < k} binom (m+j) j = binom (m+k) (k-1)`. -/
theorem binom_diagonal_sum (m k : ℕ) :
    ∑ j ∈ Finset.range k, binom ((m + j : ℕ) : ℚ) j = binom ((m + k : ℕ) : ℚ) ((k : ℤ) - 1) := by
  induction k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, show ((0:ℕ):ℤ) - 1 = -1 by omega, binom_neg_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [Nat.add_zero, show ((0:ℕ):ℤ) - 1 = -1 by omega, show ((1:ℕ):ℤ) - 1 = 0 by omega,
        binom_neg_one]
      simp [binom_zero]
    · have hk' : ((k:ℤ) - 1) = ((k-1:ℕ):ℤ) := by omega
      rw [show ((k+1:ℕ):ℤ) - 1 = k by omega, hk',
        show m + (k + 1) = (m + k) + 1 by omega]
      rw [binom_nat_eq_choose, binom_nat_eq_choose, binom_nat_eq_choose, ← Nat.cast_add]
      congr 1
      rw [show (m+k).choose k = (m+k).choose (k - 1 + 1) by rw [Nat.sub_add_cancel hk]]
      rw [← Nat.choose_succ_succ' (m+k) (k-1)]
      rw [Nat.sub_add_cancel hk]

/-- 34. Theorem: the Fibonacci identity
`∑_{i ≤ m} binom i (m-i) = ((1+√5)/2)^(m+1)/√5 - ((1-√5)/2)^(m+1)/√5`. -/
theorem fibonacci_identity (m : ℕ) :
    ((∑ i ∈ Finset.range (m + 1), binom (i : ℚ) ((m : ℤ) - i) : ℚ) : ℝ)
      = (((1 + Real.sqrt 5) / 2 : ℝ) ^ (m + 1) - ((1 - Real.sqrt 5) / 2 : ℝ) ^ (m + 1))
        / Real.sqrt 5 := by
  have hterm : ∀ i ∈ Finset.range (m + 1), binom (i : ℚ) ((m : ℤ) - i) = (i.choose (m - i) : ℚ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases le_or_lt i m with him | him
    · rw [show ((m : ℤ) - (i : ℤ)) = ((m - i : ℕ) : ℤ) by rw [Nat.cast_sub him]]
      exact binom_nat_eq_choose i (m - i)
    · exact absurd him (by omega)
  rw [Finset.sum_congr rfl hterm]
  have hnat : (∑ i ∈ Finset.range (m + 1), (i.choose (m - i) : ℚ)) = (Nat.fib (m+1) : ℚ) := by
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (x.choose y : ℚ)) m]
    rw [← Nat.cast_sum, ← Nat.fib_succ_eq_sum_choose]
  rw [hnat]
  exact Real.coe_fib_eq (m+1)

/-- 35. Theorem: `binom x k * binom k n = binom x n * binom (x-n) (k-n)`. -/
theorem binom_mul_binom (x : ℚ) (k n : ℤ) :
    binom x k * binom (k : ℚ) n = binom x n * binom (x - (n : ℚ)) (k - n) := by
  have hfa : ∀ z : ℚ, ∀ t : ℕ, fa z (t : ℤ) 1 = ∏ j ∈ Finset.range t, (z - (j : ℚ)) := by
    intro z t
    rw [fa, if_pos (by positivity), Int.toNat_natCast]
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih]
      simp
  have hfact : ∀ t : ℕ, fa (t : ℚ) (t : ℤ) 1 = (t.factorial : ℚ) := by
    intro t
    rw [hfa]
    have h1 : (∏ j ∈ Finset.range t, ((t : ℚ) - (j : ℚ)))
        = ∏ j ∈ Finset.range t, (((j : ℚ) + 1)) := by
      rw [← Finset.prod_range_reflect (fun j : ℕ => ((j : ℚ) + 1)) t]
      apply Finset.prod_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show t - 1 - j = t - (j + 1) by omega, Nat.cast_sub (by omega : j + 1 ≤ t)]
      push_cast
      ring
    rw [h1, show (∏ j ∈ Finset.range t, ((j : ℚ) + 1))
        = ((∏ j ∈ Finset.range t, (j + 1) : ℕ) : ℚ) by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro j hj
      push_cast
      ring]
    rw [Finset.prod_range_add_one_eq_factorial, Nat.cast_factorial]
  have hnat : ∀ (a b c : ℕ), c ≤ b → binom (a : ℚ) (b : ℤ) * binom (b : ℚ) (c : ℤ)
      = binom (a : ℚ) (c : ℤ) * binom ((a - c : ℕ) : ℚ) ((b - c : ℕ) : ℤ) := by
    intro a b c hcb
    rcases le_or_lt b a with hba | hba
    · rw [binom_nat_eq_choose, binom_nat_eq_choose, binom_nat_eq_choose,
        binom_nat_eq_choose]
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul hba hcb]
    · rw [binom_nat_eq_choose, binom_nat_eq_choose, binom_nat_eq_choose,
        binom_nat_eq_choose]
      have h1 : ((a : ℕ).choose b) = 0 := Nat.choose_eq_zero_of_lt hba
      rw [h1]
      rcases le_or_lt c a with hca | hca
      · have h2 : ((a - c : ℕ).choose (b - c)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h2]
        ring
      · rw [show ((a : ℕ).choose c) = 0 by exact Nat.choose_eq_zero_of_lt hca]
        ring
  have hbinom : ∀ (y : ℚ) (t : ℕ), 0 < t →
      binom y (t : ℤ) = fa y (t : ℤ) 1 / (t.factorial : ℚ) := by
    intro y t ht
    rw [binom, if_neg (by omega : (t : ℤ) ≠ 0), if_pos (by exact_mod_cast ht),
      show fa ((t : ℤ) : ℚ) (t : ℤ) 1 = (t.factorial : ℚ) from hfact t]
  have hgen : ∀ (y : ℚ) (q : ℤ), q < 0 → binom y q = 0 := by
    intro y q hq
    rw [binom, if_neg (by omega : q ≠ 0), if_neg (by omega : ¬ (0:ℤ) < q)]
  have hz : ∀ (a : ℕ) (q : ℤ), (a : ℤ) < q → binom (a : ℚ) q = 0 := by
    intro a q hq
    have hq0 : 0 < q := by omega
    obtain ⟨qt, rfl⟩ : ∃ qt : ℕ, q = qt := ⟨q.toNat, by omega⟩
    rw [binom, if_neg (by omega : (qt:ℤ) ≠ 0), if_pos (by omega : (0:ℤ) < qt), hfa, hfa]
    rw [show (∏ j ∈ Finset.range qt, ((a:ℚ) - (j:ℚ))) = 0 from
      Finset.prod_eq_zero (i := a) (Finset.mem_range.mpr (by omega)) (by ring)]
    rw [zero_div]
  rcases lt_trichotomy n 0 with hn | hn | hn
  · rw [show binom (k : ℚ) n = 0 from hgen _ _ hn, mul_zero]
    rw [show binom x n = 0 from hgen _ _ hn, zero_mul]
  · subst hn
    rw [show binom (k : ℚ) 0 = 1 from by rw [binom, if_pos rfl]]
    rw [show binom x 0 = 1 from by rw [binom, if_pos rfl]]
    rw [show k - (0:ℤ) = k by ring]
    rw [show x - ((0:ℤ) : ℚ) = x by norm_num]
    rw [mul_one, one_mul]
  · rcases lt_trichotomy k 0 with hk | hk | hk
    · rw [show binom x k = 0 from hgen _ _ hk, zero_mul]
      rw [show binom (x - (n : ℚ)) (k - n) = 0 from hgen _ _ (by omega), mul_zero]
    · subst hk
      show binom x 0 * binom (↑(0:ℤ)) n = binom x n * binom (x - ↑n) (0 - n)
      rw [show binom x 0 = 1 from by rw [binom, if_pos rfl]]
      rw [show binom (↑(0:ℤ)) n = 0 from hz 0 n (by omega : (0:ℤ) < n)]
      rw [show binom (x - ↑n) (0 - n) = 0 from hgen (x - ↑n) (0 - n) (by omega : (0:ℤ) - n < 0)]
      rw [one_mul, mul_zero]
    · rcases lt_trichotomy (k - n) 0 with hkn | hkn | hkn
      · rw [show binom (x - (n : ℚ)) (k - n) = 0 from hgen _ _ hkn, mul_zero]
        rw [show binom (k : ℚ) n = 0 from by
          obtain ⟨kt, rfl⟩ : ∃ kt : ℕ, k = kt := ⟨k.toNat, by omega⟩
          obtain ⟨nt, rfl⟩ : ∃ nt : ℕ, n = nt := ⟨n.toNat, by omega⟩
          exact hz kt nt (by omega)]
        rw [mul_zero]
      · rw [show binom (x - (n : ℚ)) (k - n) = 1 from by
            rw [show k - n = 0 by omega, binom, if_pos rfl]]
        rw [show binom (k : ℚ) n = 1 from by
          obtain ⟨kt, rfl⟩ : ∃ kt : ℕ, k = kt := ⟨k.toNat, by omega⟩
          obtain ⟨nt, rfl⟩ : ∃ nt : ℕ, n = nt := ⟨n.toNat, by omega⟩
          rw [show ((kt : ℤ) : ℚ) = (kt : ℚ) by push_cast; ring]
          rw [binom_nat_eq_choose]
          rw [show kt = nt by omega, Nat.choose_self]
          norm_num]
        rw [mul_one, mul_one]
        rw [show binom x k = binom x n by rw [show k = n by omega]]
      · obtain ⟨kt, rfl⟩ : ∃ kt : ℕ, k = kt := ⟨k.toNat, by omega⟩
        obtain ⟨nt, rfl⟩ : ∃ nt : ℕ, n = nt := ⟨n.toNat, by omega⟩
        have hkey : fa x (kt : ℤ) 1 = fa x (nt : ℤ) 1 * fa (x - (nt : ℚ)) ((kt - nt : ℕ) : ℤ) 1 := by
          rw [hfa, hfa, hfa]
          rw [show (∏ j ∈ Finset.range kt, (x - (j : ℚ)))
              = ∏ j ∈ Finset.range (nt + (kt - nt)), (x - (j : ℚ)) by
            rw [Nat.add_sub_cancel' (by omega)]]
          rw [Finset.prod_range_add]
          congr 1
          apply Finset.prod_congr rfl
          intro j hj
          push_cast
          ring
        rw [show ((kt : ℤ) : ℚ) = (kt : ℚ) by push_cast; ring,
          show ((nt : ℤ) : ℚ) = (nt : ℚ) by push_cast; ring]
        rw [hbinom x kt (by omega)]
        rw [hbinom (kt : ℚ) nt (by omega)]
        rw [hbinom x nt (by omega)]
        rw [show binom (x - (nt : ℚ)) ((kt : ℤ) - (nt : ℤ))
            = fa (x - (nt : ℚ)) ((kt : ℤ) - (nt : ℤ)) 1 / ↑(kt - nt).factorial from by
          rw [show ((kt : ℤ) - (nt : ℤ)) = (((kt - nt : ℕ)) : ℤ) by omega]
          exact hbinom (x - (nt : ℚ)) (kt - nt) (by omega)]
        rw [hkey]
        have hfs : ((kt.factorial : ℕ) : ℚ)
            = fa (kt : ℚ) (nt : ℤ) 1 * (((kt - nt).factorial : ℕ) : ℚ) := by
          rw [← hfact kt, ← hfact (kt - nt), hfa, hfa, hfa]
          rw [show (∏ j ∈ Finset.range kt, ((kt : ℚ) - (j : ℚ)))
              = ∏ j ∈ Finset.range (nt + (kt - nt)), ((kt : ℚ) - (j : ℚ)) by
            rw [Nat.add_sub_cancel' (by omega)]]
          rw [Finset.prod_range_add]
          congr 1
          apply Finset.prod_congr rfl
          intro j hj
          rw [Nat.cast_sub (by omega : nt ≤ kt)]
          push_cast
          ring
        have h1 : ((kt.factorial : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : ((nt.factorial : ℕ) : ℚ) ≠ 0 := by positivity
        have h3 : (((kt - nt).factorial : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp
        rw [hfs]
        rw [show (((kt - nt : ℕ)) : ℤ) = (kt : ℤ) - (nt : ℤ) by omega]
        ring

/- Auxiliary Fibonacci and weighted diagonal sum lemmas. -/
private lemma binom_diag_fib_range (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), binom (i : ℚ) ((N : ℤ) - i)) = (Nat.fib (N+1) : ℚ) := by
  have hterm : ∀ i ∈ Finset.range (N + 1), binom (i : ℚ) ((N : ℤ) - i) = (i.choose (N - i) : ℚ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases le_or_lt i N with him | him
    · rw [show ((N : ℤ) - (i : ℤ)) = ((N - i : ℕ) : ℤ) by rw [Nat.cast_sub him]]
      exact binom_nat_eq_choose i (N - i)
    · exact absurd him (by omega)
  rw [Finset.sum_congr rfl hterm]
  have hnat : (∑ i ∈ Finset.range (N + 1), (i.choose (N - i) : ℚ)) = (Nat.fib (N+1) : ℚ) := by
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (x.choose y : ℚ)) N]
    rw [← Nat.cast_sum, ← Nat.fib_succ_eq_sum_choose]
  exact hnat

private lemma binom_diag_fib_Icc (m : ℕ) (hm : 0 < m) :
    (∑ i ∈ Finset.Icc 1 m, binom (i : ℚ) ((m : ℤ) - i)) = (Nat.fib (m+1) : ℚ) := by
  have himg : Finset.Icc 1 m = (Finset.range m).image (fun x => x+1) := by
    rw [show Finset.Icc 1 m = Finset.Ico 1 (m+1) by rw [Finset.Ico_add_one_right_eq_Icc]]
    ext i
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨i-1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [himg, Finset.sum_image (by intro a _ b _ h; omega)]
  have hrange : (∑ i ∈ Finset.range (m + 1), binom (i : ℚ) ((m : ℤ) - i))
      = (Nat.fib (m+1) : ℚ) := binom_diag_fib_range m
  rw [Finset.sum_range_succ'] at hrange
  rw [show binom ((0:ℕ) : ℚ) ((m : ℤ) - (0:ℕ)) = 0 by
    rw [show ((m : ℤ) - ((0:ℕ):ℤ)) = (m : ℤ) by ring,
      show binom ((0:ℕ) : ℚ) (m : ℤ) = ((0:ℕ).choose m : ℚ) from binom_nat_eq_choose 0 m,
      Nat.choose_eq_zero_of_lt hm]
    norm_num] at hrange
  rw [add_zero] at hrange
  exact hrange

private lemma weighted_term_eq (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (m : ℚ) / (k : ℚ) * binom (k : ℚ) ((m : ℤ) - k)
      = 2 * binom (k : ℚ) ((m : ℤ) - k) - binom ((k-1 : ℕ) : ℚ) ((m : ℤ) - k) := by
  set t : ℕ := m - k with ht
  have htcast : ((m : ℤ) - (k : ℤ)) = (t : ℤ) := by
    rw [ht, Nat.cast_sub hkm]
  have hk1 : (k : ℤ) ≠ 0 := by omega
  have ht1 : ((t : ℤ) + 1) ≠ 0 := by omega
  -- binom k (t+1) = k/(t+1) * binom (k-1) t
  have hA : binom (k : ℚ) ((t : ℤ) + 1) = (k : ℚ) / ((t : ℚ) + 1) * binom ((k-1 : ℕ) : ℚ) (t : ℤ) := by
    have h := (binom_properties (((k-1 : ℕ) : ℚ)) 0 ((t : ℤ) + 1)).2.1 ht1
    rw [show (((k-1 : ℕ) : ℚ) + 1) = (k : ℚ) by push_cast; rw [Nat.cast_sub hk]; ring] at h
    rw [show (((t : ℤ) + 1 : ℤ) : ℚ) = (t : ℚ) + 1 by push_cast; ring] at h
    rw [show (t : ℤ) + 1 - 1 = (t : ℤ) by ring] at h
    exact h
  have hB : binom (k : ℚ) ((t : ℤ) + 1) = binom (k : ℚ) (t : ℤ) * ((k : ℚ) - t) / ((t : ℚ) + 1) := by
    have h := (binom_properties (k : ℚ) 0 ((t : ℤ) + 1)).1 ht1
    rw [show (((t : ℤ) + 1 : ℤ) : ℚ) = (t : ℚ) + 1 by push_cast; ring] at h
    simpa only [add_sub_cancel_right] using h
  have hkey : binom ((k-1 : ℕ) : ℚ) (t : ℤ) = binom (k : ℚ) (t : ℤ) * ((k : ℚ) - t) / (k : ℚ) := by
    have h := hA
    rw [hB] at h
    field_simp at h ⊢
    linarith [h]
  rw [htcast, hkey]
  have hkm' : (k : ℚ) ≠ 0 := by positivity
  have hmk : (m : ℚ) = (k : ℚ) + t := by rw [ht]; push_cast; rw [Nat.cast_sub hkm]; ring
  rw [hmk]
  field_simp
  ring


/-- 36. Theorem: the weighted descending diagonal sum
`∑_{1 ≤ i ≤ m} m/i * binom i (m-i) = ((1+√5)/2)^m + ((1-√5)/2)^m`. -/
theorem fib_weighted_diagonal (m : ℕ) (hm : 0 < m) :
    ((∑ i ∈ Finset.Icc 1 m, (m : ℚ) / (i : ℚ) * binom (i : ℚ) ((m : ℤ) - i) : ℚ) : ℝ)
      = ((1 + Real.sqrt 5) / 2 : ℝ) ^ m + ((1 - Real.sqrt 5) / 2 : ℝ) ^ m := by
  have himg : Finset.Icc 1 m = (Finset.range m).image (fun x => x+1) := by
    rw [show Finset.Icc 1 m = Finset.Ico 1 (m+1) by rw [Finset.Ico_add_one_right_eq_Icc]]
    ext i
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨i-1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  have hsum : (∑ i ∈ Finset.Icc 1 m, (m : ℚ) / (i : ℚ) * binom (i : ℚ) ((m : ℤ) - i))
      = 2 * (Nat.fib (m+1) : ℚ) - (Nat.fib m : ℚ) := by
    have h1 : (∑ i ∈ Finset.Icc 1 m, binom (i : ℚ) ((m : ℤ) - i)) = (Nat.fib (m+1) : ℚ) :=
      binom_diag_fib_Icc m hm
    have h2 : (∑ i ∈ Finset.Icc 1 m, binom ((i-1 : ℕ) : ℚ) ((m : ℤ) - i)) = (Nat.fib m : ℚ) := by
      rw [himg, Finset.sum_image (by intro a _ b _ h; omega)]
      have h := binom_diag_fib_range (m-1)
      rw [show m - 1 + 1 = m by omega] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro j hj
      rw [show (j + 1 - 1 : ℕ) = j by omega]
      congr 1
      omega
    rw [show 2 * (Nat.fib (m+1) : ℚ) - (Nat.fib m : ℚ)
        = ∑ i ∈ Finset.Icc 1 m, (2 * binom (i : ℚ) ((m : ℤ) - i) - binom ((i-1 : ℕ) : ℚ) ((m : ℤ) - i)) from by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact weighted_term_eq m i hi.1 hi.2
  have hreal : ((2 * (Nat.fib (m+1) : ℚ) - (Nat.fib m : ℚ) : ℚ) : ℝ)
      = ((1 + Real.sqrt 5) / 2 : ℝ) ^ m + ((1 - Real.sqrt 5) / 2 : ℝ) ^ m := by
    push_cast
    rw [Real.coe_fib_eq (m+1), Real.coe_fib_eq m]
    have hφ : goldenRatio = ((1 + Real.sqrt 5) / 2 : ℝ) := rfl
    have hψ : goldenConj = ((1 - Real.sqrt 5) / 2 : ℝ) := rfl
    rw [← hφ, ← hψ]
    have hne : Real.sqrt 5 ≠ 0 := by positivity
    have hkey : 2 * (goldenRatio ^ (m+1) - goldenConj ^ (m+1))
        - (goldenRatio ^ m - goldenConj ^ m) = (goldenRatio ^ m + goldenConj ^ m) * Real.sqrt 5 := by
      have h1 : 2 * goldenRatio - 1 = Real.sqrt 5 := by
        linarith [gold_add_goldConj, gold_sub_goldConj]
      have h2 : 2 * goldenConj - 1 = -Real.sqrt 5 := by
        linarith [gold_add_goldConj, gold_sub_goldConj]
      rw [pow_succ', pow_succ']
      rw [show 2 * (goldenRatio * goldenRatio ^ m - goldenConj * goldenConj ^ m)
          - (goldenRatio ^ m - goldenConj ^ m)
          = (2 * goldenRatio - 1) * goldenRatio ^ m - (2 * goldenConj - 1) * goldenConj ^ m by ring]
      rw [h1, h2]
      ring
    rw [show 2 * ((goldenRatio ^ (m+1) - goldenConj ^ (m+1)) / Real.sqrt 5)
        - (goldenRatio ^ m - goldenConj ^ m) / Real.sqrt 5
        = (2 * (goldenRatio ^ (m+1) - goldenConj ^ (m+1))
          - (goldenRatio ^ m - goldenConj ^ m)) / Real.sqrt 5 by
      field_simp
      ring]
    rw [hkey, mul_div_cancel_right₀ _ hne]
  rw [show ((∑ i ∈ Finset.Icc 1 m, (m : ℚ) / (i : ℚ) * binom (i : ℚ) ((m : ℤ) - i) : ℚ) : ℝ)
      = ((2 * (Nat.fib (m+1) : ℚ) - (Nat.fib m : ℚ) : ℚ) : ℝ) from by rw [hsum]]
  exact hreal
/- Auxiliary lemmas for the falling-factorial convolution. -/
private lemma fa_conv_gen (x y h : ℚ) (m : ℕ) :
    fa (x + y) (m : ℤ) h
      = ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℚ) * (fa x ((m : ℤ) - i) h * fa y (i : ℤ) h) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    simp [fa_zero]
  | succ m ih =>
    rw [show fa (x + y) (((m+1:ℕ)) : ℤ) h = fa (x + y) (m : ℤ) h * (x + y - (m : ℚ) * h) by
      rw [show ((((m+1:ℕ)) : ℤ)) = (m : ℤ) + 1 by push_cast; ring, fa_succ_rec]]
    rw [ih, Finset.sum_mul]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        (Nat.choose m i : ℚ) * (fa x ((m : ℤ) - (i : ℤ)) h * fa y (i : ℤ) h)
            * (x + y - (m : ℚ) * h)
        = (Nat.choose m i : ℚ) * (fa x ((((m+1:ℕ)) : ℤ) - (i : ℤ)) h * fa y (i : ℤ) h)
          + (Nat.choose m i : ℚ) * (fa x ((m : ℤ) - (i : ℤ)) h * fa y (((i+1:ℕ)) : ℤ) h) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have him : i ≤ m := by omega
      have h1 : fa x ((((m+1:ℕ)) : ℤ) - (i : ℤ)) h
          = fa x ((m : ℤ) - (i : ℤ)) h * (x - ((m - i : ℕ) : ℚ) * h) := by
        rw [show ((((m+1:ℕ)) : ℤ) - (i : ℤ)) = (((m-i)+1 : ℕ) : ℤ) by push_cast; omega]
        rw [show (((m-i)+1 : ℕ) : ℤ) = ((m-i : ℕ) : ℤ) + 1 by push_cast; ring, fa_succ_rec]
        rw [show ((m:ℤ) - (i:ℤ)) = ((m-i:ℕ):ℤ) by rw [Nat.cast_sub him]]
      have h2 : fa y (((i+1:ℕ)) : ℤ) h = fa y (i : ℤ) h * (y - i * h) := by
        rw [show (((i+1:ℕ)) : ℤ) = (i:ℤ)+1 by push_cast; ring, fa_succ_rec]
      rw [h1, h2]
      have hcast : ((m - i : ℕ) : ℚ) = (m : ℚ) - i := by rw [Nat.cast_sub him]
      rw [hcast]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hV : (∑ j ∈ Finset.range (m + 1),
        (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h))
        = (∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℚ) * (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j : ℤ) h))
          - fa x (((m+1:ℕ)) : ℤ) h := by
      have hsplit := Finset.sum_range_succ'
        (fun j => (Nat.choose m j : ℚ) * (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j : ℤ) h)) m
      rw [hsplit]
      have hF0 : (Nat.choose m 0 : ℚ) *
          (fa x ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) h * fa y ((0:ℕ):ℤ) h)
          = fa x (((m+1:ℕ)) : ℤ) h := by
        rw [Nat.choose_zero_right]
        rw [show ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) = ((m+1:ℕ):ℤ) by ring]
        rw [show ((0:ℕ):ℤ) = (0:ℤ) by rfl, fa_zero]
        norm_num
      rw [hF0]
      have hleft : (∑ j ∈ Finset.range (m + 1),
          (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h))
          = ∑ j ∈ Finset.range m,
            (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h) := by
        rw [Finset.sum_range_succ]
        rw [show (Nat.choose m (m+1) : ℚ) = 0 by rw [Nat.choose_eq_zero_of_lt (by omega)]; norm_num]
        ring
      rw [hleft]
      have hcastj : ∀ j ∈ Finset.range m,
          (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)
          = (Nat.choose m (j+1) : ℚ) *
            (fa x ((((m+1:ℕ)) : ℤ) - ((j+1:ℕ) : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h) := by
        intro j hj
        rw [show (((m+1:ℕ)) : ℤ) - ((j+1:ℕ) : ℤ) = ((m : ℤ) - (j : ℤ)) by push_cast; ring]
      rw [Finset.sum_congr rfl hcastj]
      ring
    have htarget : (∑ j ∈ Finset.range (m + 1 + 1),
        (Nat.choose (m+1) j : ℚ) * (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j : ℤ) h))
        = fa x (((m+1:ℕ)) : ℤ) h
          + (∑ j ∈ Finset.range (m + 1),
              (Nat.choose m j : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h))
          + (∑ j ∈ Finset.range (m + 1),
              (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)) := by
      rw [Finset.sum_range_succ']
      have hf0 : (Nat.choose (m+1) 0 : ℚ) *
          (fa x ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) h * fa y ((0:ℕ):ℤ) h)
          = fa x (((m+1:ℕ)) : ℤ) h := by
        rw [Nat.choose_zero_right]
        rw [show ((((m+1:ℕ)) : ℤ) - ((0:ℕ):ℤ)) = ((m+1:ℕ):ℤ) by ring]
        rw [show ((0:ℕ):ℤ) = (0:ℤ) by rfl, fa_zero]
        norm_num
      rw [hf0]
      have hcongr : ∀ j ∈ Finset.range (m + 1),
          (fun j => (Nat.choose (m+1) j : ℚ) *
            (fa x ((((m+1:ℕ)) : ℤ) - (j : ℤ)) h * fa y (j : ℤ) h)) (j+1)
          = (Nat.choose m j : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)
            + (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hjm : j ≤ m := by omega
        show (Nat.choose (m+1) (j+1) : ℚ) *
            (fa x ((((m+1:ℕ)) : ℤ) - ((j+1:ℕ) : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)
          = (Nat.choose m j : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)
            + (Nat.choose m (j+1) : ℚ) * (fa x ((m : ℤ) - (j : ℤ)) h * fa y (((j+1:ℕ)) : ℤ) h)
        rw [show (m+1).choose (j+1) = m.choose j + m.choose (j+1) from Nat.choose_succ_succ' m j,
          Nat.cast_add]
        rw [show (((m+1:ℕ)) : ℤ) - ((j+1:ℕ) : ℤ) = ((m : ℤ) - (j : ℤ)) by push_cast; ring]
        ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
      ring
    rw [htarget, hV]
    ring

private lemma binom_shift_conv (x y h : ℚ) (n m : ℕ) (hnm : n ≤ m) :
    (∑ k ∈ Finset.range (m + 1),
        binom ((m : ℚ) - n) ((k : ℤ) - n) * (fa x ((m : ℤ) - k) h * fa y ((k : ℤ) - n) h))
      = ∑ i ∈ Finset.range (m + 1 - n),
        binom ((m : ℚ) - n) (i : ℤ) * (fa x (((m : ℤ) - n) - i) h * fa y (i : ℤ) h) := by
  have hz : ∀ (z : ℚ) (q : ℤ), q < 0 → binom z q = 0 := by
    intro z q hq
    rw [binom, if_neg (by omega), if_neg (by omega)]
  have hthis := Finset.sum_range_add (fun k => binom ((m : ℚ) - n) ((k : ℤ) - n)
    * (fa x ((m : ℤ) - k) h * fa y ((k : ℤ) - n) h)) n (m + 1 - n)
  rw [show n + (m + 1 - n) = m + 1 by omega] at hthis
  rw [hthis]
  have h0 : (∑ k ∈ Finset.range n,
      binom ((m : ℚ) - n) ((k : ℤ) - n) * (fa x ((m : ℤ) - k) h * fa y ((k : ℤ) - n) h)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hz ((m : ℚ) - n) ((k : ℤ) - n) (by omega)]
    ring
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hin : i ≤ m - n := by omega
  rw [show ((n + i : ℕ) : ℤ) - (n : ℤ) = (i : ℤ) by push_cast; ring]
  rw [show ((m : ℤ) - ((n + i : ℕ) : ℤ)) = ((m : ℤ) - n) - (i : ℤ) by push_cast; ring]

private lemma fa_convolution_aux (x y h : ℚ) (m n : ℕ) :
    (∑ k ∈ Finset.range (m + 1),
        binom (m : ℚ) k * fa x ((m : ℤ) - k) h * binom (k : ℚ) n * fa y ((k : ℤ) - n) h)
      = binom (m : ℚ) n * fa (x + y) ((m : ℤ) - n) h := by
  have hz : ∀ (z : ℚ) (q : ℤ), q < 0 → binom z q = 0 := by
    intro z q hq
    rw [binom, if_neg (by omega), if_neg (by omega)]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      binom (m : ℚ) k * fa x ((m : ℤ) - k) h * binom (k : ℚ) n * fa y ((k : ℤ) - n) h
      = binom (m : ℚ) n * (binom ((m : ℚ) - n) ((k : ℤ) - n)
          * (fa x ((m : ℤ) - k) h * fa y ((k : ℤ) - n) h)) := by
    intro k hk
    have hb : binom (m : ℚ) (k : ℤ) * binom (k : ℚ) n
        = binom (m : ℚ) n * binom ((m : ℚ) - n) ((k : ℤ) - n) := by
      have h := binom_mul_binom (m : ℚ) (k : ℤ) (n : ℤ)
      rwa [show (((k : ℤ)) : ℚ) = (k : ℚ) by push_cast; ring,
        show ((n : ℤ)) = (n : ℕ) by rfl] at h
    rw [show binom (m : ℚ) k * fa x ((m : ℤ) - k) h * binom (k : ℚ) n * fa y ((k : ℤ) - n) h
        = (binom (m : ℚ) (k : ℤ) * binom (k : ℚ) n)
          * (fa x ((m : ℤ) - k) h * fa y ((k : ℤ) - n) h) from by ring, hb]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rcases le_or_lt n m with hnm | hmn
  · rw [binom_shift_conv x y h n m hnm]
    have hconv := fa_conv_gen x y h (m - n)
    rw [show ((m : ℤ) - (n : ℤ)) = (((m - n : ℕ)) : ℤ) by rw [Nat.cast_sub hnm]]
    rw [hconv]
    rw [show m + 1 - n = (m - n) + 1 by omega]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show binom ((m : ℚ) - n) (i : ℤ) = ((m - n).choose i : ℚ) from by
      rw [show ((m : ℚ) - n) = ((m - n : ℕ) : ℚ) by rw [Nat.cast_sub hnm]]
      exact binom_nat_eq_choose (m - n) i]
  · have h0 : (∑ k ∈ Finset.range (m + 1),
        binom ((m : ℚ) - n) ((k : ℤ) - n) * (fa x ((m : ℤ) - k) h * fa y ((k : ℤ) - n) h)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hz ((m : ℚ) - n) ((k : ℤ) - n) (by omega)]
      ring
    rw [h0]
    rw [show fa (x + y) ((m : ℤ) - (n : ℤ)) h = 0 from by
      rw [fa, if_neg (by omega)]] 

/-- 37. Theorem: the convolution
`∑_{k ≤ m} binom m k * fa x (m-k) h * binom k n * fa y (k-n) h
  = binom m n * fa (x+y) (m-n) h`. -/
theorem fa_convolution (x y h : ℚ) (m n : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        binom (m : ℚ) k * fa x ((m : ℤ) - k) h * binom (k : ℚ) n * fa y ((k : ℤ) - n) h
      = binom (m : ℚ) n * fa (x + y) ((m : ℤ) - n) h :=
  fa_convolution_aux x y h m n

/-! ## Pascal-type matrices -/

/-- Auxiliary: the lower-triangular Pascal matrix `[P]_{i,j} = binom i j`. -/
noncomputable def PmatFalling (s : ℕ) : Matrix (Fin s) (Fin s) ℚ := fun i j => binom (i : ℚ) (j : ℤ)

/-- Auxiliary: the signed Pascal matrix `[Q]_{i,j} = (-1)^(i-j) binom i j`. -/
noncomputable def QmatFalling (s : ℕ) : Matrix (Fin s) (Fin s) ℚ :=
  fun i j => ((-1 : ℚ) ^ ((i : ℤ) - (j : ℤ))) * binom (i : ℚ) (j : ℤ)

/-- Auxiliary: the diagonal sign matrix `[D]_{i,j} = (-1)^j [1]_{i,j}`. -/
noncomputable def Dmat (s : ℕ) : Matrix (Fin s) (Fin s) ℚ :=
  fun i j => if i = j then (-1 : ℚ) ^ (j : ℕ) else 0

/-- Auxiliary: the matrix `T(x;h;s)` with `[T]_{i,j} = binom i j * fa x (i-j) h`. -/
noncomputable def TmatFalling (h : ℚ) (s : ℕ) (x : ℚ) : Matrix (Fin s) (Fin s) ℚ :=
  fun i j => binom (i : ℚ) (j : ℤ) * fa x ((i : ℤ) - (j : ℤ)) h

/-- Auxiliary: the matrix `P(s;t₀)` with `[P]_{i,j} = binom (i+t₀) j`. -/
noncomputable def Pst (s : ℕ) (t0 : ℚ) : Matrix (Fin s) (Fin s) ℚ :=
  fun i j => binom ((i : ℚ) + t0) (j : ℤ)

private lemma tfa_eq_prod (x h : ℚ) (n : ℕ) :
    fa x (n : ℤ) h = ∏ k ∈ Finset.range n, (x - (k : ℚ) * h) := by
  rw [fa, if_pos (by positivity), Int.toNat_natCast]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]

private lemma tfa_zero (x h : ℚ) : fa x 0 h = 1 := by
  rw [fa, if_pos (by norm_num : (0:ℤ) ≤ 0), show (0:ℤ).toNat = 0 from rfl, Nat.rec_zero]

private lemma tfa_zero_of_pos (h : ℚ) (n : ℤ) (hn : 0 < n) : fa 0 n h = 0 := by
  have hN : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [hN, tfa_eq_prod]
  have hpos : 0 < n.toNat := by omega
  exact Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr hpos) (by simp)

private lemma tbin_lt (i j : ℕ) (hij : i < j) : binom (i : ℚ) (j : ℤ) = 0 :=
  (binom_properties 0 (i : ℤ) (j : ℤ)).2.2.2.2.2.2.2.2.2.1 (by positivity) (by omega)

private lemma tbin_diag (i : ℕ) : binom (i : ℚ) (i : ℤ) = 1 := by
  have h := (binom_properties (i : ℚ) (i : ℤ) 0).2.2.2.2.2.2.2.2.2.2 (by omega : (0 : ℤ) ≤ (i : ℤ))
  rw [sub_zero] at h
  exact h.symm.trans (by rw [binom, if_pos rfl])

/-- 38. Theorem: for `T(x;h;s)`: it is lower triangular, `det T = 1`, `T(x) T(y) = T(x+y)`,
and `T(0) = I`. -/
theorem TmatFalling_properties (h x y : ℚ) (s : ℕ) (hs : 0 < s) :
    (∀ i j : Fin s, i < j → TmatFalling h s x i j = 0) ∧
    (TmatFalling h s x).det = 1 ∧
    TmatFalling h s x * TmatFalling h s y = TmatFalling h s (x + y) ∧
    TmatFalling h s 0 = 1 := by
  have := hs
  have htri : ∀ i j : Fin s, i < j → TmatFalling h s x i j = 0 := by
    intro i j hij
    simp only [TmatFalling]
    exact mul_eq_zero_of_left (tbin_lt (i : ℕ) (j : ℕ) (by exact_mod_cast hij)) _
  have htriD : (TmatFalling h s x).BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact htri i j hij
  have hdet : (TmatFalling h s x).det = 1 := by
    rw [Matrix.det_of_lowerTriangular (TmatFalling h s x) htriD]
    apply Finset.prod_eq_one
    intro i _
    simp only [TmatFalling]
    rw [tbin_diag (i : ℕ), show ((i : ℤ) - (i : ℤ)) = 0 by ring, tfa_zero]
    ring
  have hmul : TmatFalling h s x * TmatFalling h s y = TmatFalling h s (x + y) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
    have hterm : ∀ k ∈ Finset.range s,
        (if hk : k < s then TmatFalling h s x i ⟨k, hk⟩ * TmatFalling h s y ⟨k, hk⟩ j else 0)
        = binom (i : ℚ) (k : ℤ) * fa x ((i : ℤ) - (k : ℤ)) h
          * binom (k : ℚ) (j : ℤ) * fa y ((k : ℤ) - (j : ℤ)) h := by
      intro k hk
      rw [dif_pos (Finset.mem_range.mp hk)]
      simp only [TmatFalling, Fin.val_mk]
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_subset (show Finset.range ((i : ℕ) + 1) ⊆ Finset.range s from by
      intro k hk
      rw [Finset.mem_range] at hk ⊢
      have := i.isLt
      omega)]
    · rw [fa_convolution]
      simp only [TmatFalling]
    · intro k hk hk'
      rw [Finset.mem_range] at hk hk'
      have hki : (i : ℕ) < k := by
        simp only [Finset.mem_range, not_lt] at hk'
        omega
      rw [tbin_lt (i : ℕ) k hki]
      ring
  have hone : TmatFalling h s 0 = 1 := by
    ext i j
    simp only [TmatFalling, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [tbin_diag (i : ℕ), show ((i : ℤ) - (i : ℤ)) = 0 by ring, tfa_zero]
      simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      rw [if_neg hij]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [tbin_lt (i : ℕ) (j : ℕ) hlt]
        ring
      · rw [tfa_zero_of_pos h ((i : ℤ) - (j : ℤ)) (by omega)]
        ring
  exact ⟨htri, hdet, hmul, hone⟩

/- Auxiliary alternating binomial sum lemmas for `P Q = Q P = 1`. -/
private lemma alt_choose_sum (i j : ℕ) :
    (∑ k ∈ Finset.range (i + 1),
        ((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ))) * binom (i : ℚ) (k : ℤ) * binom (k : ℚ) (j : ℤ))
      = if i = j then 1 else 0 := by
  have hcast : ∀ (k j : ℕ), k < j → ((k : ℤ) - (j : ℤ)) < 0 := by
    intro k j hkj
    omega
  have hneg0 : ∀ (x : ℚ) (q : ℤ), q < 0 → binom x q = 0 := by
    intro x q hq
    rw [binom, if_neg (by omega), if_neg (by omega)]
  have hbin : ∀ k : ℕ, binom (i : ℚ) (k : ℤ) * binom (k : ℚ) (j : ℤ)
      = binom (i : ℚ) (j : ℤ) * binom ((i : ℚ) - j) ((k : ℤ) - j) := by
    intro k
    have h := binom_mul_binom (i : ℚ) (k : ℤ) (j : ℤ)
    simpa using h
  have hterm : ∀ k ∈ Finset.range (i + 1),
      ((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ))) * binom (i : ℚ) (k : ℤ) * binom (k : ℚ) (j : ℤ)
      = binom (i : ℚ) (j : ℤ) *
          (((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ))) * binom ((i : ℚ) - j) ((k : ℤ) - j)) := by
    intro k hk
    rw [mul_assoc,
      show binom (i : ℚ) (k : ℤ) * binom (k : ℚ) (j : ℤ)
        = binom (i : ℚ) (j : ℤ) * binom ((i : ℚ) - j) ((k : ℤ) - j) from hbin k]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hfin : (∑ k ∈ Finset.range (i + 1),
      ((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ))) * binom ((i : ℚ) - j) ((k : ℤ) - j))
      = if i = j then 1 else 0 := by
    rcases lt_or_ge i j with hij | hji
    · have hzero : ∀ k ∈ Finset.range (i + 1),
          ((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ))) * binom ((i : ℚ) - j) ((k : ℤ) - j) = 0 := by
        intro k hk
        have hkj : k < j := by
          rw [Finset.mem_range] at hk
          omega
        rw [hneg0 ((i : ℚ) - j) ((k : ℤ) - j) (hcast k j hkj), mul_zero]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, if_neg (by omega : i ≠ j)]
    · have hdrop : ∀ k ∈ Finset.range (i + 1), k < j →
          ((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ))) * binom ((i : ℚ) - j) ((k : ℤ) - j) = 0 := by
        intro k hk hkj
        rw [hneg0 ((i : ℚ) - j) ((k : ℤ) - j) (hcast k j hkj), mul_zero]
      have hsplit : (∑ k ∈ Finset.range (i + 1),
          ((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ))) * binom ((i : ℚ) - j) ((k : ℤ) - j))
          = ∑ t ∈ Finset.range (i + 1 - j),
            ((-1 : ℚ) ^ t) * binom ((i - j : ℕ) : ℚ) (t : ℤ) := by
        have hthis := Finset.sum_range_add (fun k => ((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ)))
          * binom ((i : ℚ) - j) ((k : ℤ) - j)) j (i + 1 - j)
        rw [show j + (i + 1 - j) = i + 1 by omega] at hthis
        rw [hthis]
        have h0 : (∑ k ∈ Finset.range j,
            ((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ))) * binom ((i : ℚ) - j) ((k : ℤ) - j)) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hkj : k < j := Finset.mem_range.mp hk
          exact hdrop k (Finset.mem_range.mpr (by omega)) hkj
        rw [h0, zero_add]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_range] at ht
        rw [show ((j + t : ℕ) : ℤ) - (j : ℤ) = (t : ℤ) by push_cast; ring]
        rw [show ((i : ℚ) - j) = ((i - j : ℕ) : ℚ) by rw [Nat.cast_sub hji]]
        simp only [zpow_natCast]
      rw [hsplit]
      rcases eq_or_lt_of_le hji with heq | hlt
      · rw [← heq, if_pos rfl]
        rw [show j + 1 - j = 1 by omega, Finset.range_one, Finset.sum_singleton]
        rw [show ((0:ℕ):ℤ) = 0 by rfl, binom, if_pos rfl]
        norm_num
      · rw [if_neg (by omega : i ≠ j)]
        have hk1 : 1 ≤ i - j := by omega
        have h := (binom_alternating_sum ((i - j : ℕ) : ℚ) (i - j)).2.2 hk1
        rw [show i + 1 - j = (i - j) + 1 by omega]
        exact h
  rw [hfin]
  rcases eq_or_ne i j with h | h
  · rw [if_pos h, mul_one, h]
    have h1 := (binom_properties (j : ℚ) (j : ℤ) 0).2.2.2.2.2.2.2.2.2.2 (by omega)
    rw [show (j : ℤ) - 0 = (j : ℤ) by ring] at h1
    exact h1.symm
  · rw [if_neg h, mul_zero]

private lemma alt_choose_sum' (i j s : ℕ) (hs : i < s) :
    (∑ k ∈ Finset.range s,
        ((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ))) * binom (i : ℚ) (k : ℤ) * binom (k : ℚ) (j : ℤ))
      = if i = j then 1 else 0 := by
  rw [← alt_choose_sum i j]
  rw [← Finset.sum_subset (show Finset.range (i + 1) ⊆ Finset.range s from by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega)]
  intro k hk hk'
  rw [Finset.mem_range] at hk hk'
  rw [show binom (i : ℚ) (k : ℤ) = 0 from
    (binom_properties 0 (i : ℤ) (k : ℤ)).2.2.2.2.2.2.2.2.2.1 (by positivity) (by omega)]
  ring

private theorem pmat_qmat_dmat_aux (s : ℕ) (hs : 0 < s) :
    PmatFalling s * QmatFalling s = 1 ∧ QmatFalling s * PmatFalling s = 1 ∧
    (PmatFalling s).det = 1 ∧ (QmatFalling s).det = 1 ∧
    Dmat s * Dmat s = 1 ∧ QmatFalling s = Dmat s * PmatFalling s * Dmat s := by
  have hPQ : PmatFalling s * QmatFalling s = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_fin_eq_sum_range]
    have hterm : ∀ k ∈ Finset.range s,
        (if h : k < s then PmatFalling s i ⟨k, h⟩ * QmatFalling s ⟨k, h⟩ j else 0)
        = ((-1 : ℚ) ^ ((k : ℤ) - (j : ℤ))) * binom (i : ℚ) (k : ℤ) * binom (k : ℚ) (j : ℤ) := by
      intro k hk
      rw [dif_pos (Finset.mem_range.mp hk)]
      simp only [PmatFalling, QmatFalling, Fin.val_mk]
      ring
    rw [Finset.sum_congr rfl hterm, alt_choose_sum' (i : ℕ) (j : ℕ) s i.isLt]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun h' => h (Fin.ext h')), if_neg h]
  have hdP : (PmatFalling s).det = 1 := by
    have htri : (PmatFalling s).BlockTriangular OrderDual.toDual := by
      intro i j hij
      simp only [PmatFalling]
      show binom (i : ℚ) (j : ℤ) = 0
      have hlt : (i : ℤ) < (j : ℤ) := by
        exact_mod_cast hij
      rw [show (i : ℚ) = ((i : ℤ) : ℚ) by push_cast; ring]
      exact (binom_properties (((i : ℤ) : ℚ)) ((i : ℤ)) (j : ℤ)).2.2.2.2.2.2.2.2.2.1 (by omega) hlt
    rw [Matrix.det_of_lowerTriangular (PmatFalling s) htri]
    apply Finset.prod_eq_one
    intro i _
    show binom ((i : ℕ) : ℚ) ((i : ℕ) : ℤ) = 1
    have h1 := (binom_properties (i : ℚ) (i : ℤ) 0).2.2.2.2.2.2.2.2.2.2 (by omega)
    rw [show (i : ℤ) - 0 = (i : ℤ) by ring] at h1
    exact h1.symm
  have hdQ : (QmatFalling s).det = 1 := by
    have htri : (QmatFalling s).BlockTriangular OrderDual.toDual := by
      intro i j hij
      simp only [QmatFalling]
      have hlt : (i : ℤ) < (j : ℤ) := by
        exact_mod_cast hij
      rw [show binom (i : ℚ) (j : ℤ) = 0 from
        (binom_properties 0 (i : ℤ) (j : ℤ)).2.2.2.2.2.2.2.2.2.1 (by positivity) hlt]
      ring
    rw [Matrix.det_of_lowerTriangular (QmatFalling s) htri]
    apply Finset.prod_eq_one
    intro i _
    simp only [QmatFalling]
    rw [show ((i : ℤ) - (i : ℤ)) = 0 by ring]
    simp only [zpow_zero, mul_one]
    by_cases hi : ((i : ℕ) : ℤ) = 0
    · rw [show binom ((i : ℕ) : ℚ) ((i : ℕ) : ℤ) = 1 from by
        rw [binom, if_pos hi]]
      rw [one_mul]
    · have hpos : (0 : ℤ) < ((i : ℕ) : ℤ) := lt_of_le_of_ne (by positivity) (Ne.symm hi)
      rw [show binom ((i : ℕ) : ℚ) ((i : ℕ) : ℤ) = 1 from by
        rw [binom, if_neg hi, if_pos hpos]
        have hnz : fa (((i : ℕ)) : ℚ) (((i : ℕ)) : ℤ) 1 ≠ 0 := by
          rw [(fa_self_factorial (i : ℕ)).1]
          positivity
        exact div_self hnz]
      rw [one_mul]
  have hsign : ∀ i j : Fin s,
      (-1 : ℚ) ^ ((i : ℤ) - (j : ℤ)) = (-1 : ℚ) ^ (i : ℕ) * (-1 : ℚ) ^ (j : ℕ) := by
    intro i j
    rw [← Int.cast_negOnePow ℚ ((i : ℤ) - (j : ℤ)), Int.negOnePow_sub]
    push_cast
    rw [Int.cast_negOnePow_natCast, Int.cast_negOnePow_natCast]
  have hD : Dmat s = Matrix.diagonal (fun j : Fin s => (-1 : ℚ) ^ (j : ℕ)) := by
    ext i j
    rw [Dmat, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl]
    · rw [if_neg h, if_neg h]
  have hDD : Dmat s * Dmat s = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal]
    rw [show (Matrix.diagonal fun i : Fin s => (-1 : ℚ) ^ (i : ℕ) * (-1 : ℚ) ^ (i : ℕ))
        = Matrix.diagonal (fun _ : Fin s => (1 : ℚ)) from by
      ext i
      simp only [Matrix.diagonal_apply]
      split_ifs with h
      · rw [show (-1 : ℚ) ^ (i : ℕ) * (-1 : ℚ) ^ (i : ℕ) = (-1 : ℚ) ^ ((i : ℕ) + (i : ℕ)) from
          (pow_add _ _ _).symm, show ((i : ℕ) + (i : ℕ)) = 2 * (i : ℕ) by ring,
          pow_mul, show (-1 : ℚ) ^ 2 = 1 by norm_num, one_pow]
      · rfl]
    exact Matrix.diagonal_one
  have hQD : QmatFalling s = Dmat s * PmatFalling s * Dmat s := by
    rw [hD]
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, PmatFalling, QmatFalling]
    rw [hsign i j]
    ring
  exact ⟨hPQ, Matrix.mul_eq_one_comm.mp hPQ, hdP, hdQ, hDD, hQD⟩

/-- 39. Theorem: for `P`, `Q` and `D` as above, `P Q = Q P = 1`, `det P = det Q = 1`,
`D D = 1` and `Q = D P D`. -/
theorem Pmat_Qmat_Dmat (s : ℕ) (hs : 0 < s) :
    PmatFalling s * QmatFalling s = 1 ∧ QmatFalling s * PmatFalling s = 1 ∧
    (PmatFalling s).det = 1 ∧ (QmatFalling s).det = 1 ∧
    Dmat s * Dmat s = 1 ∧ QmatFalling s = Dmat s * PmatFalling s * Dmat s :=
  pmat_qmat_dmat_aux s hs

/-- 40. Example: `[P Pᵀ]_{i,j} = binom (i+j) j`; the entries of `P Pᵀ` are again binomial
coefficients. -/
theorem Pmat_mul_transpose (s : ℕ) (i j : Fin s) :
    (PmatFalling s * (PmatFalling s)ᵀ) i j = binom ((i : ℚ) + (j : ℚ)) (j : ℤ) := by
  rw [Matrix.mul_apply]
  simp only [PmatFalling, Matrix.transpose_apply]
  rw [Finset.sum_fin_eq_sum_range]
  have hterm : ∀ k ∈ Finset.range s,
      binom (i : ℚ) (k : ℤ) * binom (j : ℚ) (k : ℤ)
        = (((i : ℕ).choose k * (j : ℕ).choose k : ℕ) : ℚ) := by
    intro k hk
    rw [binom_nat_eq_choose, binom_nat_eq_choose, Nat.cast_mul]
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [dif_pos (Finset.mem_range.mp hk)]
    exact hterm k hk), ← Nat.cast_sum]
  have hzero : ∀ k ∈ Finset.range s, k ∉ Finset.range (j + 1) →
      (i : ℕ).choose k * (j : ℕ).choose k = 0 := by
    intro k hk hk'
    rw [Finset.mem_range] at hk hk'
    have hlt : (j : ℕ) < k := by
      simp only [Finset.mem_range, not_lt] at hk'
      omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    ring
  have hj : (j : ℕ) < s := j.isLt
  rw [← Finset.sum_subset (show Finset.range ((j : ℕ) + 1) ⊆ Finset.range s from by
    intro k hk; rw [Finset.mem_range] at hk ⊢; omega)]
  · rw [show binom ((i : ℚ) + (j : ℚ)) (j : ℤ)
        = ((((i : ℕ) + (j : ℕ)).choose (j : ℕ) : ℕ) : ℚ) by
      rw [show ((i : ℚ) + (j : ℚ)) = ((((i : ℕ) + (j : ℕ)) : ℕ) : ℚ) by push_cast; ring,
        binom_nat_eq_choose]]
    congr 1
    rw [Nat.add_choose_eq (i : ℕ) (j : ℕ) (j : ℕ),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (i : ℕ).choose a * (j : ℕ).choose b)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_symm (by omega : k ≤ (j : ℕ))]
  · intro k hk hk'
    exact hzero k (by rw [Finset.mem_range] at hk ⊢; omega) hk'
private lemma Pst_binom_neg {x : ℚ} {n : ℤ} (hn : n < 0) : binom x n = 0 := by
  rw [binom, if_neg (by omega), if_neg (by omega)]

private lemma Pst_binom_zero (x : ℚ) : binom x 0 = 1 := by
  rw [binom, if_pos rfl]

private lemma Pst_binom_self (i : ℕ) : binom (i : ℚ) (i : ℤ) = 1 := by
  have h := (binom_properties (i : ℚ) (i : ℤ) 0).2.2.2.2.2.2.2.2.2.2
    (by omega : (0 : ℤ) ≤ (i : ℤ))
  rw [Pst_binom_zero, show (i : ℤ) - 0 = (i : ℤ) by ring] at h
  exact h.symm

private noncomputable def PstB (s : ℕ) (t0 : ℚ) : Matrix (Fin s) (Fin s) ℚ :=
  fun k j => binom t0 ((j : ℤ) - (k : ℤ))

private lemma Pst_factor (s : ℕ) (t0 : ℚ) :
    Pst s t0 = PmatFalling s * PstB s t0 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [PmatFalling, PstB, Pst]
  have hfs : (∑ k : Fin s, binom (i : ℚ) (k : ℤ) * binom t0 ((j : ℤ) - (k : ℤ)))
      = ∑ k ∈ Finset.range s, binom (i : ℚ) (k : ℤ) * binom t0 ((j : ℤ) - (k : ℤ)) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    rw [dif_pos (Finset.mem_range.mp hk)]
  rw [hfs]
  rw [show (j : ℤ) = ((j : ℕ) : ℤ) by simp, binom_add]
  have hsubset : Finset.range ((j : ℕ) + 1) ⊆ Finset.range s := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    have := j.isLt
    omega
  rw [← Finset.sum_subset hsubset ?_]
  · rw [← Finset.sum_range_reflect
      (fun k => binom (i : ℚ) ((j : ℤ) - (k : ℤ)) * binom t0 (k : ℤ)) ((j : ℕ) + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hkj : k ≤ (j : ℕ) := by omega
    rw [show ((j : ℕ) + 1 - 1 - k : ℕ) = (j : ℕ) - k by omega, Nat.cast_sub hkj]
    rw [show (j : ℤ) - ((j : ℤ) - (k : ℤ)) = (k : ℤ) by ring]
  · intro k hk hk'
    rw [Finset.mem_range] at hk hk'
    have hneg : (j : ℤ) - (k : ℤ) < 0 := by
      have : (j : ℕ) < k := by omega
      omega
    rw [Pst_binom_neg hneg, mul_zero]

private lemma Pst_det_Pmat (s : ℕ) : (PmatFalling s).det = 1 := by
  have htri : (PmatFalling s).BlockTriangular OrderDual.toDual := by
    intro i j hij
    simp only [PmatFalling]
    show binom (i : ℚ) (j : ℤ) = 0
    have hlt : (i : ℤ) < (j : ℤ) := by
      have h : (i : ℕ) < (j : ℕ) := hij
      omega
    rw [show (i : ℚ) = ((i : ℤ) : ℚ) by push_cast; ring]
    exact (binom_properties (((i : ℤ) : ℚ)) ((i : ℤ)) (j : ℤ)).2.2.2.2.2.2.2.2.2.1 (by omega) hlt
  rw [Matrix.det_of_lowerTriangular (PmatFalling s) htri]
  exact Finset.prod_eq_one (fun i _ => Pst_binom_self (i : ℕ))

private lemma Pst_det_B (s : ℕ) (t0 : ℚ) : (PstB s t0).det = 1 := by
  have htri : (PstB s t0).BlockTriangular id := by
    intro i j hij
    simp only [PstB]
    apply Pst_binom_neg
    have hji : (j : ℕ) < (i : ℕ) := hij
    omega
  rw [Matrix.det_of_upperTriangular (M := PstB s t0) htri]
  apply Finset.prod_eq_one
  intro i _
  show binom t0 ((i : ℤ) - (i : ℤ)) = 1
  rw [show (i : ℤ) - (i : ℤ) = 0 by ring, Pst_binom_zero]

private lemma Pst_int_all (s : ℕ) (t0 : ℚ) (hz : ∃ z : ℤ, t0 = z) :
    ∀ i j : Fin s, ∃ z : ℤ, Pst s t0 i j = z := by
  obtain ⟨z, hz⟩ := hz
  intro i j
  rw [show Pst s t0 i j = binom (((i : ℤ) + z : ℤ) : ℚ) (j : ℤ) from by
    show binom ((i : ℚ) + t0) (j : ℤ) = _
    rw [hz]
    push_cast
    ring]
  exact (binom_properties 0 ((i : ℤ) + z) (j : ℤ)).2.2.2.2.2.2.2.1

/-- 41. Example: `det (P(s;t₀)) = 1`; all entries are integers when `t₀` is an integer,
and for `s > 1` the entries are all integers exactly when `t₀` is an integer. -/
theorem Pst_det (s : ℕ) (t0 : ℚ) (hs : 0 < s) :
    (Pst s t0).det = 1 ∧
    ((∃ z : ℤ, t0 = z) → ∀ i j : Fin s, ∃ z : ℤ, Pst s t0 i j = z) ∧
    (1 < s → ((∀ i j : Fin s, ∃ z : ℤ, Pst s t0 i j = z) ↔ ∃ z : ℤ, t0 = z)) := by
  have hint := Pst_int_all s t0
  refine ⟨?_, hint, ?_⟩
  · rw [Pst_factor, Matrix.det_mul, Pst_det_Pmat, Pst_det_B, mul_one]
  · intro hs1
    constructor
    · intro h
      obtain ⟨z, hz⟩ := h ⟨0, hs⟩ ⟨1, hs1⟩
      refine ⟨z, ?_⟩
      have hz' : binom t0 (1 : ℤ) = (z : ℚ) := by
        have h1 := hz
        rwa [show Pst s t0 ⟨0, hs⟩ ⟨1, hs1⟩ = binom t0 (1 : ℤ) by simp [Pst]] at h1
      have hb1 : binom t0 (1 : ℤ) = t0 := by
        rw [binom, if_neg (by norm_num), if_pos (by norm_num)]
        norm_num [fa]
      rw [hb1] at hz'
      exact hz'
    · intro hz i j
      exact hint hz i j

/-- 42. Theorem: for the system `P(n+1;t₀) U = V`: if `V = 0` then `U = 0`, and if `t₀`
and all `vᵢ` are integers then all `uᵢ` are integers. -/
theorem Pst_linear_system (n : ℕ) (t0 : ℚ) (u v : Fin (n + 1) → ℚ)
    (huv : Pst (n + 1) t0 *ᵥ u = v) :
    ((∀ i, v i = 0) → ∀ i, u i = 0) ∧
    ((∃ z : ℤ, t0 = z) → (∀ i, ∃ z : ℤ, v i = z) → ∀ i, ∃ z : ℤ, u i = z) := by
  have hdet : (Pst (n + 1) t0).det = 1 := (Pst_det (n+1) t0 (Nat.succ_pos n)).1
  have hunit : IsUnit (Pst (n + 1) t0).det := by rw [hdet]; exact isUnit_one
  have hu : u = (Pst (n + 1) t0)⁻¹ *ᵥ v := by
    rw [← huv]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  constructor
  · intro hv i
    rw [hu, show v = 0 from funext hv, Matrix.mulVec_zero]
    rfl
  · rintro ⟨z, hz⟩ hv i
    rw [hu, Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
    -- integer model of Pst
    have hP : ∀ a b : Fin (n+1), ∃ w : ℤ, Pst (n + 1) t0 a b = w :=
      (Pst_det (n+1) t0 (Nat.succ_pos n)).2.1 ⟨z, hz⟩
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun a b => (hP a b).choose
    have hA : ∀ a b, ((A a b : ℤ) : ℚ) = Pst (n + 1) t0 a b := fun a b => (hP a b).choose_spec.symm
    -- adjugate commutes with the ℤ → ℚ cast
    have hadj : ∀ a b, (((A.adjugate a b : ℤ)) : ℚ) = (Pst (n + 1) t0).adjugate a b := by
      intro a b
      rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
      have hdetcast : ∀ M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
          ((M.det : ℤ) : ℚ) = (M.map (Int.cast : ℤ → ℚ)).det := by
        intro M
        rw [show ((M.det : ℤ) : ℚ) = (Int.castRingHom ℚ) M.det from rfl]
        rw [RingHom.map_det]
        congr 1
      have hdetcast2 : ((A.updateRow b (Pi.single a 1)).det : ℚ)
          = ((A.updateRow b (Pi.single a 1)).map (Int.cast : ℤ → ℚ)).det := hdetcast _
      have hdetcast3 : ((A.updateRow b (Pi.single a 1)).map (Int.cast : ℤ → ℚ))
          = (Pst (n + 1) t0).updateRow b (Pi.single a 1) := by
        ext r c
        simp only [Matrix.map_apply, Matrix.updateRow_apply]
        by_cases hb : r = b
        · simp only [hb, dif_pos]
          by_cases hc : c = a
          · rw [hc] at *
            simp only [if_true, Pi.single_eq_same, hA b c, Int.cast_one]
          · simp only [hc, if_false, Pi.single_eq_of_ne hc, hA b c, Int.cast_one]
            rfl
        · simp only [hb, if_false, hA r c]
      rw [show (((A.updateRow b (Pi.single a 1)).det : ℤ) : ℚ)
          = ((A.updateRow b (Pi.single a 1)).map (Int.cast : ℤ → ℚ)).det from hdetcast _,
        hdetcast3]

    -- integer vector
    let w : Fin (n+1) → ℤ := fun j => (hv j).choose
    have hw : ∀ j, ((w j : ℤ) : ℚ) = v j := fun j => (hv j).choose_spec.symm
    refine ⟨(A.adjugate *ᵥ w) i, ?_⟩
    change (∑ j, (Pst (n + 1) t0).adjugate i j * v j) = (A.adjugate *ᵥ w) i
    rw [Matrix.mulVec, dotProduct, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show v j = ((w j : ℤ) : ℚ) from (hw j).symm, ← hadj, Int.cast_mul]

/-! ## Newton series and finite differences -/

/-- Auxiliary: the binomial polynomial `binom (x - x0) k` as an element of `ℚ[X]`. -/
noncomputable def choosePoly (x0 : ℚ) (k : ℕ) : ℚ[X] :=
  (∏ i ∈ Finset.range k, (X - C (x0 + (i : ℚ)))) / C ((k.factorial : ℕ) : ℚ)

/-- The binomial polynomial `choosePoly x0 k` has leading coefficient `(k!)⁻¹`. -/
lemma choosePoly_leadingCoeff (x0 : ℚ) (k : ℕ) :
    (choosePoly x0 k).leadingCoeff = (((k.factorial : ℕ) : ℚ))⁻¹ := by
  rw [choosePoly, div_C, leadingCoeff_mul, leadingCoeff_C]
  have h : (∏ i ∈ Finset.range k, ((X : ℚ[X]) - C (x0 + (i:ℚ)))).leadingCoeff = 1 := by
    rw [leadingCoeff_prod]
    simp only [leadingCoeff_X_sub_C, Finset.prod_const, Finset.card_range, one_pow]
  rw [h, one_mul]

/-- The binomial polynomial `choosePoly x0 k` has degree `k`. -/
lemma choosePoly_natDegree (x0 : ℚ) (k : ℕ) : (choosePoly x0 k).natDegree = k := by
  rw [choosePoly, div_C,
    natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero k)))]
  have h : (∏ i ∈ Finset.range k, ((X : ℚ[X]) - C (x0 + (i:ℚ))).leadingCoeff) ≠ 0 := by
    simp only [leadingCoeff_X_sub_C, Finset.prod_const, Finset.card_range, one_pow]
    exact one_ne_zero
  exact (natDegree_prod' (s := Finset.range k)
    (f := fun i => (X : ℚ[X]) - C (x0 + (i:ℚ))) h).trans (by
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one])

lemma choosePoly_zero (x0 : ℚ) : choosePoly x0 0 = 1 := by
  rw [choosePoly]
  simp

/-- Subtracting the leading term (with the factorial correction) drops the degree. -/
lemma drop_leading_term (x0 : ℚ) (p : ℚ[X]) (hp : p ≠ 0) (hpos : 0 < p.natDegree) :
    (p - C (p.leadingCoeff * (((p.natDegree.factorial : ℕ) : ℚ)))
        * choosePoly x0 p.natDegree).natDegree < p.natDegree := by
  set c : ℚ := p.leadingCoeff * (((p.natDegree.factorial : ℕ) : ℚ)) with hc
  have hfac : (((p.natDegree.factorial : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero p.natDegree
  have hcne : c ≠ 0 := by
    rw [hc]; exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hfac
  have hlead : (C c * choosePoly x0 p.natDegree).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, choosePoly_leadingCoeff, mul_assoc,
      mul_inv_cancel₀ hfac, mul_one]
  have hdeg : (C c * choosePoly x0 p.natDegree).natDegree = p.natDegree := by
    rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hcne), choosePoly_natDegree]
  have hLne : C c * choosePoly x0 p.natDegree ≠ 0 := by
    intro h
    rw [h, leadingCoeff_zero] at hlead
    exact hp (leadingCoeff_eq_zero.mp hlead.symm)
  have hlt : (p - C c * choosePoly x0 p.natDegree).degree < p.degree :=
    degree_sub_lt (by rw [degree_eq_natDegree hLne, hdeg, degree_eq_natDegree hp]) hp
      hlead.symm
  by_cases h : p - C c * choosePoly x0 p.natDegree = 0
  · rw [h, natDegree_zero]; exact hpos
  · exact natDegree_lt_natDegree h hlt

lemma newton_exists_aux (x0 : ℚ) (d : ℕ) :
    ∀ p : ℚ[X], p.natDegree ≤ d →
      ∃ b : ℕ → ℚ, p = ∑ i ∈ Finset.range (d + 1), C (b i) * choosePoly x0 i := by
  induction d with
  | zero =>
    intro p hp
    have hp0 : p.natDegree = 0 := Nat.le_zero.mp hp
    refine ⟨fun i => if i = 0 then p.coeff 0 else 0, ?_⟩
    rw [eq_C_of_natDegree_eq_zero hp0]
    simp [choosePoly_zero]
  | succ d ih =>
    intro p hp
    by_cases hle : p.natDegree ≤ d
    · obtain ⟨b, hb⟩ := ih p hle
      refine ⟨fun i => if i = d + 1 then 0 else b i, ?_⟩
      rw [hb]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [show C ((fun i => if i = d + 1 then (0:ℚ) else b i) (d + 1))
          * choosePoly x0 (d + 1) = 0 from by simp, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [if_neg (ne_of_lt (Finset.mem_range.mp hi))]
    · have hnd : p.natDegree = d + 1 := by omega
      have hp0 : p ≠ 0 := by
        intro h
        rw [h] at hnd
        simp at hnd
      have hpos : 0 < p.natDegree := by omega
      set c : ℚ := p.leadingCoeff * (((p.natDegree.factorial : ℕ) : ℚ)) with hc
      have hq : (p - C c * choosePoly x0 p.natDegree).natDegree ≤ d := by
        have h := drop_leading_term x0 p hp0 hpos
        rw [← hc] at h
        omega
      obtain ⟨b, hb⟩ := ih (p - C c * choosePoly x0 p.natDegree) hq
      refine ⟨fun i => if i = d + 1 then c else b i, ?_⟩
      calc p = (p - C c * choosePoly x0 p.natDegree) + C c * choosePoly x0 p.natDegree := by
            ring
        _ = (∑ i ∈ Finset.range (d + 1), C (b i) * choosePoly x0 i)
              + C c * choosePoly x0 (d + 1) := by rw [hb, hnd]
        _ = ∑ i ∈ Finset.range (d + 1 + 1),
              C (if i = d + 1 then c else b i) * choosePoly x0 i := by
            conv_rhs => rw [Finset.sum_range_succ]
            congr 1
            · apply Finset.sum_congr rfl
              intro i hi
              simp only [if_neg (ne_of_lt (Finset.mem_range.mp hi))]
            · simp

/-- Evaluation of `choosePoly` at the shifted nodes: `(choosePoly x0 k).eval (x0 + j)` is the
binomial coefficient `choose j k`. -/
lemma choosePoly_eval (x0 : ℚ) (k j : ℕ) :
    (choosePoly x0 k).eval (x0 + (j : ℚ)) = (Nat.choose j k : ℚ) := by
  have h3 : ∀ j k : ℕ,
      (∏ i ∈ Finset.range k, ((j : ℚ) - (i : ℚ))) = ((j.descFactorial k : ℕ) : ℚ) := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
      rcases le_or_lt k j with hkj | hkj
      · rw [Nat.cast_sub hkj]
        ring
      · have hA : ((j.descFactorial k : ℕ) : ℚ) = 0 := by
          rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkj, Nat.cast_zero]
        rw [hA, mul_zero, zero_mul]
  rw [choosePoly, div_C, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  have hprod : ∏ i ∈ Finset.range k, (x0 + (j : ℚ) - (x0 + (i : ℚ)))
      = ∏ i ∈ Finset.range k, ((j : ℚ) - (i : ℚ)) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [hprod, h3, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_factorial]
  have hfac : ((k.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

/-- Diagonal value: `(choosePoly x0 k).eval (x0 + k) = 1`. -/
lemma choosePoly_eval_self (x0 : ℚ) (k : ℕ) : (choosePoly x0 k).eval (x0 + (k : ℚ)) = 1 := by
  rw [choosePoly_eval, Nat.choose_self, Nat.cast_one]

/-- Below the diagonal: `(choosePoly x0 k).eval (x0 + j) = 0` for `j < k`. -/
lemma choosePoly_eval_eq_zero (x0 : ℚ) (k j : ℕ) (h : j < k) :
    (choosePoly x0 k).eval (x0 + (j : ℚ)) = 0 := by
  rw [choosePoly_eval, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

/-- Uniqueness of the Newton expansion: if `∑ cₖ choosePoly x0 k` vanishes everywhere, then all
coefficients `cₖ` with `k ≤ n` vanish. -/
theorem newton_expansion_zero_unique (x0 : ℚ) (n : ℕ) (c : ℕ → ℚ)
    (h : ∀ x : ℚ, (∑ i ∈ Finset.range (n + 1), C (c i) * choosePoly x0 i).eval x = 0) :
    ∀ i ≤ n, c i = 0 := by
  have key : ∀ j ≤ n, c j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h1 := h (x0 + (j : ℚ))
      rw [eval_finset_sum] at h1
      simp only [eval_mul, eval_C, choosePoly_eval] at h1
      have hsub : Finset.range (j + 1) ⊆ Finset.range (n + 1) := by
        intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      have hzero : ∀ i ∈ Finset.range (n + 1), i ∉ Finset.range (j + 1) →
          c i * (Nat.choose j i : ℚ) = 0 := by
        intro i _ hni
        rw [Finset.mem_range] at hni
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      rw [← Finset.sum_subset hsub hzero] at h1
      rw [Finset.sum_range_succ] at h1
      have h2 : ∑ i ∈ Finset.range j, c i * (Nat.choose j i : ℚ) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        rw [ih i hi (by omega), zero_mul]
      rw [h2, Nat.choose_self, Nat.cast_one, mul_one, zero_add] at h1
      exact h1
  exact key

/-- Uniqueness in difference form: two coefficient families giving the same polynomial on all of
`ℚ` agree up to degree `n`. -/
theorem newton_expansion_coeff_unique (x0 : ℚ) (n : ℕ) (b c : ℕ → ℚ)
    (h : ∀ x : ℚ, (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 i).eval x
      = (∑ i ∈ Finset.range (n + 1), C (c i) * choosePoly x0 i).eval x) :
    ∀ i ≤ n, b i = c i := by
  intro i hi
  have hzero := newton_expansion_zero_unique x0 n (fun i => b i - c i) ?_ i hi
  · exact sub_eq_zero.mp hzero
  · intro x
    have hpoly : (∑ i ∈ Finset.range (n + 1), C (b i - c i) * choosePoly x0 i)
        = (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 i)
          - (∑ i ∈ Finset.range (n + 1), C (c i) * choosePoly x0 i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sub]
      ring
    rw [hpoly, eval_sub, h x, sub_self]

/-- 43. Theorem: any polynomial `f` of degree `≤ n` can be written
`f(x) = ∑ bᵢ binom (x - x0) i`, and the coefficients are unique. -/
theorem newton_expansion (x0 : ℚ) (n : ℕ) (f : ℚ[X]) (hf : f.natDegree ≤ n) :
    (∃ b : ℕ → ℚ, f = ∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 i) ∧
    (∀ b c : ℕ → ℚ,
      (∀ x : ℚ, (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 i).eval x
        = (∑ i ∈ Finset.range (n + 1), C (c i) * choosePoly x0 i).eval x) →
      ∀ i ≤ n, b i = c i) :=
  ⟨newton_exists_aux x0 n f hf, newton_expansion_coeff_unique x0 n⟩

lemma choosePoly_eval_any (x0 : ℚ) (k : ℕ) (x : ℚ) :
    (choosePoly x0 k).eval x = binom (x - x0) (k : ℤ) := by
  have hcomp : choosePoly x0 k = (choosePoly 0 k).comp (X - C x0) := by
    rw [choosePoly, choosePoly, div_C, div_C, mul_comp, C_comp]
    congr 1
    rw [Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro j hj
    rw [sub_comp, X_comp, C_comp, map_add]
    ring
  rw [hcomp, eval_comp, eval_sub, eval_X, eval_C]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rw [choosePoly_zero, eval_one]
    rw [show ((0:ℕ):ℤ) = 0 by rfl, binom, if_pos rfl]
  · rw [binom, if_neg (by omega : ((k:ℕ):ℤ) ≠ 0),
      if_pos (by exact_mod_cast hk : (0:ℤ) < (k:ℤ))]
    rw [choosePoly, div_C, eval_mul, eval_C, eval_prod]
    have h1 : (∏ i ∈ Finset.range k, (x - x0 - (0 + (i : ℚ)))) = fa (x - x0) (k : ℤ) 1 := by
      rw [lfa_eq_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [zero_add]
    have h2 : (∏ j ∈ Finset.range k, eval (x - x0) (X - C (0 + (j : ℚ))))
        = ∏ i ∈ Finset.range k, (x - x0 - (0 + (i : ℚ))) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [eval_sub, eval_X, eval_C]
    rw [h2]
    rw [h1, show (((k:ℕ):ℤ) : ℚ) = (k:ℚ) by push_cast; ring, lfa_self]
    rw [div_eq_mul_inv]

/-- Second part of item 43 with uniqueness tested at the `n + 1` nodes `t₀ + i`
(`i = 0, …, n`) instead of at all rational `x`: if `b` and `c` have equal Newton sums
at these nodes, then their coefficients `b i` and `c i` agree for `i ≤ n`. -/
theorem newton_expansion_unique_at_nodes (x0 t0 : ℚ) (n : ℕ) (b c : ℕ → ℚ)
    (h : ∀ i, i ≤ n →
      (∑ j ∈ Finset.range (n + 1), C (b j) * choosePoly x0 j).eval (t0 + (i : ℚ))
        = (∑ j ∈ Finset.range (n + 1), C (c j) * choosePoly x0 j).eval (t0 + (i : ℚ))) :
    ∀ i ≤ n, b i = c i := by
  classical
  have huv : Pst (n + 1) (t0 - x0) *ᵥ (fun i : Fin (n + 1) => b (i : ℕ) - c (i : ℕ)) = 0 := by
    ext r
    have hr := h (r : ℕ) (by omega)
    simp only [eval_finset_sum, eval_mul, eval_C, choosePoly_eval_any] at hr
    have hsum : (Pst (n + 1) (t0 - x0) *ᵥ (fun i : Fin (n + 1) => b (i : ℕ) - c (i : ℕ))) r
        = ∑ j ∈ Finset.range (n + 1),
            (b j * binom (t0 + ((r : ℕ) : ℚ) - x0) (j : ℤ)
              - c j * binom (t0 + ((r : ℕ) : ℚ) - x0) (j : ℤ)) := by
      rw [Matrix.mulVec, dotProduct]
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        b j * binom (t0 + ((r : ℕ) : ℚ) - x0) (j : ℤ)
          - c j * binom (t0 + ((r : ℕ) : ℚ) - x0) (j : ℤ)) (n + 1)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pst]
      have harg : ((r : ℕ) : ℚ) + (t0 - x0) = t0 + ((r : ℕ) : ℚ) - x0 := by ring
      rw [harg]
      ring
    rw [Pi.zero_apply] at *
    rw [hsum, Finset.sum_sub_distrib, sub_eq_zero]
    exact hr
  have hzero := (Pst_linear_system n (t0 - x0) _ _ huv).1 (fun i => rfl)
  intro i hi
  exact sub_eq_zero.mp (hzero ⟨i, by omega⟩)

lemma binom_intCast (t : ℤ) (k : ℕ) : ∃ z : ℤ, binom (t : ℚ) (k : ℤ) = (z : ℚ) := by
  rcases lt_or_ge t 0 with ht | ht
  · have h := (binom_properties (-(t:ℚ)) 0 (k:ℤ)).2.2.2.2.2.1
    rw [neg_neg] at h
    rw [h]
    have harg : (-(t:ℚ) + (k:ℤ) - 1 : ℚ) = (((-t + (k:ℤ) - 1).toNat : ℕ) : ℚ) := by
      rw [← show ((-t + (k:ℤ) - 1 : ℤ) : ℚ) = (-(t:ℚ) + (k:ℤ) - 1) by push_cast; ring]
      rw [show (((-t + (k:ℤ) - 1).toNat : ℕ) : ℚ) = ((-t + (k:ℤ) - 1 : ℤ) : ℚ) from by
        exact_mod_cast (Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ -t + (k:ℤ) - 1))]
    rw [harg, show ((-1:ℚ) ^ (k:ℤ)) = (-1)^k by rw [zpow_natCast], binom_nat_eq_choose]
    refine ⟨(-1:ℤ)^k * ((-t + (k:ℤ) - 1).toNat.choose k : ℤ), ?_⟩
    push_cast
    ring
  · have hcast : (t : ℚ) = ((t.toNat : ℕ) : ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg ht).symm
    rw [hcast, binom_nat_eq_choose]
    exact ⟨(t.toNat.choose k : ℤ), by push_cast; ring⟩

private lemma exists_int_sum {ι : Type*} (s : Finset ι) (g : ι → ℚ)
    (h : ∀ i ∈ s, ∃ z : ℤ, g i = (z : ℚ)) : ∃ z : ℤ, ∑ i ∈ s, g i = (z : ℚ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨za, hza⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨zs, hzs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ⟨za + zs, by rw [hza, hzs]; push_cast; ring⟩

/-- 44. Theorem: if `f(x) = ∑ bᵢ binom (x - x0) i` has degree `≤ n` and `f(x0 + i0 + i)`
is an integer for `i = 0, …, n`, then `f(x0 + m)` is an integer for every integer `m`;
when `x0` is an integer, `f(ℓ)` is an integer for every integer `ℓ`
(`newton_integer_valued_of_x0_int`). -/
theorem newton_integer_valued (x0 : ℚ) (i0 : ℤ) (n : ℕ) (b : ℕ → ℚ) (f : ℚ[X])
    (hf : f = ∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 i)
    (hdeg : f.natDegree ≤ n)
    (hint : ∀ i ≤ n, ∃ z : ℤ, f.eval (x0 + (i0 : ℚ) + (i : ℚ)) = z) :
    ∀ m : ℤ, ∃ z : ℤ, f.eval (x0 + (m : ℚ)) = z := by
  classical
  set F : ℚ[X] := ∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly 0 i with hF
  have hfF : f = F.comp (X - C x0) := by
    rw [hf, hF, Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comp, C_comp]
    congr 1
    rw [choosePoly, choosePoly, div_C, div_C, mul_comp, C_comp]
    congr 1
    rw [Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro j hj
    rw [sub_comp, X_comp, C_comp, map_add]
    ring
  have hFdeg : F.natDegree ≤ n := by
    rw [hF]
    refine le_trans (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    constructor
    · exact Nat.zero_le n
    · intro i hi
      rw [Function.comp_apply]
      refine le_trans (natDegree_C_mul_le _ _) ?_
      rw [choosePoly_natDegree]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hFeval : ∀ y : ℚ, f.eval y = F.eval (y - x0) := by
    intro y
    rw [hfF, eval_comp, eval_sub, eval_X, eval_C]
  have hvint : ∀ i ≤ n, ∃ z : ℤ, F.eval ((i0 : ℚ) + (i : ℚ)) = (z : ℚ) := by
    intro i hi
    obtain ⟨z, hz⟩ := hint i hi
    refine ⟨z, ?_⟩
    rw [← hz, hFeval]
    congr 1
    ring
  obtain ⟨c, hc⟩ := newton_exists_aux i0 n F hFdeg
  have hcint : ∀ k ≤ n, ∃ z : ℤ, c k = (z : ℚ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hvk := hvint k hk
      have hval : F.eval ((i0 : ℚ) + (k : ℚ)) = ∑ j ∈ Finset.range (n + 1), c j * (Nat.choose k j : ℚ) := by
        rw [hc, eval_finset_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [eval_mul, eval_C, choosePoly_eval]
      rw [hval] at hvk
      have hsplit : (∑ j ∈ Finset.range (n + 1), c j * (Nat.choose k j : ℚ))
          = c k + ∑ j ∈ Finset.range k, c j * (Nat.choose k j : ℚ) := by
        rw [show (∑ j ∈ Finset.range (n + 1), c j * (Nat.choose k j : ℚ))
            = ∑ j ∈ Finset.range (k + 1), c j * (Nat.choose k j : ℚ) from by
          exact (Finset.sum_subset (Finset.range_subset.mpr (Nat.succ_le_succ hk)) (by
            intro j hj hjk
            rw [Finset.mem_range] at hj hjk
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero])).symm]
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, add_comm]
      rw [hsplit] at hvk
      obtain ⟨zs, hzs⟩ := exists_int_sum (Finset.range k) (fun j => c j * (Nat.choose k j : ℚ))
        (fun j hj => by
          rw [Finset.mem_range] at hj
          obtain ⟨zj, hzj⟩ := ih j hj (by omega)
          refine ⟨zj * (Nat.choose k j : ℤ), ?_⟩
          show c j * (Nat.choose k j : ℚ) = ((zj * (Nat.choose k j : ℤ) : ℤ) : ℚ)
          rw [hzj]
          push_cast
          ring)
      rw [hzs] at hvk
      obtain ⟨zv, hzv⟩ := hvk
      refine ⟨zv - zs, ?_⟩
      have hck : c k = (zv : ℚ) - (zs : ℚ) := by linarith [hzv]
      calc c k = (zv : ℚ) - (zs : ℚ) := hck
        _ = ((zv - zs : ℤ) : ℚ) := by push_cast; ring
  intro m
  have heval : f.eval (x0 + (m : ℚ)) = ∑ j ∈ Finset.range (n + 1), c j * binom ((m : ℚ) - i0) (j : ℤ) := by
    rw [hFeval, hc, eval_finset_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [eval_mul, eval_C, choosePoly_eval_any]
    congr 2
    push_cast
    ring
  rw [heval]
  apply exists_int_sum
  intro j hj
  rw [Finset.mem_range] at hj
  obtain ⟨zc, hzc⟩ := hcint j (by omega)
  have harg : ((m : ℚ) - i0) = ((m - i0 : ℤ) : ℚ) := by push_cast; ring
  rw [harg]
  obtain ⟨zb, hzb⟩ := binom_intCast (m - i0) j
  refine ⟨zc * zb, ?_⟩
  rw [hzc, hzb]
  push_cast
  ring

/-- Second clause of item 44: if additionally `x₀` is an integer, then `f(ℓ)` is an
integer for every integer `ℓ`. -/
theorem newton_integer_valued_of_x0_int (x0 : ℚ) (i0 : ℤ) (n : ℕ) (b : ℕ → ℚ) (f : ℚ[X])
    (hf : f = ∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 i)
    (hdeg : f.natDegree ≤ n)
    (hint : ∀ i ≤ n, ∃ z : ℤ, f.eval (x0 + (i0 : ℚ) + (i : ℚ)) = z)
    (hx0 : ∃ z0 : ℤ, x0 = z0) (ℓ : ℤ) :
    ∃ z : ℤ, f.eval (ℓ : ℚ) = z := by
  obtain ⟨z0, rfl⟩ := hx0
  obtain ⟨z, hz⟩ := newton_integer_valued (z0 : ℚ) i0 n b f hf hdeg hint (ℓ - z0)
  have harg : (z0 : ℚ) + ((ℓ - z0 : ℤ) : ℚ) = ((ℓ : ℤ) : ℚ) := by push_cast; ring
  rw [harg] at hz
  exact ⟨z, hz⟩

/-- 45. Theorem: summation of Newton series: for `g = ∑ bᵢ binom (x - x0) (i+1)`,
`g(x+1) - g(x) = f(x)` and `∑_{i < m} f(i) = g(m) - g(0)`. -/
theorem newton_series_sum (x0 : ℚ) (n : ℕ) (b : ℕ → ℚ) :
    (let f : ℚ[X] := ∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 i
     let g : ℚ[X] := ∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 (i + 1)
     g.comp (X + 1) - g = f ∧
     ∀ m : ℕ, (∑ i ∈ Finset.range m, f.eval (i : ℚ)) = g.eval (m : ℚ) - g.eval 0) := by
  dsimp only
  have hdiff : ∀ k : ℕ,
      (choosePoly x0 (k + 1)).comp (X + 1) - choosePoly x0 (k + 1) = choosePoly x0 k := by
    intro k
    apply Polynomial.funext
    intro y
    simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one, choosePoly_eval_any]
    have h := (binom_properties (y - x0) 0 ((k : ℤ) + 1)).2.2.1
    rw [show (y - x0) + 1 = (y + 1 - x0) by ring, show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring] at h
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring]
    linarith [h]
  have hfg : (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 (i + 1)).comp (X + 1)
      - (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 (i + 1))
      = ∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 i := by
    have hsum : ∀ s : Finset ℕ,
        (∑ i ∈ s, C (b i) * choosePoly x0 (i + 1)).comp (X + 1)
        = ∑ i ∈ s, (C (b i) * choosePoly x0 (i + 1)).comp (X + 1) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comp, ih]
    rw [hsum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comp, C_comp, ← mul_sub, hdiff i]
  refine ⟨hfg, ?_⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hfm : (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 i).eval (m : ℚ)
        = (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 (i + 1)).eval ((m : ℚ) + 1)
          - (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly x0 (i + 1)).eval (m : ℚ) := by
      have h := congrArg (fun p : ℚ[X] => p.eval (m : ℚ)) hfg
      simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one] at h
      exact h.symm
    rw [hfm]
    push_cast
    ring

/-- Special case `x₀ = 0` of item 45: `∑_{0 ≤ i < m} f(i) = g(m)`. -/
theorem newton_series_sum_zero (n : ℕ) (b : ℕ → ℚ) (m : ℕ) :
    (∑ i ∈ Finset.range m,
      (∑ j ∈ Finset.range (n + 1), C (b j) * choosePoly 0 j).eval (i : ℚ))
      = (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly 0 (i + 1)).eval (m : ℚ) := by
  have hg0 : (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly 0 (i + 1)).eval 0 = 0 := by
    rw [eval_finset_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [eval_mul, eval_C, choosePoly_eval_any, sub_self]
    have hzb : binom (0 : ℚ) ((i + 1 : ℕ) : ℤ) = 0 :=
      (binom_properties (0 : ℚ) (0 : ℤ) ((i + 1 : ℕ) : ℤ)).2.2.2.2.2.2.2.2.2.1
        (by norm_num) (by positivity)
    rw [hzb, mul_zero]
  have h := (newton_series_sum 0 n b).2 m
  rw [hg0, sub_zero] at h
  exact h

/-- 46. Definition: the difference `Δf(x) = f(x+1) - f(x)` and the `k`-th difference
`Δ^k f` (`Δ^0 f = f`, `Δ^k f = Δ(Δ^{k-1} f)`). -/
noncomputable def diffK (k : ℕ) (f : ℚ[X]) : ℚ[X] := (fun g : ℚ[X] => g.comp (X + 1) - g)^[k] f

/-- 47. Example: the successive differences of `x^3`: `Δ(x^3) = 3x^2 + 3x + 1`,
`Δ^2 = 6x + 6`, `Δ^3 = 6`, `Δ^4 = 0`, and `Δ^k = 0` for `k > 4`. -/
theorem diffK_cube :
    diffK 1 (X ^ 3) = 3 * X ^ 2 + 3 * X + 1 ∧
    diffK 2 (X ^ 3) = 6 * X + 6 ∧
    diffK 3 (X ^ 3) = 6 ∧
    diffK 4 (X ^ 3) = 0 ∧
    ∀ k : ℕ, 4 < k → diffK k (X ^ 3) = 0 := by
  have h1 : diffK 1 (X ^ 3) = 3 * X ^ 2 + 3 * X + 1 := by
    apply Polynomial.funext
    intro x
    simp only [diffK, Function.iterate_one, eval_sub, eval_comp, eval_add, eval_pow, eval_X,
      eval_one, eval_mul, eval_ofNat]
    ring
  have h2 : diffK 2 (X ^ 3) = 6 * X + 6 := by
    apply Polynomial.funext
    intro x
    simp only [diffK, Function.iterate_succ_apply', Function.iterate_one, Function.iterate_zero,
      id_eq, eval_sub, eval_comp, eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_ofNat]
    ring
  have h3 : diffK 3 (X ^ 3) = 6 := by
    apply Polynomial.funext
    intro x
    simp only [diffK, Function.iterate_succ_apply', Function.iterate_one, Function.iterate_zero,
      id_eq, eval_sub, eval_comp, eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_ofNat]
    ring
  have h4 : diffK 4 (X ^ 3) = 0 := by
    apply Polynomial.funext
    intro x
    simp only [diffK, Function.iterate_succ_apply', Function.iterate_one, Function.iterate_zero,
      id_eq, eval_sub, eval_comp, eval_add, eval_pow, eval_X, eval_one, eval_mul, eval_ofNat,
      eval_zero]
    ring
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro k hk
  have hdiff : diffK k (X ^ 3) = (fun g : ℚ[X] => g.comp (X + 1) - g)^[k - 4] (diffK 4 (X ^ 3)) := by
    have h : k = (k - 4) + 4 := by omega
    conv_lhs => rw [h]
    rw [diffK, diffK, Function.iterate_add_apply]
  rw [hdiff, h4]
  clear h1 h2 h3 h4 hdiff
  induction k - 4 with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp
/-- The `0`-th difference of `X ^ 3` is `X ^ 3` itself (item 47, zeroth clause). -/
theorem diffK_zero_cube : diffK 0 (X ^ 3) = X ^ 3 := rfl


/- Auxiliary identities for differences of binomial polynomials. -/
private lemma prod_comp_shift (j : ℕ) :
    (∏ i ∈ Finset.range (j+1), ((X : ℚ[X]) - C (i : ℚ))).comp (X + 1)
      = (X + 1) * ∏ i ∈ Finset.range j, (X - C (i : ℚ)) := by
  rw [Finset.prod_range_succ']
  simp only [mul_comp, prod_comp, sub_comp, X_comp, C_comp, Nat.cast_zero, sub_zero, Nat.cast_add,
    Nat.cast_one]
  rw [show (X : ℚ[X]) + 1 - C 0 = X + 1 by rw [map_zero]; ring]
  have h1 : ∀ i : ℕ, ((X : ℚ[X]) + 1 - C ((i:ℚ) + 1)) = X - C (i:ℚ) := by
    intro i
    rw [map_add, map_one]
    ring
  simp only [h1]
  rw [mul_comm]

private lemma choosePoly_eq' (j : ℕ) :
    choosePoly 0 j = C (((j.factorial : ℕ) : ℚ))⁻¹ * ∏ i ∈ Finset.range j,
      ((X : ℚ[X]) - C (i : ℚ)) := by
  rw [choosePoly, div_C]
  have h : (∏ i ∈ Finset.range j, (X - C (0 + (i:ℚ)))) = ∏ i ∈ Finset.range j, (X - C (i:ℚ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    ring
  rw [h, mul_comm]

private lemma choosePoly_diff (m : ℕ) :
    (fun g : ℚ[X] => g.comp (X + 1) - g) (choosePoly 0 (m+1)) = choosePoly 0 m := by
  rw [choosePoly_eq', choosePoly_eq']
  set R := ∏ i ∈ Finset.range m, ((X : ℚ[X]) - C (i : ℚ)) with hR
  have hfac : (∏ i ∈ Finset.range (m+1), ((X : ℚ[X]) - C (i : ℚ))) = R * (X - C (m:ℚ)) := by
    rw [hR, Finset.prod_range_succ]
  rw [hfac]
  have hfac' : (∏ i ∈ Finset.range (m+1), ((X : ℚ[X]) - C (i : ℚ))) = R * (X - C (m:ℚ)) := hfac
  show (C (((m + 1).factorial : ℕ) : ℚ)⁻¹ * (R * (X - C (m:ℚ)))).comp (X+1)
      - C (((m + 1).factorial : ℕ) : ℚ)⁻¹ * (R * (X - C (m:ℚ))) = _
  have hcomp : (R * (X - C (m:ℚ))).comp (X + 1) = (X + 1) * R := by
    have hcalc : (R * (X - C (m:ℚ))).comp (X + 1)
        = (∏ i ∈ Finset.range (m+1), ((X : ℚ[X]) - C (i : ℚ))).comp (X + 1) := by rw [hfac']
    rw [hcalc, prod_comp_shift]
  rw [mul_comp, C_comp, hcomp]
  have hstep : (X + 1) * R - R * (X - C (m:ℚ)) = R * C ((m:ℚ)+1) := by
    have h2 : (X + 1 : ℚ[X]) - (X - C (m:ℚ)) = C ((m:ℚ)+1) := by
      rw [map_add, map_one]
      ring
    calc (X + 1) * R - R * (X - C (m:ℚ))
        = R * ((X + 1) - (X - C (m:ℚ))) := by rw [mul_sub]; ring
      _ = R * C ((m:ℚ)+1) := by rw [h2]
  rw [show C (((m + 1).factorial : ℕ) : ℚ)⁻¹ * ((X + 1) * R) - C (((m + 1).factorial : ℕ) : ℚ)⁻¹
      * (R * (X - C (m:ℚ)))
      = C (((m + 1).factorial : ℕ) : ℚ)⁻¹ * ((X + 1) * R - R * (X - C (m:ℚ))) by ring]
  rw [hstep]
  have hc : ((m+1).factorial : ℚ)⁻¹ * ((m:ℚ)+1) = ((m.factorial : ℕ) : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have h1 : (((m:ℕ):ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((m.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    field_simp
  rw [show C (↑(m+1).factorial : ℚ)⁻¹ * (R * C ((↑m:ℚ)+1))
      = R * (C ((↑(m+1).factorial : ℕ) : ℚ)⁻¹ * C ((↑m:ℚ)+1)) by ring]
  rw [← map_mul, hc]
  rw [mul_comm]

/-- 48. Example: differences of binomial coefficients: `Δ binom x n = binom x (n-1)`, and
generally `Δ^k binom x n = binom x (n-k)` (stated for the binomial polynomial
`choosePoly 0 n`, which evaluates to `binom x n`). -/
theorem diffK_choosePoly (n k : ℕ) :
    diffK k (choosePoly 0 n) = if k ≤ n then choosePoly 0 (n - k) else 0 := by
  induction k generalizing n with
  | zero =>
    rw [diffK, Function.iterate_zero, id_eq, if_pos (Nat.zero_le n), Nat.sub_zero]
  | succ k ih =>
    have hsucc : diffK (k+1) (choosePoly 0 n)
        = (diffK k (choosePoly 0 n)).comp (X + 1) - diffK k (choosePoly 0 n) := by
      rw [diffK, Function.iterate_succ_apply']
      rfl
    rw [hsucc]
    rcases lt_or_ge n k with hn | hn
    · have h0 : diffK k (choosePoly 0 n) = 0 := by
        rw [ih]
        rw [if_neg (by omega)]
      rw [h0]
      rw [show ((0 : ℚ[X]).comp (X + 1) - 0) = 0 by simp]
      rw [if_neg (by omega)]
    · rw [ih, if_pos (by omega : k ≤ n)]
      rcases Nat.eq_or_lt_of_le hn with hnk | hnk
      · subst hnk
        rw [Nat.sub_self]
        have h0 : choosePoly 0 0 = 1 := by rw [choosePoly_eq']; simp
        rw [h0]
        rw [show comp (1 : ℚ[X]) (X + 1) - 1 = 0 by
          rw [one_comp, sub_self]]
        rw [if_neg (by omega)]
      · rw [show n - k = (n - k - 1) + 1 by omega]
        rw [show ∀ m : ℕ, (choosePoly 0 (m+1)).comp (X + 1) - choosePoly 0 (m+1) = choosePoly 0 m
          from fun m => choosePoly_diff m]
        rw [if_pos (by omega : k + 1 ≤ n)]
        rw [show n - k - 1 = n - (k + 1) by omega]


private lemma diffK_succ' (k : ℕ) (f : ℚ[X]) : diffK (k+1) f = (diffK k f).comp (X + 1) - diffK k f := by
  rw [diffK, Function.iterate_succ_apply']
  rfl

private lemma diffK_zero (k : ℕ) : diffK k (0 : ℚ[X]) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diffK_succ', ih]
    simp

private lemma diffK_add' (k : ℕ) (f g : ℚ[X]) : diffK k (f + g) = diffK k f + diffK k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diffK_succ', ih, diffK_succ', diffK_succ', add_comp]
    abel

private lemma diffK_C_mul (k : ℕ) (c : ℚ) (f : ℚ[X]) : diffK k (C c * f) = C c * diffK k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diffK_succ', ih, diffK_succ']
    rw [mul_comp, C_comp, ← mul_sub]

private lemma diffK_sum' (k : ℕ) (s : Finset ℕ) (f : ℕ → ℚ[X]) :
    diffK k (∑ i ∈ s, f i) = ∑ i ∈ s, diffK k (f i) := by
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact diffK_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, diffK_add', ih]
/-- 49. Example: differences of `f = ∑ bᵢ binom x i`: `Δ^k f = ∑_{k ≤ i ≤ n} bᵢ binom x (i-k)`
for `k ≤ n`, and `0` for `k > n`. -/
theorem diffK_newton_series (n : ℕ) (b : ℕ → ℚ) (k : ℕ) :
    (let f : ℚ[X] := ∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly 0 i
     (k ≤ n → diffK k f
        = ∑ i ∈ Finset.range (n + 1), if k ≤ i then C (b i) * choosePoly 0 (i - k) else 0) ∧
    (n < k → diffK k f = 0)) := by
  dsimp only
  constructor
  · intro hk
    rw [diffK_sum']
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [diffK_C_mul]
    by_cases hki : k ≤ i
    · rw [if_pos hki]
      rw [show diffK k (choosePoly 0 i) = choosePoly 0 (i - k) from by
        rw [diffK_choosePoly, if_pos hki]]
    · rw [if_neg hki]
      rw [show diffK k (choosePoly 0 i) = 0 from by
        rw [diffK_choosePoly, if_neg hki]]
      rw [mul_zero]
  · intro hnk
    rw [diffK_sum']
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [diffK_C_mul]
    rw [show diffK k (choosePoly 0 i) = 0 from by
      rw [diffK_choosePoly, if_neg (by omega)]]
    rw [mul_zero]

private lemma diffK_comp_shift (k : ℕ) (f : ℚ[X]) :
    (diffK k f).comp (X + 1) = diffK k (f.comp (X + 1)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ihk =>
    rw [show diffK (k+1) f = (diffK k f).comp (X + 1) - diffK k f from diffK_succ' k f,
      show diffK (k+1) (f.comp (X + 1)) = (diffK k (f.comp (X + 1))).comp (X + 1) - diffK k (f.comp (X + 1)) from diffK_succ' k (f.comp (X + 1))]
    rw [show (diffK k (f.comp (X + 1))).comp (X + 1) = diffK k ((f.comp (X + 1)).comp (X + 1)) from ihk (f.comp (X + 1))]
    rw [show (diffK k f).comp (X + 1) = diffK k (f.comp (X + 1)) from ihk f]
    rw [show (diffK k (f.comp (X + 1)) - diffK k f).comp (X + 1)
        = (diffK k (f.comp (X + 1))).comp (X + 1) - (diffK k f).comp (X + 1) by
      rw [sub_comp]]
    rw [ihk (f.comp (X + 1))]
    rw [ihk f]

private lemma comp_X_add_one (a : ℚ) : (X + C a : ℚ[X]).comp (X + 1) = X + C (a + 1) := by
  rw [add_comp, X_comp, C_comp]
  rw [show ((1 : ℚ[X])) = C (1:ℚ) by simp]
  rw [add_assoc, ← C_add]
  norm_num
  ring

private lemma binomial_diff_sum (A : ℕ → ℚ[X]) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), C (((-1:ℚ)^i) * (Nat.choose k i : ℚ)) * (A i - A (i+1)))
    = ∑ j ∈ Finset.range (k+2), C (((-1:ℚ)^j) * (Nat.choose (k+1) j : ℚ)) * A j := by
  have h1 : (∑ i ∈ Finset.range (k+1), C (((-1:ℚ)^i) * (Nat.choose k i : ℚ)) * (A i - A (i+1)))
      = (∑ i ∈ Finset.range (k+1), C (((-1:ℚ)^i) * (Nat.choose k i : ℚ)) * A i)
      - (∑ i ∈ Finset.range (k+1), C (((-1:ℚ)^i) * (Nat.choose k i : ℚ)) * A (i+1)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have h2 : (∑ i ∈ Finset.range (k+1), C (((-1:ℚ)^i) * (Nat.choose k i : ℚ)) * A (i+1))
      = ∑ j ∈ Finset.range (k+2), C (if j = 0 then 0 else ((-1:ℚ)^(j-1)) * (Nat.choose k (j-1) : ℚ)) * A j := by
    conv_rhs => rw [Finset.sum_range_succ']
    rw [show C (if 0 = 0 then 0 else ((-1:ℚ)^(0-1)) * (Nat.choose k (0-1) : ℚ)) * A 0 = 0 by rw [if_pos rfl]; simp]
    rw [add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_neg (by omega : i + 1 ≠ 0)]
    rw [show i + 1 - 1 = i by omega]
  have h3 : (∑ i ∈ Finset.range (k+1), C (((-1:ℚ)^i) * (Nat.choose k i : ℚ)) * A i)
      = ∑ j ∈ Finset.range (k+2), C (((-1:ℚ)^j) * (Nat.choose k j : ℚ)) * A j := by
    rw [show (∑ j ∈ Finset.range (k+2), C (((-1:ℚ)^j) * (Nat.choose k j : ℚ)) * A j)
        = (∑ j ∈ Finset.range (k+1), C (((-1:ℚ)^j) * (Nat.choose k j : ℚ)) * A j)
        + C (((-1:ℚ)^(k+1)) * (Nat.choose k (k+1) : ℚ)) * A (k+1) from Finset.sum_range_succ _ (k+1)]
    rw [show Nat.choose k (k+1) = 0 from Nat.choose_eq_zero_of_lt (by omega)]
    rw [show C (((-1:ℚ)^(k+1)) * ((0:ℕ):ℚ)) = 0 by norm_num]
    rw [zero_mul, add_zero]
  rw [h1, h2, h3, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rcases j with _ | j
  · rw [show (0:ℕ) = 0 by rfl, if_pos rfl, show Nat.choose k 0 = 1 from Nat.choose_zero_right _]
    rw [show Nat.choose (k+1) 0 = 1 from Nat.choose_zero_right _]
    norm_num
  · rw [if_neg (by omega : j+1 ≠ 0)]
    rw [show (j+1-1:ℕ) = j by omega]
    rw [show (Nat.choose (k+1) (j+1) : ℚ) = (Nat.choose k (j+1) : ℚ) + (Nat.choose k j : ℚ) by
      rw [Nat.choose_succ_succ]
      push_cast
      ring]
    rw [show ((-1:ℚ)^(j+1)) = -((-1:ℚ)^j) by rw [pow_succ]; ring]
    rw [← sub_mul]
    rw [show C (-((-1:ℚ)^j) * ↑(Nat.choose k (j+1))) - C ((-1:ℚ)^j * ↑(Nat.choose k j))
        = C (-((-1:ℚ)^j) * (↑(Nat.choose k (j+1)) + ↑(Nat.choose k j))) by
      rw [← C_sub]
      congr 1
      ring]

private lemma pascal_alt_sum (g : ℕ → ℚ[X]) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), C (((-1:ℚ)^i) * (Nat.choose k i : ℚ)) * (g (k+1-i) - g (k-i)))
    = ∑ i ∈ Finset.range (k + 2), C (((-1:ℚ)^i) * (Nat.choose (k+1) i : ℚ)) * g (k+1-i) := by
  have h := binomial_diff_sum (fun i => g (k+1-i)) k
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 2
  rw [show k + 1 - (i+1) = k - i by omega]

/-- 50. Theorem: `Δ^k f(x) = ∑_{i ≤ k} (-1)^i binom k i f(x + k - i)`. -/
theorem diffK_formula (f : ℚ[X]) (k : ℕ) :
    diffK k f = ∑ i ∈ Finset.range (k + 1),
      C (((-1 : ℚ) ^ i) * (Nat.choose k i : ℚ)) * f.comp (X + C ((k - i : ℕ) : ℚ)) := by
  induction k generalizing f with
  | zero =>
    rw [diffK, Function.iterate_zero, id_eq, Finset.range_one, Finset.sum_singleton,
      Nat.choose_self, Nat.sub_zero]
    simp
  | succ k ih =>
    rw [diffK_succ']
    rw [show (diffK k f).comp (X + 1) = diffK k (f.comp (X + 1)) from diffK_comp_shift k f]
    rw [show diffK k (f.comp (X + 1)) = (diffK k f).comp (X + 1) from (diffK_comp_shift k f).symm]
    rw [ih f]
    have hcomp : (∑ i ∈ Finset.range (k + 1), C (((-1 : ℚ) ^ i) * (Nat.choose k i : ℚ)) * f.comp (X + C ((k - i : ℕ) : ℚ))).comp (X + 1)
        = ∑ i ∈ Finset.range (k + 1), C (((-1 : ℚ) ^ i) * (Nat.choose k i : ℚ)) * f.comp (X + C ((k+1 - i : ℕ) : ℚ)) := by
      rw [sum_comp]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [mul_comp, C_comp]
      congr 1
      rw [comp_assoc]
      congr 1
      rw [comp_X_add_one]
      congr 1
      rw [show k+1-i = (k-i)+1 by omega]
      push_cast
      ring
    rw [hcomp, ← Finset.sum_sub_distrib]
    have hgoal : (∑ i ∈ Finset.range (k + 1), (C (((-1 : ℚ) ^ i) * (Nat.choose k i : ℚ)) * f.comp (X + C ((k+1 - i : ℕ) : ℚ))
          - C (((-1 : ℚ) ^ i) * (Nat.choose k i : ℚ)) * f.comp (X + C ((k - i : ℕ) : ℚ))))
        = ∑ i ∈ Finset.range (k + 1), C (((-1 : ℚ) ^ i) * (Nat.choose k i : ℚ))
          * (f.comp (X + C ((k+1 - i : ℕ) : ℚ)) - f.comp (X + C ((k - i : ℕ) : ℚ))) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hgoal]
    exact pascal_alt_sum (fun j => f.comp (X + C (j : ℚ))) k

/-- 51. Theorem (Newton's formula): if `f` has degree `≤ n`, then
`f(x) = f(0) binom x 0 + Δf(0) binom x 1 + … + Δ^n f(0) binom x n`. -/
theorem newton_formula_poly (n : ℕ) (f : ℚ[X]) (hf : f.natDegree ≤ n) :
    f = ∑ i ∈ Finset.range (n + 1), C ((diffK i f).eval 0) * choosePoly 0 i := by
  obtain ⟨b, hb⟩ := (newton_expansion 0 n f hf).1
  have hb' : ∀ i ≤ n, b i = (diffK i f).eval 0 := by
    intro i hin
    have hdiff : ∀ t : ℕ, diffK t f = ∑ j ∈ Finset.range (n + 1), C (b j) * diffK t (choosePoly 0 j) := by
      intro t
      rw [hb, diffK_sum']
      apply Finset.sum_congr rfl
      intro j hj
      exact diffK_C_mul t (b j) (choosePoly 0 j)
    have hev : (diffK i f).eval 0
        = ∑ j ∈ Finset.range (n + 1), ((C (b j) * diffK i (choosePoly 0 j)).eval 0) := by
      rw [hdiff i, eval_finset_sum]
    rw [hev, Finset.sum_eq_single i]
    · rw [diffK_choosePoly, if_pos le_rfl, Nat.sub_self]
      simp [choosePoly_eq']
    · intro j hj hji
      rw [Finset.mem_range] at hj
      rw [eval_mul, eval_C]
      by_cases hji' : i ≤ j
      · rw [diffK_choosePoly, if_pos hji']
        rw [choosePoly_eq', eval_mul, eval_C, eval_prod,
          Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) (by simp)]
        ring
      · rw [diffK_choosePoly, if_neg hji']
        simp
    · intro hi
      rw [Finset.mem_range] at hi
      exact absurd hin (by omega)
  rw [hb]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hterm : C (b i) * choosePoly 0 i
      = C ((diffK i (∑ i ∈ Finset.range (n + 1), C (b i) * choosePoly 0 i)).eval 0) * choosePoly 0 i := by
    rw [← hb, hb' i (by omega)]
  exact hterm

/-- 52. Example: `∑_{i<m} (a-i)(b-i) = a b binom m 1 + (1-a-b) binom m 2 + 2 binom m 3`;
for `a = b = n` and `m = n+1` this gives `∑ (n-i)^2 = n(n+1)(2n+1)/6`. -/
theorem sum_quadratic_example (a b : ℚ) (m : ℕ) :
    (∑ i ∈ Finset.range m, (a - i) * (b - i)
      = a * b * binom (m : ℚ) 1 + (1 - a - b) * binom (m : ℚ) 2 + 2 * binom (m : ℚ) 3) ∧
    (∑ i ∈ Finset.range (m + 1), ((m : ℚ) - i) ^ 2
      = (m : ℚ) * ((m : ℚ) + 1) * (2 * (m : ℚ) + 1) / 6) := by
  have hc1 : ∀ t : ℕ, binom (t : ℚ) 1 = (t : ℚ) := by
    intro t
    rw [binom, if_neg (by norm_num : (1:ℤ) ≠ 0), if_pos (by norm_num : (0:ℤ) < 1)]
    norm_num [fa, Int.toNat]
  have hc2 : ∀ t : ℕ, binom (t : ℚ) 2 = (t : ℚ) * ((t : ℚ) - 1) / 2 := by
    intro t
    rw [binom, if_neg (by norm_num : (2:ℤ) ≠ 0), if_pos (by norm_num : (0:ℤ) < 2)]
    norm_num [fa, Int.toNat]
  have hc3 : ∀ t : ℕ, binom (t : ℚ) 3 = (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) / 6 := by
    intro t
    rw [binom, if_neg (by norm_num : (3:ℤ) ≠ 0), if_pos (by norm_num : (0:ℤ) < 3)]
    norm_num [fa, Int.toNat]
  constructor
  · induction m with
    | zero => norm_num [binom, fa, Int.toNat]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hc1, hc2, hc3]
      have h1 : binom (((m + 1 : ℕ)) : ℚ) 1 = binom (m : ℚ) 1 + 1 := by
        rw [hc1, hc1]; push_cast; ring
      have h2 : binom (((m + 1 : ℕ)) : ℚ) 2 = binom (m : ℚ) 2 + binom (m : ℚ) 1 := by
        rw [hc2, hc2, hc1]; push_cast; ring
      have h3 : binom (((m + 1 : ℕ)) : ℚ) 3 = binom (m : ℚ) 3 + binom (m : ℚ) 2 := by
        rw [hc3, hc3, hc2]; push_cast; ring
      rw [h1, h2, h3, hc1, hc2, hc3]
      ring
  · have hsq : ∀ t : ℕ, (∑ j ∈ Finset.range t, (j : ℚ) ^ 2)
        = (t : ℚ) * ((t : ℚ) - 1) * (2 * (t : ℚ) - 1) / 6 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    rw [show ∑ i ∈ Finset.range (m + 1), ((m : ℚ) - i) ^ 2
        = ∑ j ∈ Finset.range (m + 1), (j : ℚ) ^ 2 from by
      rw [← Finset.sum_range_reflect (fun j : ℕ => (j : ℚ) ^ 2) (m + 1)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hle : i ≤ m := by omega
      have hcast : ((m + 1 - 1 - i : ℕ) : ℚ) = (m : ℚ) - (i : ℚ) := by
        rw [show m + 1 - 1 - i = m - i by omega, Nat.cast_sub hle]
      rw [hcast]]
    rw [hsq]
    push_cast
    ring_nf
/-- 53. Theorem: if `f(x) = ∑ aᵢ x^i` has degree `≤ n` and vanishes at `n+1` distinct
points `x₀, …, xₙ`, then all `aᵢ = 0`. -/
theorem poly_eq_zero_of_roots (n : ℕ) (a : ℕ → ℚ) (xs : Fin (n + 1) → ℚ)
    (hxs : Function.Injective xs)
    (hroot : ∀ i : Fin (n + 1), (∑ j ∈ Finset.range (n + 1), a j * (xs i) ^ j) = 0) :
    ∀ j ∈ Finset.range (n + 1), a j = 0 := by
  set p : ℚ[X] := ∑ j ∈ Finset.range (n + 1), C (a j) * X ^ j with hp
  have hdeg : p.natDegree ≤ n := by
    refine le_trans (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    constructor
    · exact Nat.zero_le n
    · intro j hj
      rw [Function.comp_apply]
      refine le_trans (natDegree_C_mul_le _ _) ?_
      rw [natDegree_X_pow]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hroot' : ∀ i : Fin (n + 1), eval (xs i) p = 0 := by
    intro i
    rw [hp, eval_finset_sum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    exact hroot i
  have hzero : p = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hxs hroot' (by
      rw [Fintype.card_fin]
      exact lt_of_le_of_lt hdeg (Nat.lt_succ_self n))
  intro j hj
  have hcoeff : p.coeff j = 0 := by rw [hzero]; simp
  rw [hp, finset_sum_coeff] at hcoeff
  simp only [coeff_C_mul, coeff_X_pow] at hcoeff
  rw [Finset.sum_congr rfl ?_] at hcoeff
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) j a, if_pos hj] at hcoeff
    exact hcoeff
  · intro x hx
    by_cases hxj : j = x
    · simp [hxj]
    · simp [hxj]

/-- 54. Theorem: if `f(x) = ∑ aᵢ x^i`, `g(x) = ∑ bᵢ x^i` with `n ≥ m ≥ 0` agree at `n+1`
distinct points, then `aᵢ = bᵢ` for `i ≤ m` and `aᵢ = 0` for `m < i ≤ n`. -/
theorem poly_eq_of_values (n m : ℕ) (hmn : m ≤ n) (a b : ℕ → ℚ) (xs : Fin (n + 1) → ℚ)
    (hxs : Function.Injective xs)
    (h : ∀ i : Fin (n + 1), (∑ j ∈ Finset.range (n + 1), a j * (xs i) ^ j)
      = (∑ j ∈ Finset.range (m + 1), b j * (xs i) ^ j)) :
    (∀ i ∈ Finset.range (m + 1), a i = b i) ∧
    (∀ i ∈ Finset.range (n + 1), m < i → a i = 0) := by
  set c : ℕ → ℚ := fun j => if j ∈ Finset.range (m + 1) then a j - b j else a j with hc
  have hroot : ∀ i : Fin (n + 1), (∑ j ∈ Finset.range (n + 1), c j * (xs i) ^ j) = 0 := by
    intro i
    have hsum : (∑ j ∈ Finset.range (n + 1), c j * (xs i) ^ j)
        = (∑ j ∈ Finset.range (n + 1), a j * (xs i) ^ j)
          - (∑ j ∈ Finset.range (m + 1), b j * (xs i) ^ j) := by
      have h1 : (∑ j ∈ Finset.range (m + 1), b j * (xs i) ^ j)
          = ∑ j ∈ Finset.range (n + 1), if j ∈ Finset.range (m + 1)
              then b j * (xs i) ^ j else 0 := by
        rw [Finset.sum_ite_mem,
          Finset.inter_eq_right.mpr (Finset.range_subset.mpr (by omega))]
      have hmain : ∀ j ∈ Finset.range (n + 1), c j * (xs i) ^ j
          = a j * (xs i) ^ j
            - (if j ∈ Finset.range (m + 1) then b j * (xs i) ^ j else 0) := by
        intro j hj
        by_cases hjm : j ∈ Finset.range (m + 1)
        · simp only [hc, hjm, if_true]; ring
        · simp only [hc, hjm, if_false]; ring
      calc (∑ j ∈ Finset.range (n + 1), c j * (xs i) ^ j)
          = ∑ j ∈ Finset.range (n + 1), (a j * (xs i) ^ j
              - (if j ∈ Finset.range (m + 1) then b j * (xs i) ^ j else 0)) :=
            Finset.sum_congr rfl hmain
        _ = (∑ j ∈ Finset.range (n + 1), a j * (xs i) ^ j)
              - (∑ j ∈ Finset.range (n + 1), if j ∈ Finset.range (m + 1)
                  then b j * (xs i) ^ j else 0) := Finset.sum_sub_distrib
        _ = (∑ j ∈ Finset.range (n + 1), a j * (xs i) ^ j)
              - (∑ j ∈ Finset.range (m + 1), b j * (xs i) ^ j) := by rw [h1]
    rw [hsum, h i, sub_self]
  constructor
  · intro i hi
    have hi' : i ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range] at hi ⊢; omega
    have hci := poly_eq_zero_of_roots n c xs hxs hroot i hi'
    rw [hc] at hci
    simp [hi] at hci
    linarith
  · intro i hi hmi
    have hci := poly_eq_zero_of_roots n c xs hxs hroot i hi
    rw [hc] at hci
    have hnot : i ∉ Finset.range (m + 1) := by
      rw [Finset.mem_range]; omega
    simp [hnot] at hci
    exact hci

/-! ## Auxiliary lemmas -/

/-- `binom (n : ℚ) k = n.choose k` for natural `n`, `k` (local copy). -/
private lemma vbin_choose (n k : ℕ) :
    binom (n : ℚ) (k : ℤ) = (n.choose k : ℚ) := by
  induction k with
  | zero => rw [Nat.cast_zero, binom, if_pos rfl]; norm_num
  | succ k ih =>
    have hk : ((k : ℤ) + 1) ≠ 0 := by omega
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring]
    rw [(binom_properties (n : ℚ) 0 ((k : ℤ) + 1)).1 hk]
    rw [show ((k : ℤ) + 1 - 1) = (k : ℤ) by ring, ih]
    rw [show ((((k : ℤ) + 1) : ℤ) : ℚ) = ((k : ℚ) + 1) by push_cast; ring]
    rw [div_eq_iff (by positivity : ((k : ℚ) + 1) ≠ 0)]
    rcases le_or_lt k n with hkn | hkn
    · have h : (n.choose k : ℚ) * ((n : ℚ) - k) = (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
        have h2 := congrArg (fun t : ℕ => (t : ℚ)) (Nat.choose_succ_right_eq n k)
        push_cast at h2
        rw [Nat.cast_sub hkn] at h2
        linarith [h2]
      rw [show ((n : ℚ) - ((k : ℚ) + 1 - 1)) = ((n : ℚ) - k) by ring]
      exact h
    · rw [Nat.choose_eq_zero_of_lt hkn, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
      simp

/-- Coefficient of `(1 - X) ^ n`: `(-1) ^ k * n.choose k`. -/
private lemma coeff_one_sub_X_pow (n k : ℕ) :
    ((1 - X : ℚ[X]) ^ n).coeff k = (-1 : ℚ) ^ k * (n.choose k : ℚ) := by
  have h : (1 - X : ℚ[X]) = C (-1) * (X + C (-1)) := by
    rw [C_neg, C_1]
    ring
  rw [h, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
  rcases le_or_lt k n with hkn | hkn
  · have hpar : (-1 : ℚ) ^ n * (-1) ^ (n - k) = (-1) ^ k := by
      rw [← pow_add]
      have he : n + (n - k) = k + 2 * (n - k) := by omega
      rw [he, pow_add, pow_mul]
      norm_num
    rw [← mul_assoc, hpar]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

/-- Coefficient of `(1 - X ^ 2) ^ n`: `(-1) ^ (m/2) * n.choose (m/2)` for even `m`, else `0`. -/
private lemma coeff_one_sub_X_sq_pow (n m : ℕ) :
    ((1 - X ^ 2 : ℚ[X]) ^ n).coeff m
      = if Even m then (-1 : ℚ) ^ (m / 2) * (n.choose (m / 2) : ℚ) else 0 := by
  have h : (expand ℚ 2 (1 - X)) = (1 - X ^ 2 : ℚ[X]) := by
    rw [map_sub, map_one, expand_X]
  rw [← h, ← map_pow, coeff_expand (by norm_num : 0 < 2), coeff_one_sub_X_pow]
  have hiff : (2 ∣ m) ↔ Even m := by rw [Nat.even_iff, Nat.dvd_iff_mod_eq_zero]
  by_cases hm : Even m
  · rw [if_pos (hiff.mpr hm), if_pos hm]
  · rw [if_neg (hiff.not.mpr hm), if_neg hm]

/-! ## The main identity -/

private lemma alt_sq_sum_nat (n m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ((-1 : ℚ) ^ i) * binom (n : ℚ) (i : ℤ)
        * binom (n : ℚ) ((m : ℤ) - i))
      = if Even m then (-1 : ℚ) ^ (m / 2) * binom (n : ℚ) (m / 2) else 0 := by
  -- Rewrite every `binom` as a `Nat.choose`.
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ((-1 : ℚ) ^ i) * binom (n : ℚ) (i : ℤ) * binom (n : ℚ) ((m : ℤ) - i)
        = ((-1 : ℚ) ^ i) * (n.choose i : ℚ) * (n.choose (m - i) : ℚ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have him : i ≤ m := by omega
    rw [vbin_choose n i, show (m : ℤ) - (i : ℤ) = ((m - i : ℕ) : ℤ) by
      rw [Nat.cast_sub him], vbin_choose n (m - i)]
  rw [Finset.sum_congr rfl hterm]
  -- Identify the sum with a coefficient of `(1 - X) ^ n * (1 + X) ^ n`.
  have hcoeff : ((1 - X) ^ n * (1 + X) ^ n : ℚ[X]).coeff m
      = ∑ i ∈ Finset.range (m + 1),
          ((-1 : ℚ) ^ i) * (n.choose i : ℚ) * (n.choose (m - i) : ℚ) := by
    rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => ((1 - X : ℚ[X]) ^ n).coeff a * ((1 + X : ℚ[X]) ^ n).coeff b)]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_one_sub_X_pow, coeff_one_add_X_pow]
  rw [← hcoeff]
  -- `(1 - X) ^ n * (1 + X) ^ n = (1 - X ^ 2) ^ n`.
  have hpoly : ((1 - X) ^ n * (1 + X) ^ n : ℚ[X]) = (1 - X ^ 2) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hpoly, coeff_one_sub_X_sq_pow]
  split_ifs with hm
  · rw [show (m : ℤ) / 2 = ((m / 2 : ℕ) : ℤ) by omega, vbin_choose n (m / 2)]
  · rfl

/-- Alternating square-sum identity for the binomial coefficients, natural case. -/
lemma A_nat (n m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ((-1:ℚ)^i) * binom (n:ℚ) i * binom (n:ℚ) ((m:ℤ) - i))
      = if Even m then ((-1:ℚ)^(m/2)) * binom (n:ℚ) (m/2) else 0 :=
  alt_sq_sum_nat n m


private lemma cp_eval (k : ℕ) (x : ℚ) : (choosePoly 0 k).eval x = binom x (k:ℤ) := by
  rw [choosePoly_eval_any]
  norm_num

-- polynomial version of the alternating square sum
private noncomputable def Spoly (m : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (m + 1), C ((-1:ℚ)^i) * choosePoly 0 i * choosePoly 0 (m - i)

private noncomputable def Tpoly (m : ℕ) : ℚ[X] :=
  if Even m then C ((-1:ℚ)^(m/2)) * choosePoly 0 (m/2) else 0

private lemma Spoly_eval (m : ℕ) (x : ℚ) :
    (Spoly m).eval x = ∑ i ∈ Finset.range (m + 1), ((-1:ℚ)^i) * binom x i * binom x ((m:ℤ) - i) := by
  rw [Spoly, eval_finset_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [eval_mul, eval_mul, eval_C, cp_eval, cp_eval]
  congr 2
  rw [Nat.cast_sub (by omega : i ≤ m)]

private lemma Tpoly_eval (m : ℕ) (x : ℚ) :
    (Tpoly m).eval x = if Even m then ((-1:ℚ)^(m/2)) * binom x (m/2) else 0 := by
  rw [Tpoly]
  by_cases h : Even m
  · rw [if_pos h, if_pos h, eval_mul, eval_C, cp_eval]
    rw [show (((m/2 : ℕ)):ℤ) = (m:ℤ)/2 from by omega]
  · rw [if_neg h, if_neg h, eval_zero]

private lemma binom_alternating_sq_alt (x : ℚ) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ((-1:ℚ)^i) * binom x i * binom x ((m:ℤ) - i))
      = if Even m then ((-1:ℚ)^(m/2)) * binom x (m/2) else 0 := by
  have hpoly : Spoly m = Tpoly m := by
    have hroot : ∀ n : ℕ, (Spoly m - Tpoly m).eval (n:ℚ) = 0 := by
      intro n
      rw [eval_sub, Spoly_eval, Tpoly_eval]
      have := A_nat n m
      rw [this]
      split_ifs <;> ring
    have hinf : Set.Infinite { y : ℚ | IsRoot (Spoly m - Tpoly m) y } := by
      apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n:ℚ))
      · exact fun a b hab => Nat.cast_injective hab
      · intro n
        exact (IsRoot.def).mpr (hroot n)
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ hinf)
  rw [← Spoly_eval m x, ← Tpoly_eval m x, hpoly]



/-- 55. Theorem: `∑_{0 ≤ i ≤ m} (-1)^i binom x i * binom x (m-i)` equals
`(-1)^(m/2) binom x (m/2)` for even `m` and `0` for odd `m`; the special case `x = m`
gives the alternating sum of squares `binom_alternating_sq_self`. -/
theorem binom_alternating_sq (x : ℚ) (m : ℕ) :
    (Even m → (∑ i ∈ Finset.range (m + 1), ((-1 : ℚ) ^ i) * binom x i * binom x ((m : ℤ) - i))
      = ((-1 : ℚ) ^ (m / 2)) * binom x (m / 2)) ∧
    (Odd m → (∑ i ∈ Finset.range (m + 1), ((-1 : ℚ) ^ i) * binom x i * binom x ((m : ℤ) - i))
      = 0) := by
  have h := binom_alternating_sq_alt x m
  constructor
  · intro hm
    rw [if_pos hm] at h
    exact h
  · intro hm
    rw [if_neg (Nat.not_even_iff_odd.mpr hm)] at h
    exact h

/-- Special case `x = m` of item 55: the alternating sum of squares of binomial coefficients
`∑_{0 ≤ i ≤ m} (-1)^i (binom m i)^2` equals `(-1)^(m/2) binom m (m/2)` for even `m` and `0`
for odd `m`. -/
theorem binom_alternating_sq_self (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℚ) ^ i * (binom (m : ℚ) i) ^ 2
      = if Even m then (-1 : ℚ) ^ (m / 2) * binom (m : ℚ) (m / 2) else 0 := by
  have h := binom_alternating_sq (m : ℚ) m
  have hsum : (∑ i ∈ Finset.range (m + 1), (-1 : ℚ) ^ i * (binom (m : ℚ) i) ^ 2)
      = ∑ i ∈ Finset.range (m + 1),
          (-1 : ℚ) ^ i * binom (m : ℚ) i * binom (m : ℚ) ((m : ℤ) - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hs := (binom_properties (m : ℚ) (m : ℤ) (i : ℤ)).2.2.2.2.2.2.2.2.2.2
      (by positivity : (0 : ℤ) ≤ (m : ℤ))
    have hbin : binom (m : ℚ) ((m : ℤ) - (i : ℤ)) = binom (m : ℚ) (i : ℤ) := by
      simpa using hs.symm
    rw [hbin]
    ring
  rw [hsum]
  by_cases hm : Even m
  · rw [if_pos hm]
    exact h.1 hm
  · rw [if_neg hm]
    exact h.2 (Nat.not_even_iff_odd.mp hm)

private lemma binom_nat_lt_zero_aux (i j : ℕ) (hij : i < j) : binom (i : ℚ) (j : ℤ) = 0 :=
  (binom_properties 0 (i : ℤ) (j : ℤ)).2.2.2.2.2.2.2.2.2.1 (by positivity) (by omega)

private lemma neg_one_pow_eq_of_even_add_aux {p q : ℕ} (h : Even (p + q)) :
    (-1 : ℚ) ^ p = (-1 : ℚ) ^ q := by
  have h1 : (-1 : ℚ) ^ (p + q) = 1 := h.neg_one_pow
  have h2 : (-1 : ℚ) ^ (p + p) = 1 := (show Even (p + p) from ⟨p, by omega⟩).neg_one_pow
  rw [pow_add] at h1 h2
  exact mul_left_cancel₀ (pow_ne_zero p (by norm_num : (-1 : ℚ) ≠ 0)) (h2.trans h1.symm)

private lemma sum_fin_range_eq_aux (s k : ℕ) (hks : k < s) (f : ℕ → ℚ)
    (hf : ∀ j, k < j → j < s → f j = 0) :
    (∑ j : Fin s, f j) = ∑ j ∈ Finset.range (k + 1), f j := by
  rw [Fin.sum_univ_eq_sum_range f s]
  exact (Finset.sum_subset (Finset.range_subset.mpr (by omega))
    (fun j hjs hjk => hf j (by simp only [Finset.mem_range] at hjk; omega)
      (by simp only [Finset.mem_range] at hjs; omega))).symm

/-- The matrix `S_k` with `[S_k]_{i,j} = (-1)^j binom i j` (zero-based indices). -/
noncomputable def SmatFalling (s : ℕ) : Matrix (Fin s) (Fin s) ℚ :=
  fun i j => (-1 : ℚ) ^ (j : ℕ) * binom (i : ℚ) (j : ℤ)

private lemma SmatFalling_mul_self (s : ℕ) : SmatFalling s * SmatFalling s = 1 := by
  classical
  by_cases hs : s = 0
  · subst hs
    exact Subsingleton.elim _ _
  have hs' : 0 < s := Nat.pos_of_ne_zero hs
  have hPQ := (Pmat_Qmat_Dmat s hs').1
  have hD : Dmat s = Matrix.diagonal (fun j : Fin s => (-1 : ℚ) ^ (j : ℕ)) := by
    ext i j
    rw [Dmat, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; rw [if_pos rfl]
    · rw [if_neg h, if_neg h]
  have hSP : SmatFalling s = PmatFalling s * Dmat s := by
    ext i j
    rw [hD, Matrix.mul_diagonal]
    simp [SmatFalling, PmatFalling, mul_comm]
  have hQD := (Pmat_Qmat_Dmat s hs').2.2.2.2.2
  rw [hSP]
  calc (PmatFalling s * Dmat s) * (PmatFalling s * Dmat s)
      = PmatFalling s * (Dmat s * PmatFalling s * Dmat s) := by
        simp only [Matrix.mul_assoc]
    _ = PmatFalling s * QmatFalling s := by rw [← hQD]
    _ = 1 := hPQ

/-- 56. Theorem: for nonnegative integers `m`, `n`,
`∑_{0 ≤ u ≤ m} (-1)^(m-u) binom m u binom u n = δ_{m,n}`. -/
theorem binom_upper_inv (m n : ℕ) :
    ∑ u ∈ Finset.range (m + 1), (-1 : ℚ) ^ (m - u) * binom (m : ℚ) (u : ℤ)
      * binom (u : ℚ) (n : ℤ) = if m = n then 1 else 0 := by
  classical
  rcases le_or_gt n m with hnm | hmn
  · have hQ := (Pmat_Qmat_Dmat (m + 1) (by omega)).2.1
    have hentry := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ =>
      M ⟨m, by omega⟩ ⟨n, by omega⟩) hQ
    dsimp only at hentry
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    rw [Finset.sum_fin_eq_sum_range] at hentry
    have hterm : ∀ u ∈ Finset.range (m + 1),
        (if h : u < m + 1 then
          QmatFalling (m + 1) ⟨m, by omega⟩ ⟨u, h⟩
            * PmatFalling (m + 1) ⟨u, h⟩ ⟨n, by omega⟩
          else 0)
        = (-1 : ℚ) ^ (m - u) * binom (m : ℚ) (u : ℤ) * binom (u : ℚ) (n : ℤ) := by
      intro u hu
      have hu' : u ≤ m := by simp only [Finset.mem_range] at hu; omega
      rw [dif_pos (by omega : u < m + 1)]
      simp only [QmatFalling, PmatFalling, Fin.val_mk]
      have hexp : ((m : ℤ) - (u : ℤ)) = ((m - u : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
    rw [Finset.sum_congr rfl hterm] at hentry
    rw [hentry]
    by_cases hmn' : m = n
    · subst hmn'
      simp
    · have hne : (⟨m, by omega⟩ : Fin (m + 1)) ≠ ⟨n, by omega⟩ := by
        intro h
        exact hmn' (congrArg Fin.val h)
      simp [hmn', hne]
  · rw [if_neg (by omega : ¬ m = n)]
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.mem_range] at hu
    rw [binom_nat_lt_zero_aux u n (by omega), mul_zero]

/-- 57. Theorem: if `b k = ∑_{0 ≤ i ≤ k} (-1)^i binom k i a i` for all `k ≤ m`, then
`a l = ∑_{0 ≤ j ≤ l} (-1)^j binom l j b j` for all `l ≤ m`. -/
theorem binom_inversion_signed (m : ℕ) (a b : ℕ → ℚ)
    (h : ∀ k, k ≤ m → b k = ∑ i ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ i * binom (k : ℚ) (i : ℤ) * a i) :
    ∀ l, l ≤ m → a l = ∑ j ∈ Finset.range (l + 1),
      (-1 : ℚ) ^ j * binom (l : ℚ) (j : ℤ) * b j := by
  classical
  intro l hl
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := SmatFalling (m + 1)
  have hS_mul : S * S = 1 := SmatFalling_mul_self (m + 1)
  have hv : (fun k : Fin (m + 1) => b k) = S *ᵥ (fun i : Fin (m + 1) => a i) := by
    ext k
    simp only [Matrix.mulVec, dotProduct, S, SmatFalling]
    rw [sum_fin_range_eq_aux (m + 1) k k.isLt
      (fun j : ℕ => (-1 : ℚ) ^ j * binom ((k : ℕ) : ℚ) (j : ℤ) * a j) ?_]
    · exact h k (by omega)
    · intro j hkj hjs
      dsimp only
      simp [binom_nat_lt_zero_aux ((k : ℕ)) j hkj]
  have hinv : S *ᵥ (fun k : Fin (m + 1) => b k) = (fun i : Fin (m + 1) => a i) := by
    rw [hv, Matrix.mulVec_mulVec, hS_mul, Matrix.one_mulVec]
  have hl' := congrFun hinv ⟨l, by omega⟩
  simp only at hl'
  rw [← hl']
  simp only [Matrix.mulVec, dotProduct, S, SmatFalling]
  rw [sum_fin_range_eq_aux (m + 1) l (by omega)
    (fun j : ℕ => (-1 : ℚ) ^ j * binom (l : ℚ) (j : ℤ) * b j) ?_]
  intro j hlj hjs
  dsimp only
  simp [binom_nat_lt_zero_aux l j hlj]

/-- 58. Theorem: for `a b : ℕ → ℚ` and `m : ℕ`, the binomial transform
`b k = ∑_{0 ≤ i ≤ k} binom k i a i` for all `k ≤ m` holds if and only if the inverse
formula `a l = ∑_{0 ≤ j ≤ l} (-1)^(l+j) binom l j b j` holds for all `l ≤ m`. -/
theorem binom_inversion_pascal (m : ℕ) (a b : ℕ → ℚ) :
    (∀ k, k ≤ m → b k = ∑ i ∈ Finset.range (k + 1), binom (k : ℚ) (i : ℤ) * a i) ↔
    (∀ l, l ≤ m → a l = ∑ j ∈ Finset.range (l + 1),
      (-1 : ℚ) ^ (l + j) * binom (l : ℚ) (j : ℤ) * b j) := by
  classical
  have hq : ∀ (l j : ℕ), j ≤ l →
      (-1 : ℚ) ^ ((l : ℤ) - (j : ℤ)) = (-1 : ℚ) ^ (l + j) := by
    intro l j hlj
    have hexp : ((l : ℤ) - (j : ℤ)) = ((l - j : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    exact neg_one_pow_eq_of_even_add_aux
      (show Even ((l - j) + (l + j)) from ⟨l, by omega⟩)
  constructor
  · intro h l hl
    have hv : (fun k : Fin (m + 1) => b k) =
        PmatFalling (m + 1) *ᵥ (fun i : Fin (m + 1) => a i) := by
      ext k
      simp only [Matrix.mulVec, dotProduct, PmatFalling]
      rw [sum_fin_range_eq_aux (m + 1) k k.isLt
        (fun j : ℕ => binom ((k : ℕ) : ℚ) (j : ℤ) * a j) ?_]
      · exact h k (by omega)
      · intro j hkj hjs
        dsimp only
        simp [binom_nat_lt_zero_aux ((k : ℕ)) j hkj]
    have hinv : QmatFalling (m + 1) *ᵥ (fun k : Fin (m + 1) => b k) =
        (fun i : Fin (m + 1) => a i) := by
      rw [hv, Matrix.mulVec_mulVec, (Pmat_Qmat_Dmat (m + 1) (by omega)).2.1,
        Matrix.one_mulVec]
    have hl' := congrFun hinv ⟨l, by omega⟩
    simp only at hl'
    rw [← hl']
    simp only [Matrix.mulVec, dotProduct, QmatFalling]
    rw [sum_fin_range_eq_aux (m + 1) l (by omega)
      (fun j : ℕ => (-1 : ℚ) ^ ((l : ℤ) - (j : ℤ)) * binom (l : ℚ) (j : ℤ) * b j) ?_]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [hq l j (by simp only [Finset.mem_range] at hj; omega)]
    · intro j hlj hjs
      dsimp only
      simp [binom_nat_lt_zero_aux l j hlj]
  · intro h k hk
    have hv : QmatFalling (m + 1) *ᵥ (fun l : Fin (m + 1) => b l) =
        (fun l : Fin (m + 1) => a l) := by
      ext l
      simp only [Matrix.mulVec, dotProduct, QmatFalling]
      rw [sum_fin_range_eq_aux (m + 1) l l.isLt
        (fun j : ℕ => (-1 : ℚ) ^ ((l : ℤ) - (j : ℤ)) * binom (l : ℚ) (j : ℤ) * b j) ?_]
      · rw [h l (by omega)]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hq l j (by simp only [Finset.mem_range] at hj; omega)]
      · intro j hlj hjs
        dsimp only
        simp [binom_nat_lt_zero_aux ((l : ℕ)) j hlj]
    have hinv : PmatFalling (m + 1) *ᵥ (fun l : Fin (m + 1) => a l) =
        (fun k : Fin (m + 1) => b k) := by
      rw [← hv, Matrix.mulVec_mulVec, (Pmat_Qmat_Dmat (m + 1) (by omega)).1,
        Matrix.one_mulVec]
    have hk' := congrFun hinv ⟨k, by omega⟩
    simp only at hk'
    rw [← hk']
    simp only [Matrix.mulVec, dotProduct, PmatFalling]
    rw [sum_fin_range_eq_aux (m + 1) k (by omega)
      (fun j : ℕ => binom (k : ℚ) (j : ℤ) * a j) ?_]
    intro j hkj hjs
    dsimp only
    simp [binom_nat_lt_zero_aux k j hkj]

/-- 59. Theorem: with `R_k = QmatFalling k` (its entry is `(-1)^(i-j) binom i j =
(-1)^(i+j) binom i j` on nonzero entries), `T_k = PmatFalling k` and
`S_k = SmatFalling k`, we have `R_k T_k = T_k R_k = I` and `S_k S_k = I`. -/
theorem Pmat_Qmat_Smat_mul_one (s : ℕ) :
    QmatFalling s * PmatFalling s = 1 ∧ PmatFalling s * QmatFalling s = 1 ∧
      SmatFalling s * SmatFalling s = 1 := by
  by_cases hs : s = 0
  · subst hs
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hs' : 0 < s := Nat.pos_of_ne_zero hs
  exact ⟨(Pmat_Qmat_Dmat s hs').2.1, (Pmat_Qmat_Dmat s hs').1, SmatFalling_mul_self s⟩
end Det
