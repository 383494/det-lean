import DetLean.Chapter.«004_MatrixMultiplication»

/-!
# Resultants

The Sylvester matrix and the resultant of two polynomials, the column and
Bezout descriptions, the sign under swapping, the recursive formula,
factorization and common-root criteria, invariance under adding a multiple,
derivatives with the product rule, the factor theorem, Viete's formulas,
multiple roots, the discriminant, and resultants of products and compositions.
-/

namespace Det

open Matrix

/-! ## Polynomials and the Sylvester matrix -/

/-- Coefficient function with `0` outside `0, …, n`. -/
def coeffOf (a : ℕ → ℤ) (n : ℕ) : ℤ → ℤ := fun k => if 0 ≤ k ∧ k ≤ n then a k.toNat else 0

/-- For degree `0`, the coefficient function is `a 0` at `0` and `0` elsewhere. -/
theorem coeffOf_zero (a : ℕ → ℤ) (k : ℤ) : coeffOf a 0 k = if k = 0 then a 0 else 0 := by
  rw [coeffOf]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [if_neg hk, if_neg]
    intro h
    omega


/-- 1. Assumption: `n`, `m` are nonnegative integers with `m + n ≥ 1`;
`f(x) = a₀xⁿ + … + aₙ`, `g(x) = b₀xᵐ + … + bₘ`, with `a_k = 0` for `k < 0` or `k > n`
and `b_k = 0` for `k < 0` or `k > m`. -/
theorem resultant_standing_assumption (n m : ℕ) (hnm : 1 ≤ m + n) (a b : ℕ → ℤ) :
    (∀ k : ℤ, k < 0 → coeffOf a n k = 0) ∧
    (∀ k : ℤ, (n : ℤ) < k → coeffOf a n k = 0) ∧
    (∀ k : ℤ, k < 0 → coeffOf b m k = 0) ∧
    (∀ k : ℤ, (m : ℤ) < k → coeffOf b m k = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k hk <;> rw [coeffOf, if_neg] <;> omega

/-- 2. Definition: the Sylvester matrix `S(f,g;n,m)` of `f`, `g` is the
`(m+n)`-square matrix with `[S]_{i,j} = a_{i-j}` for `j ≤ m` and
`b_{i-(j-m)}` for `j > m`; its determinant is the resultant. -/
def sylvester (n m : ℕ) (a b : ℕ → ℤ) : Matrix (Fin (m + n)) (Fin (m + n)) ℤ :=
  fun i j => if (j : ℕ) < m then coeffOf a n ((i : ℤ) - (j : ℤ))
    else coeffOf b m ((i : ℤ) - ((j : ℤ) - m))

/-- The resultant `res(f,g;n,m) = det S(f,g;n,m)`. -/
def resultant (n m : ℕ) (a b : ℕ → ℤ) : ℤ :=
  (sylvester n m a b).det

/-- 3. Example: the explicit Sylvester matrix for `n = 2`, `m = 5`. -/
theorem sylvester_example_two_five (a b : ℕ → ℤ) :
    sylvester 2 5 a b =
      !![a 0, 0, 0, 0, 0, b 0, 0;
         a 1, a 0, 0, 0, 0, b 1, b 0;
         a 2, a 1, a 0, 0, 0, b 2, b 1;
         0, a 2, a 1, a 0, 0, b 3, b 2;
         0, 0, a 2, a 1, a 0, b 4, b 3;
         0, 0, 0, a 2, a 1, b 5, b 4;
         0, 0, 0, 0, a 2, 0, b 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sylvester, coeffOf]

/-- 4. Example: for `m = n = 1` with `f(x) = a₀x + a₁`, `g(x) = b₀x + b₁`,
`S(f,g;1,1)` has `a₀`, `b₀` in row `0` and `a₁`, `b₁` in row `1`, and its determinant
is `a₀b₁ - b₀a₁`. -/
theorem sylvester_example_linear (a b : ℕ → ℤ) :
    (sylvester 1 1 a b) 0 0 = a 0 ∧ (sylvester 1 1 a b) 0 1 = b 0 ∧
    (sylvester 1 1 a b) 1 0 = a 1 ∧ (sylvester 1 1 a b) 1 1 = b 1 ∧
    resultant 1 1 a b = a 0 * b 1 - b 0 * a 1 := by
  have h00 : (sylvester 1 1 a b) 0 0 = a 0 := by
    simp [sylvester, coeffOf]
  have h01 : (sylvester 1 1 a b) 0 1 = b 0 := by
    simp [sylvester, coeffOf]
  have h10 : (sylvester 1 1 a b) 1 0 = a 1 := by
    simp [sylvester, coeffOf]
  have h11 : (sylvester 1 1 a b) 1 1 = b 1 := by
    simp [sylvester, coeffOf]
  refine ⟨h00, h01, h10, h11, ?_⟩
  rw [resultant, Matrix.det_fin_two]
  rw [h00, h01, h10, h11]

/-- 5. Example: for `n = 0` and `f(x) = a₀`, `S(f,g;0,m) = a₀ I_m` and
its determinant is `a₀^m`; dually for `m = 0`, `S(f,g;n,0) = b₀ I_n` and the
determinant is `b₀^n`. -/
theorem sylvester_example_constant (n m : ℕ) (a b : ℕ → ℤ) :
    (sylvester 0 m a b = (a 0) • (1 : Matrix (Fin (m + 0)) (Fin (m + 0)) ℤ) ∧
      resultant 0 m a b = (a 0) ^ m) ∧
    (sylvester n 0 a b = (b 0) • (1 : Matrix (Fin (0 + n)) (Fin (0 + n)) ℤ) ∧
      resultant n 0 a b = (b 0) ^ n) := by
  have hA : sylvester 0 m a b = (a 0) • (1 : Matrix (Fin (m + 0)) (Fin (m + 0)) ℤ) := by
    ext i j
    rw [sylvester, coeffOf_zero]
    rw [Matrix.smul_apply, Matrix.one_apply]
    have hj : (j : ℕ) < m := by omega
    rw [if_pos hj]
    by_cases h : i = j
    · subst h
      simp
    · rw [if_neg h]
      have h' : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
        intro h2
        apply h
        rw [Fin.ext_iff]
        omega
      rw [if_neg h', smul_zero]
  have hB : sylvester n 0 a b = (b 0) • (1 : Matrix (Fin (0 + n)) (Fin (0 + n)) ℤ) := by
    ext i j
    rw [sylvester, coeffOf_zero]
    rw [if_neg (by omega : ¬(j : ℕ) < 0)]
    rw [Matrix.smul_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp
    · rw [if_neg h]
      simp only [Nat.cast_zero, sub_zero]
      have h' : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
        intro h2
        apply h
        rw [Fin.ext_iff]
        omega
      rw [if_neg h', smul_zero]
  refine ⟨⟨hA, ?_⟩, hB, ?_⟩
  · rw [resultant, hA]
    rw [show (a 0 • (1 : Matrix (Fin (m + 0)) (Fin (m + 0)) ℤ)).det
        = (a 0) ^ (m + 0) * (1 : Matrix (Fin (m + 0)) (Fin (m + 0)) ℤ).det by
      rw [Matrix.det_smul]
      congr 2
      rw [Fintype.card_fin]]
    rw [Matrix.det_one, mul_one, pow_add, pow_zero, mul_one]
  · rw [resultant, hB]
    rw [show (b 0 • (1 : Matrix (Fin (0 + n)) (Fin (0 + n)) ℤ)).det
        = (b 0) ^ n * (1 : Matrix (Fin (0 + n)) (Fin (0 + n)) ℤ).det by
      rw [Matrix.det_smul]
      congr 2
      rw [Fintype.card_fin]
      omega]
    rw [Matrix.det_one, mul_one]

/-- 6. Example: if `a₀ = 0 = b₀`, then row `0` of `S(f,g;n,m)` is all zero, so the
resultant vanishes. -/
theorem sylvester_row_zero (n m : ℕ) (hnm : 1 ≤ m + n) (a b : ℕ → ℤ)
    (ha : a 0 = 0) (hb : b 0 = 0) : resultant n m a b = 0 := by
  have hrow : ∀ j : Fin (m + n), (sylvester n m a b) ⟨0, hnm⟩ j = 0 := by
    intro j
    rw [sylvester]
    split_ifs with hj
    · rw [coeffOf]
      rw [show ((⟨0, hnm⟩ : Fin (m + n)) : ℤ) - (j : ℤ) = -(j : ℤ) by
        rw [Fin.val_mk]
        ring]
      split_ifs with hc
      · have hz : (-(j : ℤ)).toNat = 0 := by omega
        rw [hz]
        exact ha
      · rfl
    · rw [coeffOf]
      rw [show ((⟨0, hnm⟩ : Fin (m + n)) : ℤ) - ((j : ℤ) - m) = -((j : ℤ) - m) by
        rw [Fin.val_mk]
        ring]
      split_ifs with hc
      · have hz : (-((j : ℤ) - m)).toNat = 0 := by
          have : (j : ℤ) = (m : ℤ) := by omega
          rw [this]
          norm_num
        rw [hz]
        exact hb
      · rfl
  rw [resultant]
  exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hnm⟩ (fun j => hrow j)

/-! ## Roots and the Sylvester matrix -/

/-- Evaluation of a polynomial with coefficients `a` of degree `n` at `x`. -/
def evalPoly (n : ℕ) (a : ℕ → ℤ) (x : ℤ) : ℤ := ∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k)

/-- `coeffOf` vanishes at negative indices. -/
private theorem coeffOf_zero_of_lt (a : ℕ → ℤ) (n : ℕ) (k : ℤ) (hk : k < 0) :
    coeffOf a n k = 0 := by
  rw [coeffOf, if_neg]
  omega

/-- `coeffOf` vanishes above the degree. -/
private theorem coeffOf_zero_of_gt (a : ℕ → ℤ) (n : ℕ) (k : ℤ) (hk : (n : ℤ) < k) :
    coeffOf a n k = 0 := by
  rw [coeffOf, if_neg]
  omega

/-- On `0, …, n`, `coeffOf` is the original coefficient sequence. -/
private theorem coeffOf_ofNat_of_le (a : ℕ → ℤ) (n : ℕ) (k : ℕ) (hk : k ≤ n) :
    coeffOf a n (k : ℤ) = a k := by
  rw [coeffOf, if_pos (by omega)]
  exact congrArg a (Int.toNat_natCast k)

/-- Reindexing the reflected row-vector product: `∑_k x^{N-1-k} c_{k-j}` over
`Fin N` equals `∑_{i<N-j} x^{N-1-j-i} c_i` when `c` vanishes on negative indices. -/
private theorem sum_fin_shift (N : ℕ) (j : ℕ) (hj : j < N) (x : ℤ) (c : ℤ → ℤ)
    (hc : ∀ k, k < 0 → c k = 0) :
    (∑ k : Fin N, x ^ (N - 1 - (k : ℕ)) * c ((k : ℤ) - (j : ℤ)))
      = ∑ i ∈ Finset.range (N - j), x ^ (N - 1 - j - i) * c i := by
  rw [Finset.sum_fin_eq_sum_range]
  conv_lhs => rw [← Nat.add_sub_cancel' (by omega : j ≤ N)]
  rw [Finset.sum_range_add]
  have hzero : (∑ i ∈ Finset.range j,
      (if h : i < j + (N - j) then x ^ (j + (N - j) - 1 - i) * c ((i : ℤ) - (j : ℤ)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [dif_pos (by omega)]
    have hlt : (i : ℤ) - (j : ℤ) < 0 := by
      have : (i : ℤ) < (j : ℤ) := by exact_mod_cast hi
      omega
    rw [hc _ hlt, mul_zero]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [dif_pos (by omega)]
  have h1 : ((j + i : ℕ) : ℤ) - (j : ℤ) = (i : ℤ) := by push_cast; ring
  have h2 : j + (N - j) - 1 - (j + i) = N - 1 - j - i := by omega
  rw [h1, h2]

/-- Tail terms of the reflected row-vector product vanish beyond the degree:
`∑_{i<n+1+t} x^{n+t-i} c_i = (∑_{i<n+1} c_i x^{n-i}) x^t` when `c` vanishes above `n`. -/
private theorem sum_shift_eq (n t : ℕ) (x : ℤ) (c : ℤ → ℤ) (hc : ∀ k, (n : ℤ) < k → c k = 0) :
    (∑ i ∈ Finset.range (n + 1 + t), x ^ (n + t - i) * c i)
      = (∑ i ∈ Finset.range (n + 1), c i * x ^ (n - i)) * x ^ t := by
  rw [Finset.sum_range_add]
  rw [show (∑ i ∈ Finset.range t, x ^ (n + t - (n + 1 + i)) * c ↑(n + 1 + i)) = 0 by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have : (n : ℤ) < ((n + 1 + i : ℕ) : ℤ) := by push_cast; omega
    rw [hc _ this, mul_zero]]
  rw [add_zero, Finset.sum_congr rfl (fun i hi => ?_)]
  · rw [← Finset.sum_mul]
  · rw [Finset.mem_range] at hi
    rw [show n + t - i = (n - i) + t by omega, pow_add]
    ring

/-- Column `j` of `C S` for `j < m`: it is `f(x) x^{m-1-j}`. -/
private theorem hcol_a (n m : ℕ) (a b : ℕ → ℤ) (x : ℤ) (j : Fin (m + n)) (hj : (j : ℕ) < m) :
    (∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * sylvester n m a b k j)
      = evalPoly n a x * x ^ (m - 1 - (j : ℕ)) := by
  have hS : (∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * sylvester n m a b k j)
      = ∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * coeffOf a n ((k : ℤ) - (j : ℤ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [sylvester, if_pos hj]
  rw [hS, sum_fin_shift (m + n) (j : ℕ) j.isLt x (coeffOf a n) (coeffOf_zero_of_lt a n)]
  have h1 : m + n - 1 - (j : ℕ) = n + (m - 1 - (j : ℕ)) := by omega
  have h2 : m + n - (j : ℕ) = n + 1 + (m - 1 - (j : ℕ)) := by omega
  rw [h1, h2, sum_shift_eq n (m - 1 - (j : ℕ)) x (coeffOf a n) (coeffOf_zero_of_gt a n)]
  rw [evalPoly]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [coeffOf_ofNat_of_le a n i (by omega)]

/-- Column `j` of `C S` for `j ≥ m`: it is `g(x) x^{n-1-(j-m)}`. -/
private theorem hcol_b (n m : ℕ) (a b : ℕ → ℤ) (x : ℤ) (j : Fin (m + n)) (hj : ¬ (j : ℕ) < m) :
    (∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * sylvester n m a b k j)
      = evalPoly m b x * x ^ (n - 1 - ((j : ℕ) - m)) := by
  have hS : (∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * sylvester n m a b k j)
      = ∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * coeffOf b m ((k : ℤ) - (((j : ℕ) - m : ℕ) : ℤ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [sylvester, if_neg hj]
    congr 2
    rw [Nat.cast_sub (by omega : m ≤ (j : ℕ))]
  rw [hS, sum_fin_shift (m + n) ((j : ℕ) - m) (by omega) x (coeffOf b m) (coeffOf_zero_of_lt b m)]
  have h1 : m + n - 1 - ((j : ℕ) - m) = m + (n - 1 - ((j : ℕ) - m)) := by omega
  have h2 : m + n - ((j : ℕ) - m) = m + 1 + (n - 1 - ((j : ℕ) - m)) := by omega
  rw [h1, h2, sum_shift_eq m (n - 1 - ((j : ℕ) - m)) x (coeffOf b m) (coeffOf_zero_of_gt b m)]
  rw [evalPoly]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [coeffOf_ofNat_of_le b m i (by omega)]

/-- Column `j` of the adjugate: `S` times column `j` of `adj S` is `det S` at `j`. -/
private theorem adjugate_column (N : ℕ) (S : Matrix (Fin N) (Fin N) ℤ) (j : Fin N) :
    S *ᵥ (fun i => adjugate N S i j) = fun k => if k = j then S.det else 0 := by
  funext k
  have h2 : S * adjugate N S = S.det • (1 : Matrix (Fin N) (Fin N) ℤ) := adjugate_mul N S
  have hentry := congrFun (congrFun h2 k) j
  rw [Matrix.mul_apply] at hentry
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hentry
  rw [mulVec, dotProduct]
  rw [hentry]
  split_ifs with hkj
  · rw [mul_one]
  · rw [mul_zero]

private theorem eval_u_shift (n m : ℕ) (hnm : 1 ≤ m + n) (Pext : ℕ → ℤ) (Pe : ℕ → ℤ)
    (hP : ∀ i, Pe i = if h : i < m + n then Pext i else 0) (x : ℤ) :
    evalPoly (m + n - 1) (fun k => if n ≤ k then Pe (k - n) else 0) x
      = ∑ j : Fin m, Pext (Fin.castAdd n j : ℕ) * x ^ (m - 1 - (j : ℕ)) := by
  rw [evalPoly]
  have hR : (∑ j : Fin m, Pext (Fin.castAdd n j : ℕ) * x ^ (m - 1 - (j : ℕ)))
      = ∑ j ∈ Finset.range m, Pext j * x ^ (m - 1 - j) := by
    rw [show (∑ j : Fin m, Pext (Fin.castAdd n j : ℕ) * x ^ (m - 1 - (j : ℕ)))
        = ∑ j : Fin m, Pext (j : ℕ) * x ^ (m - 1 - (j : ℕ)) by
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.coe_castAdd]]
    exact Fin.sum_univ_eq_sum_range (fun j => Pext j * x ^ (m - 1 - j)) m
  rw [hR]
  rw [show (∑ k ∈ Finset.range (m + n - 1 + 1), (if n ≤ k then Pe (k - n) else 0) * x ^ (m + n - 1 - k))
      = ∑ k ∈ Finset.range (m + n), (if n ≤ k then Pe (k - n) else 0) * x ^ (m + n - 1 - k) from by
    rw [show m + n - 1 + 1 = m + n from by omega]]
  rw [show m + n = n + m by omega, Finset.sum_range_add]
  rw [show (∑ k ∈ Finset.range n, (if n ≤ k then Pe (k - n) else 0) * x ^ (n + m - 1 - k)) = 0 from by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega), zero_mul]]
  rw [zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hp : Pe (n + i - n) = Pext i := by
    rw [show n + i - n = i by omega, hP i, dif_pos (by omega : i < m + n)]
  rw [if_pos (by omega : n ≤ n + i), hp]
  have hi2 : n + m - 1 - (n + i) = m - 1 - i := by omega
  exact hi2 ▸ rfl

private theorem eval_v_shift (n m : ℕ) (hnm : 1 ≤ m + n) (Pext : ℕ → ℤ) (Pe : ℕ → ℤ)
    (hP : ∀ i, Pe i = if h : i < m + n then Pext i else 0) (x : ℤ) :
    evalPoly (m + n - 1) (fun k => if m ≤ k then Pe k else 0) x
      = ∑ j : Fin n, Pext (Fin.natAdd m j : ℕ) * x ^ (n - 1 - (j : ℕ)) := by
  rw [evalPoly]
  have hR : (∑ j : Fin n, Pext (Fin.natAdd m j : ℕ) * x ^ (n - 1 - (j : ℕ)))
      = ∑ j ∈ Finset.range n, Pext (m + j) * x ^ (n - 1 - j) := by
    rw [show (∑ j : Fin n, Pext (Fin.natAdd m j : ℕ) * x ^ (n - 1 - (j : ℕ)))
        = ∑ j : Fin n, Pext (m + (j : ℕ)) * x ^ (n - 1 - (j : ℕ)) by
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.coe_natAdd]]
    exact Fin.sum_univ_eq_sum_range (fun j => Pext (m + j) * x ^ (n - 1 - j)) n
  rw [hR]
  rw [show (∑ k ∈ Finset.range (m + n - 1 + 1), (if m ≤ k then Pe k else 0) * x ^ (m + n - 1 - k))
      = ∑ k ∈ Finset.range (m + n), (if m ≤ k then Pe k else 0) * x ^ (m + n - 1 - k) from by
    rw [show m + n - 1 + 1 = m + n from by omega]]
  rw [Finset.sum_range_add]
  rw [show (∑ k ∈ Finset.range m, (if m ≤ k then Pe k else 0) * x ^ (m + n - 1 - k)) = 0 from by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega), zero_mul]]
  rw [zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hp : Pe (m + i) = Pext (m + i) := by
    rw [hP (m + i), dif_pos (by omega : m + i < m + n)]
  rw [if_pos (by omega : m ≤ m + i), hp]
  have hi2 : m + n - 1 - (m + i) = n - 1 - i := by omega
  exact hi2 ▸ rfl

/-- 7. Theorem: a common root `c` of `f` and `g` implies `det(S(f,g;n,m)) = 0`. -/
theorem resultant_eq_zero_of_common_root (n m : ℕ) (hnm : 1 ≤ m + n) (a b : ℕ → ℤ) (c : ℤ)
    (hf : evalPoly n a c = 0) (hg : evalPoly m b c = 0) : resultant n m a b = 0 := by
  have hCS : ∀ j : Fin (m + n),
      (∑ k : Fin (m + n), c ^ (m + n - 1 - (k : ℕ)) * sylvester n m a b k j) = 0 := by
    intro j
    by_cases h : (j : ℕ) < m
    · rw [hcol_a n m a b c j h, hf, zero_mul]
    · rw [hcol_b n m a b c j h, hg, zero_mul]
  have hw := adjugate_column (m + n) (sylvester n m a b) ⟨m + n - 1, by omega⟩
  have hzero : (fun k : Fin (m + n) => c ^ (m + n - 1 - (k : ℕ))) ⬝ᵥ
      (sylvester n m a b *ᵥ (fun i => adjugate (m + n) (sylvester n m a b) i ⟨m + n - 1, by omega⟩)) = 0 := by
    rw [dotProduct_mulVec]
    rw [show (fun k : Fin (m + n) => c ^ (m + n - 1 - (k : ℕ))) ᵥ* sylvester n m a b = 0 by
      funext jj
      exact hCS jj]
    simp only [zero_vecMul, zero_dotProduct]
  rw [hw] at hzero
  rw [dotProduct] at hzero
  rw [Finset.sum_eq_single ⟨m + n - 1, by omega⟩] at hzero
  · rw [if_pos rfl] at hzero
    rw [show m + n - 1 - ((⟨m + n - 1, by omega⟩ : Fin (m + n)) : ℕ) = 0 from by
      rw [Fin.val_mk]
      omega, pow_zero, one_mul] at hzero
    exact hzero
  · intro k _ hk
    rw [if_neg hk, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
/-- 8. Theorem: with `C_{m+n}` the row vector `[x^{m+n-1}, …, x, 1]` (so
`C_k = x^{m+n-1-k}`, the reversed monomial vector) and a column `Y`, writing
`u` with coefficients `Y 0, …, Y (m-1)` and `v` with coefficients `Y m, …, Y (m+n-1)`:
(1) `[C_{m+n}S]_{1,j} = f(x)x^{m-1-j}` for `j < m` and `g(x)x^{n-1-(j-m)}` for `j ≥ m`;
(2) `[C_{m+n}SY]_{1,1} = f(x)u(x) + g(x)v(x)`;
(3) entry `(k+1)` of `SY` is the coefficient of `x^{m+n-1-k}` in `f u + g v`,
written explicitly as the convolution of the coefficients of `f` with `u` plus
that of `g` with `v` (with `coeffOf` supplying `0` outside the degrees). -/
theorem sylvester_row_combination (n m : ℕ) (a b : ℕ → ℤ) (x : ℤ) (Y : Fin (m + n) → ℤ) :
    (∀ j : Fin (m + n), (∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * sylvester n m a b k j)
        = if (j : ℕ) < m then evalPoly n a x * x ^ (m - 1 - (j : ℕ))
          else evalPoly m b x * x ^ (n - 1 - ((j : ℕ) - m))) ∧
    ((∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) *
        (∑ j : Fin (m + n), sylvester n m a b k j * Y j))
      = evalPoly n a x * (∑ j : Fin m, Y (Fin.castAdd n j) * x ^ (m - 1 - (j : ℕ)))
        + evalPoly m b x * (∑ j : Fin n, Y (Fin.natAdd m j) * x ^ (n - 1 - (j : ℕ)))) ∧
    (∀ k : Fin (m + n),
      (sylvester n m a b *ᵥ Y) k =
        (∑ j : Fin m, coeffOf a n (((k : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * Y (Fin.castAdd n j)) +
        (∑ i : Fin n, coeffOf b m (((k : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * Y (Fin.natAdd m i))) := by
  have hcol : ∀ j : Fin (m + n),
      (∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * sylvester n m a b k j)
        = if (j : ℕ) < m then evalPoly n a x * x ^ (m - 1 - (j : ℕ))
          else evalPoly m b x * x ^ (n - 1 - ((j : ℕ) - m)) := by
    intro j
    by_cases hj : (j : ℕ) < m
    · rw [if_pos hj]
      exact hcol_a n m a b x j hj
    · rw [if_neg hj]
      exact hcol_b n m a b x j hj
  refine ⟨hcol, ?_, ?_⟩
  · calc (∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) *
          (∑ j : Fin (m + n), sylvester n m a b k j * Y j))
        = ∑ k : Fin (m + n), ∑ j : Fin (m + n),
            x ^ (m + n - 1 - (k : ℕ)) * (sylvester n m a b k j * Y j) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]
      _ = ∑ j : Fin (m + n), ∑ k : Fin (m + n),
            x ^ (m + n - 1 - (k : ℕ)) * (sylvester n m a b k j * Y j) := Finset.sum_comm
      _ = ∑ j : Fin (m + n),
            (∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * sylvester n m a b k j) * Y j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k hk
          ring
      _ = ∑ j : Fin (m + n),
            (if (j : ℕ) < m then evalPoly n a x * x ^ (m - 1 - (j : ℕ))
              else evalPoly m b x * x ^ (n - 1 - ((j : ℕ) - m))) * Y j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hcol j]
      _ = evalPoly n a x * (∑ j : Fin m, Y (Fin.castAdd n j) * x ^ (m - 1 - (j : ℕ)))
          + evalPoly m b x * (∑ j : Fin n, Y (Fin.natAdd m j) * x ^ (n - 1 - (j : ℕ))) := by
          rw [Fin.sum_univ_add]
          have hA : (∑ i : Fin m, (if ↑i < m then evalPoly n a x * x ^ (m - 1 - ↑i) else evalPoly m b x * x ^ (n - 1 - (↑i - m))) * Y (Fin.castAdd n i))
              = ∑ i : Fin m, evalPoly n a x * (Y (Fin.castAdd n i) * x ^ (m - 1 - ↑i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [if_pos i.isLt]
            ring
          have hB : (∑ i : Fin n, (if ↑(Fin.natAdd m i) < m then evalPoly n a x * x ^ (m - 1 - ↑(Fin.natAdd m i)) else evalPoly m b x * x ^ (n - 1 - (↑(Fin.natAdd m i) - m))) * Y (Fin.natAdd m i))
              = ∑ i : Fin n, evalPoly m b x * (Y (Fin.natAdd m i) * x ^ (n - 1 - ↑i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [show ((Fin.natAdd m i : Fin (m + n)) : ℕ) = m + (i : ℕ) from Fin.coe_natAdd m i]
            have h : ¬ (m + (i : ℕ) < m) := by omega
            rw [if_neg h]
            have h2 : (m + (i : ℕ) - m) = (i : ℕ) := by omega
            rw [h2]
            ring
          rw [show (∑ i : Fin m, (if ↑(Fin.castAdd n i) < m then evalPoly n a x * x ^ (m - 1 - ↑(Fin.castAdd n i)) else evalPoly m b x * x ^ (n - 1 - (↑(Fin.castAdd n i) - m))) * Y (Fin.castAdd n i))
                = ∑ i : Fin m, (if ↑i < m then evalPoly n a x * x ^ (m - 1 - ↑i) else evalPoly m b x * x ^ (n - 1 - (↑i - m))) * Y (Fin.castAdd n i) from
              Finset.sum_congr rfl (fun i _ => by rw [show ((Fin.castAdd n i : Fin (m + n)) : ℕ) = (i : ℕ) from Fin.coe_castAdd n i])]
          rw [hA, hB]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  · intro k
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      simp only [sylvester, Fin.coe_castAdd, j.isLt, ↓reduceIte]
    · apply Finset.sum_congr rfl
      intro i _
      have hlt : ¬ m + (i : ℕ) < m := by omega
      simp only [sylvester, Fin.coe_natAdd, hlt, ↓reduceIte]
      congr 2
      push_cast
      ring


/-- 9. Theorem: there is a column `P ≠ 0` with `[A P]_{i,1} = det(A)` for `i = n - 1`
and `0` otherwise (the adjugate column). -/
theorem exists_column_eq_det (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ P : Fin n → ℤ, P ≠ 0 ∧
      (∀ i : Fin n, (A *ᵥ P) i = if i = ⟨n - 1, by omega⟩ then A.det else 0) := by
  by_cases hdet : A.det = 0
  · -- kernel is nontrivial
    have hker : ∃ v : Fin n → ℤ, v ≠ 0 ∧ A *ᵥ v = 0 := by
      have h1 : Matrix.det A = 0 := hdet
      exact (Matrix.exists_mulVec_eq_zero_iff).mpr h1
    obtain ⟨v, hv, hvA⟩ := hker
    refine ⟨v, hv, ?_⟩
    intro i
    rw [hvA, hdet]
    by_cases hi : i = ⟨n - 1, by omega⟩ <;> simp [hi]
  · -- det ≠ 0: use a column of the adjugate
    have hcol : ∀ j : Fin n, A *ᵥ (fun i => adjugate n A i j) = fun k => if k = j then A.det else 0 := by
      intro j
      funext k
      have h2 : A * adjugate n A = A.det • (1 : Matrix (Fin n) (Fin n) ℤ) :=
        adjugate_mul n A
      have hentry := congrFun (congrFun h2 k) j
      rw [Matrix.mul_apply] at hentry
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hentry
      rw [mulVec, dotProduct]
      rw [hentry]
      split_ifs with hkj
      · rw [mul_one]
      · rw [mul_zero]
    refine ⟨fun i => adjugate n A i ⟨n - 1, by omega⟩, ?_, fun i => ?_⟩
    · intro hzero
      have h := hcol ⟨n - 1, by omega⟩
      rw [hzero] at h
      rw [Matrix.mulVec_zero] at h
      have hcontra := congrFun h ⟨n - 1, by omega⟩
      rw [if_pos rfl] at hcontra
      exact hdet hcontra.symm
    · exact congrFun (hcol ⟨n - 1, by omega⟩) i

/-- 10. Theorem: (1) there exist polynomials `u`, `v` with `f u + g v = det(S(f,g;n,m))`;
(2) if `f` and `g` have a common root `c`, then the resultant is `0`. -/
theorem resultant_bezout (n m : ℕ) (hnm : 1 ≤ m + n) (a b : ℕ → ℤ) :
    (∃ u : ℕ → ℤ, ∃ v : ℕ → ℤ,
      (fun x => evalPoly (m + n - 1) u x * evalPoly n a x
        + evalPoly (m + n - 1) v x * evalPoly m b x) = fun _ => resultant n m a b) ∧
    (∀ c : ℤ, evalPoly n a c = 0 → evalPoly m b c = 0 → resultant n m a b = 0) := by
  constructor
  · have hN : 0 < m + n := by omega
    obtain ⟨P, hPne, hP⟩ := exists_column_eq_det (m + n) hN (sylvester n m a b)
    have hdet : ∀ x : ℤ, (∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * (sylvester n m a b *ᵥ P) k)
        = resultant n m a b := by
      intro x
      rw [Finset.sum_eq_single ⟨m + n - 1, by omega⟩]
      · rw [hP ⟨m + n - 1, by omega⟩, if_pos rfl]
        rw [show m + n - 1 - ((⟨m + n - 1, by omega⟩ : Fin (m + n)) : ℕ) = 0 from by rw [Fin.val_mk]; omega]
        rw [pow_zero, one_mul]
        rfl
      · intro k _ hk
        rw [hP k, if_neg hk, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    refine ⟨fun k => if n ≤ k then (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) (k - n) else 0,
      fun k => if m ≤ k then (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) k else 0, ?_⟩
    funext x
    have hPe : ∀ i, (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) i
        = if h : i < m + n then (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) i else 0 := by
      intro i
      split_ifs with h
      · rfl
      · exact dif_neg h
    have hu := eval_u_shift n m hnm (fun i => if h : i < m + n then P ⟨i, h⟩ else 0)
      (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) hPe x
    have hv := eval_v_shift n m hnm (fun i => if h : i < m + n then P ⟨i, h⟩ else 0)
      (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) hPe x
    have hrow := (sylvester_row_combination n m a b x (fun i => if h : i < m + n then P ⟨i, h⟩ else 0)).2.1
    rw [show (∑ i : Fin m, (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) ((Fin.castAdd n i : Fin (m + n)) : ℕ) * x ^ (m - 1 - (i : ℕ)))
        = ∑ i : Fin m, P (Fin.castAdd n i) * x ^ (m - 1 - (i : ℕ)) from by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact dif_pos (Fin.castAdd n i).isLt] at hu
    rw [show (∑ i : Fin n, (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) ((Fin.natAdd m i : Fin (m + n)) : ℕ) * x ^ (n - 1 - (i : ℕ)))
        = ∑ i : Fin n, P (Fin.natAdd m i) * x ^ (n - 1 - (i : ℕ)) from by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact dif_pos (Fin.natAdd m i).isLt] at hv
    rw [show evalPoly (m + n - 1)
          (fun k => if n ≤ k then (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) (k - n) else 0) x * evalPoly n a x
        + evalPoly (m + n - 1)
          (fun k => if m ≤ k then (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) k else 0) x * evalPoly m b x
        = evalPoly n a x * (∑ i : Fin m, P (Fin.castAdd n i) * x ^ (m - 1 - (i : ℕ)))
          + evalPoly m b x * (∑ i : Fin n, P (Fin.natAdd m i) * x ^ (n - 1 - (i : ℕ))) by
      rw [hu, hv]
      ring]
    rw [show evalPoly n a x * ∑ j, (if h : ↑(Fin.castAdd n j) < m + n then P ⟨↑(Fin.castAdd n j), h⟩ else 0) * x ^ (m - 1 - ↑j) +
          evalPoly m b x * ∑ j, (if h : ↑(Fin.natAdd m j) < m + n then P ⟨↑(Fin.natAdd m j), h⟩ else 0) * x ^ (n - 1 - ↑j)
        = evalPoly n a x * (∑ i : Fin m, P (Fin.castAdd n i) * x ^ (m - 1 - (i : ℕ)))
          + evalPoly m b x * (∑ i : Fin n, P (Fin.natAdd m i) * x ^ (n - 1 - (i : ℕ))) from by
      congr 2
      · apply Finset.sum_congr rfl
        intro i _
        congr 1
        exact dif_pos (Fin.castAdd n i).isLt
      · apply Finset.sum_congr rfl
        intro i _
        congr 1
        exact dif_pos (Fin.natAdd m i).isLt] at hrow
    rw [← hrow]
    rw [show (∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) *
          (∑ j : Fin (m + n), sylvester n m a b k j * (fun i => if h : i < m + n then P ⟨i, h⟩ else 0) j))
        = ∑ k : Fin (m + n), x ^ (m + n - 1 - (k : ℕ)) * (sylvester n m a b *ᵥ P) k from by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      rw [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact dif_pos j.isLt]
    exact hdet x
  · intro c hf hg
    exact resultant_eq_zero_of_common_root n m hnm a b c hf hg

/-! ## The recursive formula (item 12)

For `h(x) = f(x)(x - t)` with `f = a₀xⁿ + … + aₙ` (so `a k = 0` for `k > n`) and
`g = b₀xᵐ + … + bₘ` (so `b k = 0` for `k > m`), the matrix `S1` below is
`S(h,g;n+1,m)` with rows `i+1` replaced by row `i + t·row (i+1)`; restoring the
columns one at a time (`Nstep`) preserves the determinant, and the final matrix
is block triangular with blocks `S(f,g;n,m)`, a column, and `g(t)`. -/
private lemma coeffOf_neg_one (a : ℕ → ℤ) (n : ℕ) : coeffOf a n (-((1:ℕ):ℤ)) = 0 := by
  rw [coeffOf]
  have h : ¬ (0 ≤ -((1:ℕ):ℤ) ∧ -((1:ℕ):ℤ) ≤ ((n:ℕ):ℤ)) := by
    intro hh
    omega
  rw [if_neg h]

private lemma coeffOf_eq (a : ℕ → ℤ) (n : ℕ) (k : ℕ) (hk : k ≤ n) : coeffOf a n k = a k := by
  rw [coeffOf]
  have h : (0:ℤ) ≤ (k:ℤ) ∧ (k:ℤ) ≤ ((n:ℕ):ℤ) := ⟨Nat.cast_nonneg k, by exact_mod_cast hk⟩
  rw [if_pos h]
  simp

private lemma coeffOf_eq_zero (a : ℕ → ℤ) (n : ℕ) (k : ℕ) (hk : n < k) : coeffOf a n k = 0 := by
  have hk' : (n : ℤ) < (k : ℤ) := by exact_mod_cast hk
  rw [coeffOf, if_neg (fun h => absurd h.2 (not_le.mpr hk'))]

private lemma coeff_h_int {n : ℕ} (a : ℕ → ℤ) (ha : ∀ k, n < k → a k = 0) (t : ℤ) (k : ℕ) :
    coeffOf (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) (n + 1) (k : ℤ)
      = coeffOf a n (k : ℤ) - t * coeffOf a n ((k : ℤ) - 1) := by
  cases k with
  | zero =>
    rw [coeffOf_eq _ (n+1) 0 (Nat.zero_le _)]
    rw [if_pos rfl]
    rw [coeffOf_eq a n 0 (Nat.zero_le _)]
    have h3 : coeffOf a n (((0:ℕ):ℤ) - 1) = 0 := by
      rw [show ((0:ℕ):ℤ) - 1 = -((1:ℕ):ℤ) by norm_num]
      exact coeffOf_neg_one a n
    rw [h3]
    ring
  | succ k =>
    by_cases hk0 : k + 1 ≤ n + 1
    · have h1 : coeffOf (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) (n + 1) ((k+1 : ℕ) : ℤ)
          = a (k+1) - t * a k := by
        rw [coeffOf_eq _ (n+1) (k+1) hk0]
        rw [if_neg (show ¬ (k + 1 = 0) from by omega), show (k+1) - 1 = k from Nat.succ_sub_one k]
      rw [h1]
      rw [show ((k+1 : ℕ) : ℤ) = (k : ℤ) + 1 from by push_cast; ring]
      rw [show ((k : ℤ) + 1) - 1 = (k : ℤ) from by ring]
      rw [show ((k : ℤ) + 1) = ((k+1 : ℕ) : ℤ) from by push_cast; ring]
      by_cases hk : k + 1 ≤ n
      · rw [coeffOf_eq a n (k+1) hk, coeffOf_eq a n k (by omega)]
      · by_cases hk2 : k ≤ n
        · have hk' : k = n := by omega
          rw [coeffOf_eq_zero a n (k+1) (by omega), coeffOf_eq a n k hk2]
          rw [hk', ha (n+1) (by omega)]
        · rw [coeffOf_eq_zero a n (k+1) (by omega), coeffOf_eq_zero a n k (by omega)]
          rw [ha (k+1) (by omega), ha k (by omega)]
    · have h1 : coeffOf (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) (n + 1) ((k+1 : ℕ) : ℤ)
          = 0 := coeffOf_eq_zero _ (n+1) (k+1) (by omega)
      rw [h1]
      rw [show ((k+1 : ℕ) : ℤ) = (k : ℤ) + 1 from by push_cast; ring]
      rw [show ((k : ℤ) + 1) - 1 = (k : ℤ) from by ring]
      rw [show ((k : ℤ) + 1) = ((k+1 : ℕ) : ℤ) from by push_cast; ring]
      rw [coeffOf_eq_zero a n (k+1) (by omega), coeffOf_eq_zero a n k (by omega)]
      ring

private noncomputable def G (b : ℕ → ℤ) (t : ℤ) (l : ℤ) : ℤ :=
  if h : 0 ≤ l then ∑ k ∈ Finset.range (l.toNat + 1), b k * t ^ (l.toNat - k) else 0

lemma G_eq_sum (b : ℕ → ℤ) (t : ℤ) {l : ℕ} :
    G b t (l : ℤ) = ∑ k ∈ Finset.range (l + 1), b k * t ^ (l - k) := by
  rw [G, dif_pos (by exact_mod_cast Nat.zero_le l)]
  simp

lemma G_succ (b : ℕ → ℤ) (t : ℤ) (l : ℕ) : G b t (l + 1) = b (l + 1) + t * G b t l := by
  rw [show ((l : ℕ) + 1 : ℤ) = ((l + 1 : ℕ) : ℤ) from by push_cast; ring, G_eq_sum, G_eq_sum]
  rw [Finset.sum_range_succ (f := fun k => b k * t ^ (l + 1 - k))]
  rw [show (∑ k ∈ Finset.range (l + 1), b k * t ^ (l + 1 - k))
      = t * ∑ k ∈ Finset.range (l + 1), b k * t ^ (l - k) from by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show l + 1 - k = (l - k) + 1 from by omega, pow_succ]
    ring]
  rw [Nat.sub_self, pow_zero, mul_one, add_comm]

private noncomputable def S1 (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) :
    Matrix (Fin (m + n + 1)) (Fin (m + n + 1)) ℤ :=
  fun i j => if hj : (j : ℕ) < m then coeffOf a n ((i : ℤ) - (j : ℤ))
    else G b t ((i : ℤ) - ((j : ℤ) - m))

lemma coeffOf_neg (a : ℕ → ℤ) (n : ℕ) {k : ℤ} (hk : k < 0) : coeffOf a n k = 0 := by
  rw [coeffOf, if_neg (by omega : ¬ (0 ≤ k ∧ k ≤ (n : ℤ)))]

lemma coeffOf_nat_zero (a : ℕ → ℤ) (n : ℕ) : coeffOf a n 0 = a 0 := by
  rw [coeffOf, if_pos (show (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ ((n:ℕ):ℤ) from ⟨le_refl 0, Nat.cast_nonneg _⟩)]
  rw [show (0:ℤ).toNat = 0 from rfl]

lemma coeffOf_of_toNat (a : ℕ → ℤ) (n : ℕ) {x : ℤ} (h : 0 ≤ x) :
    coeffOf a n (x.toNat : ℤ) = coeffOf a n x := by
  rw [show ((x.toNat : ℕ) : ℤ) = x from Int.toNat_of_nonneg h]

lemma coeffOf_nat_one (a : ℕ → ℤ) (n : ℕ) : coeffOf a n 1 = if 1 ≤ n then a 1 else 0 := by
  rw [coeffOf]
  by_cases h : 1 ≤ n
  · rw [if_pos (show (0:ℤ) ≤ 1 ∧ (1:ℤ) ≤ ((n:ℕ):ℤ) from ⟨by norm_num, by exact_mod_cast h⟩), if_pos h]
    norm_num
  · rw [if_neg (show ¬ ((0:ℤ) ≤ 1 ∧ (1:ℤ) ≤ ((n:ℕ):ℤ)) from by omega), if_neg h]

lemma coeffOf_h_zero (n : ℕ) (a : ℕ → ℤ) (t : ℤ) :
    coeffOf (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) (n + 1) 0 = a 0 := by
  rw [coeffOf, if_pos (show (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ ((n+1:ℕ):ℤ) from ⟨le_refl 0, Nat.cast_nonneg _⟩)]
  rw [show (0:ℤ).toNat = 0 from rfl]
  rw [if_pos rfl]

lemma coeffOf_h_one (n : ℕ) (a : ℕ → ℤ) (t : ℤ) :
    coeffOf (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) (n + 1) 1
      = a 1 - t * a 0 := by
  rw [coeffOf, if_pos (show (0:ℤ) ≤ 1 ∧ (1:ℤ) ≤ ((n+1:ℕ):ℤ) from ⟨by norm_num, by omega⟩)]
  norm_num

-- The `coeff_h_int` identity for an arbitrary integer index `K + 1`.
lemma coeff_h_int_succ {n : ℕ} (a : ℕ → ℤ) (ha : ∀ k, n < k → a k = 0) (t : ℤ) (K : ℤ) :
    coeffOf (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) (n + 1) (K + 1)
      = coeffOf a n (K + 1) - t * coeffOf a n K := by
  by_cases hK : 0 ≤ K
  · have hcast : ((K.toNat + 1 : ℕ) : ℤ) = K + 1 := by
      push_cast
      rw [Int.toNat_of_nonneg hK]
    rw [← hcast]
    rw [coeff_h_int a ha t (K.toNat + 1)]
    rw [show (((K.toNat + 1 : ℕ)) : ℤ) - 1 = K from by
      rw [show ((K.toNat + 1 : ℕ) : ℤ) - 1 = (K.toNat : ℤ) from by push_cast; ring]
      exact Int.toNat_of_nonneg hK]
  · have hK' : K < 0 := by omega
    rcases lt_trichotomy (K + 1) 0 with h | h | h
    · rw [coeffOf_neg _ (n+1) h, coeffOf_neg a n h, coeffOf_neg a n hK']
      ring
    · have hKval : K = -1 := by omega
      rw [h, coeffOf_h_zero, coeffOf_nat_zero, hKval]
      rw [coeffOf_neg a n (by norm_num)]
      ring
    · omega

lemma G_eq_evalPoly (m : ℕ) (b : ℕ → ℤ) (t : ℤ) : G b t (m : ℤ) = evalPoly m b t :=
  G_eq_sum b t
lemma G_succ' (m : ℕ) (b : ℕ → ℤ) (hb : ∀ k, m < k → b k = 0) (t : ℤ) (K : ℤ) :
    G b t (K + 1) = coeffOf b m (K + 1) + t * G b t K := by
  rcases lt_trichotomy K (-1) with h | h | h
  · -- K < -1
    have h1 : K + 1 < 0 := by omega
    rw [show G b t (K + 1) = 0 from by rw [G, dif_neg (by omega)]]
    rw [show G b t K = 0 from by rw [G, dif_neg (by omega)]]
    rw [show coeffOf b m (K + 1) = 0 from by
      rw [coeffOf, if_neg (by omega : ¬ (0 ≤ K + 1 ∧ K + 1 ≤ ((m:ℕ):ℤ)))]]
    ring
  · -- K = -1
    subst h
    rw [show (-1 : ℤ) + 1 = 0 by ring]
    rw [show G b t 0 = b 0 from by
      rw [G, dif_pos (by omega : (0:ℤ) ≤ 0)]
      rw [show (0:ℤ).toNat = 0 from rfl]
      simp]
    rw [show coeffOf b m 0 = b 0 from by
      rw [coeffOf, if_pos (show (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ ((m:ℕ):ℤ) from ⟨le_refl 0, Nat.cast_nonneg m⟩)]
      rw [show (0:ℤ).toNat = 0 from rfl]]
    rw [show G b t (-1) = 0 from by rw [G, dif_neg (by omega : ¬ (0:ℤ) ≤ -1)]]
    ring
  · -- K ≥ 0
    obtain ⟨L, hL⟩ : ∃ L : ℕ, K = L := ⟨K.toNat, by omega⟩
    subst hL
    rw [show ((L : ℤ) + 1) = ((L + 1 : ℕ) : ℤ) from by push_cast; ring]
    rw [show G b t ((L + 1 : ℕ) : ℤ) = G b t ((L : ℤ) + 1) from by congr 1]
    rw [G_succ]
    by_cases hLm : L + 1 ≤ m
    · rw [show coeffOf b m (((L + 1 : ℕ)) : ℤ) = b (L + 1) from by
        rw [coeffOf, if_pos (show (0:ℤ) ≤ ((L + 1:ℕ) : ℤ) ∧ ((L + 1:ℕ) : ℤ) ≤ ((m:ℕ):ℤ) from
          ⟨Nat.cast_nonneg _, by exact_mod_cast hLm⟩)]
        simp]
    · rw [show coeffOf b m (((L + 1 : ℕ)) : ℤ) = 0 from by
        rw [coeffOf, if_neg (by
          intro hh
          have : ((L + 1 : ℕ) : ℤ) ≤ (m : ℤ) := hh.2
          have : L + 1 ≤ m := by exact_mod_cast this
          omega)]]
      rw [hb (L + 1) (by omega)]
lemma S1_entry_f (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) (i : Fin (m+n+1)) (j : Fin (m+n+1)) (hj : (j:ℕ) < m) :
    S1 n m a b t i j = coeffOf a n ((i : ℤ) - (j : ℤ)) := by
  rw [S1, dif_pos hj]

lemma S1_entry_b (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) (i : Fin (m+n+1)) (j : Fin (m+n+1)) (hj : ¬ (j:ℕ) < m) :
    S1 n m a b t i j = G b t ((i : ℤ) - ((j : ℤ) - m)) := by
  rw [S1, dif_neg hj]

lemma S1_row_succ (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ)
    (ha : ∀ k, n < k → a k = 0) (hb : ∀ k, m < k → b k = 0)
    (i : Fin (m+n)) (j : Fin (m+n+1)) :
    S1 n m a b t ⟨(i:ℕ)+1, by omega⟩ j
      = sylvester (n+1) m (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) b ⟨(i:ℕ)+1, by omega⟩ j
        + t * S1 n m a b t ⟨(i:ℕ), by omega⟩ j := by
  have hi1 : (i:ℕ) + 1 < m + n + 1 := by omega
  have hi0 : (i:ℕ) < m + n + 1 := by omega
  by_cases hj : (j : ℕ) < m
  · rw [S1, dif_pos hj, sylvester, if_pos hj,
      show ((⟨(i:ℕ)+1, by omega⟩ : Fin (m+n+1)) : ℤ) = ((i : ℤ) + 1) from by push_cast; ring,
      show ((⟨(i:ℕ), by omega⟩ : Fin (m+n+1)) : ℤ) = ((i : ℤ)) from by push_cast; ring,
      S1, dif_pos hj]
    rw [show ((i : ℤ) + 1) - (j : ℤ) = ((i : ℤ) - (j : ℤ)) + 1 from by ring]
    rw [coeff_h_int_succ a ha t ((i : ℤ) - (j : ℤ))]
    ring
  · rw [S1, dif_neg hj, sylvester, if_neg hj,
      show ((⟨(i:ℕ)+1, by omega⟩ : Fin (m+n+1)) : ℤ) = ((i : ℤ) + 1) from by push_cast; ring,
      show ((⟨(i:ℕ), by omega⟩ : Fin (m+n+1)) : ℤ) = ((i : ℤ)) from by push_cast; ring,
      S1, dif_neg hj]
    rw [show ((i : ℤ) + 1) - ((j : ℤ) - m) = (((i : ℤ) - ((j : ℤ) - m)) + 1) from by ring]
    rw [G_succ' m b hb t ((i : ℤ) - ((j : ℤ) - m))]
lemma G_zero (b : ℕ → ℤ) (t : ℤ) : G b t 0 = b 0 := by
  rw [G, dif_pos (le_refl (0:ℤ))]
  simp

lemma G_eq_zero (b : ℕ → ℤ) (t : ℤ) {l : ℤ} (hl : l < 0) : G b t l = 0 := by
  rw [G, dif_neg (by omega)]

lemma coeffOf_h_nonpos (n : ℕ) (a : ℕ → ℤ) (t : ℤ) (K : ℤ) (hK : K ≤ 0) :
    coeffOf (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) (n + 1) K = coeffOf a n K := by
  rcases lt_or_eq_of_le hK with h | h
  · rw [coeffOf_neg _ (n+1) h, coeffOf_neg a n h]
  · subst h
    rw [coeffOf_h_zero, coeffOf_nat_zero]

lemma G_eq_coeffOf_nonpos (m : ℕ) (b : ℕ → ℤ) (t : ℤ) (K : ℤ) (hK : K ≤ 0) :
    G b t K = coeffOf b m K := by
  rcases lt_or_eq_of_le hK with h | h
  · rw [G_eq_zero b t h, coeffOf_neg b m h]
  · subst h
    rw [G_zero b t, coeffOf_nat_zero]

lemma S1_zero_row (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) (j : Fin (m+n+1)) :
    S1 n m a b t 0 j
      = sylvester (n+1) m (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) b 0 j := by
  by_cases hj : (j : ℕ) < m
  · rw [S1_entry_f n m a b t 0 j hj, sylvester, if_pos hj]
    show coeffOf a n (0 - (j : ℤ))
      = coeffOf (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) (n + 1) (0 - (j : ℤ))
    rw [coeffOf_h_nonpos n a t _ (by omega)]
  · rw [S1_entry_b n m a b t 0 j hj, sylvester, if_neg hj]
    show G b t (0 - ((j : ℤ) - m)) = coeffOf b m (0 - ((j : ℤ) - m))
    rw [G_eq_coeffOf_nonpos m b t _ (by omega)]

lemma S1_det (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ)
    (ha : ∀ k, n < k → a k = 0) (hb : ∀ k, m < k → b k = 0) :
    (S1 n m a b t).det
      = (sylvester (n+1) m (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) b).det :=
  Matrix.det_eq_of_forall_row_eq_smul_add_pred (c := fun _ => t)
    (A_zero := fun j => S1_zero_row n m a b t j)
    (A_succ := fun i j => S1_row_succ n m a b t ha hb i j)
private noncomputable def Sfinal (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) :
    Matrix (Fin (m + n + 1)) (Fin (m + n + 1)) ℤ :=
  fun i j => if (j : ℕ) < m then coeffOf a n ((i : ℤ) - (j : ℤ))
    else if ((j : ℕ) - m) < n then coeffOf b m ((i : ℤ) - (((j : ℕ) - m : ℕ) : ℤ))
    else G b t ((i : ℤ) - (((j : ℕ) - m : ℕ) : ℤ))

-- The block column of `Sfinal` (top-right block, a single column).
private noncomputable def Bcol (n m : ℕ) (b : ℕ → ℤ) (t : ℤ) : Matrix (Fin (m + n)) (Fin 1) ℤ :=
  fun i _ => G b t ((i : ℤ) - (n : ℤ))

-- The 1x1 bottom-right block.
private def Dblk (m : ℕ) (b : ℕ → ℤ) (t : ℤ) : Matrix (Fin 1) (Fin 1) ℤ :=
  fun _ _ => evalPoly m b t

lemma Sfinal_block (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) :
    fromBlocks (sylvester n m a b) (Bcol n m b t) 0 (Dblk m b t)
      = (Sfinal n m a b t).submatrix finSumFinEquiv finSumFinEquiv := by
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · rw [fromBlocks_apply₁₁, submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
      Sfinal, sylvester, Fin.coe_castAdd, Fin.coe_castAdd]
    by_cases hj : (j : ℕ) < m
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, if_pos (by omega : ((j : ℕ) - m) < n)]
      congr 2
      push_cast [Nat.cast_sub (by omega : m ≤ (j:ℕ))]
      ring
  · rw [fromBlocks_apply₁₂, submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Sfinal, Bcol, Fin.coe_castAdd, Fin.coe_natAdd]
    have hj : (j : ℕ) = 0 := by have := j.isLt; omega
    rw [if_neg (by show ¬ (m + n + (j : ℕ) < m); omega)]
    rw [if_neg (by show ¬ (m + n + (j : ℕ) - m) < n; omega)]
    congr 2
    omega
  · rw [fromBlocks_apply₂₁, submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      Sfinal, Fin.coe_castAdd, zero_apply]
    have hi : ((Fin.natAdd (m + n) i : Fin (m + n + 1)) : ℤ) = (m : ℤ) + (n : ℤ) := by
      rw [Fin.coe_natAdd]
      have : (i : ℕ) = 0 := by have := i.isLt; omega
      push_cast [this]
      ring
    by_cases hj : (j : ℕ) < m
    · rw [if_pos hj]
      have harg : ((Fin.natAdd (m + n) i : Fin (m + n + 1)) : ℤ) - (j : ℤ)
          = ((m + n - (j : ℕ) : ℕ) : ℤ) := by
        rw [hi, Nat.cast_sub (by omega : (j:ℕ) ≤ m + n)]
        push_cast
        ring
      rw [harg]
      rw [coeffOf_eq_zero a n (m + n - j) (by omega)]
    · rw [if_neg hj]
      rw [if_pos (by have := j.isLt; omega : ((j : ℕ) - m) < n)]
      have harg : ((Fin.natAdd (m + n) i : Fin (m + n + 1)) : ℤ) - ((j : ℤ) - m)
          = ((2 * m + n - (j : ℕ) : ℕ) : ℤ) := by
        rw [hi]
        rw [show (m : ℤ) + (n : ℤ) - ((j : ℤ) - m) = (((m + n) - ((j : ℕ) - m) : ℕ) : ℤ) from by
          rw [Nat.cast_sub (by have := j.isLt; omega : ((j : ℕ) - m) ≤ m + n)]
          rw [Nat.cast_sub (by have := j.isLt; omega : m ≤ (j:ℕ))]
          push_cast
          ring]
        congr 1
        omega
      rw [show ((Fin.natAdd (m + n) i : Fin (m + n + 1)) : ℤ) - ↑(↑j - m) = ((2 * m + n - (j : ℕ) : ℕ) : ℤ) from by
        rw [Nat.cast_sub (by have := j.isLt; omega : m ≤ (j:ℕ))]
        exact harg]
      rw [coeffOf_eq_zero b m (2 * m + n - j) (by have := j.isLt; omega)]
  · rw [fromBlocks_apply₂₂, submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
      Sfinal, Dblk, Fin.coe_natAdd]
    have hj : (j : ℕ) = 0 := by have := j.isLt; omega
    have hi : (i : ℕ) = 0 := by have := i.isLt; omega
    have hcast : m + n + (j : ℕ) - m = n := by omega
    have h1 : ¬ (m + n + (j : ℕ) < m) := by omega
    have h2 : ¬ (m + n + (j : ℕ) - m) < n := by omega
    rw [if_neg h1, if_neg h2, ← G_eq_evalPoly m b t]
    congr 2
    simp only [Fin.coe_natAdd, hcast]
    omega

lemma det_fromBlocks_final (m n : ℕ) (A : Matrix (Fin (m + n)) (Fin (m + n)) ℤ)
    (B : Matrix (Fin (m + n)) (Fin 1) ℤ) (D : Matrix (Fin 1) (Fin 1) ℤ) :
    (fromBlocks A B 0 D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₂₁ A B D

/-- Determinant of the final block-triangular matrix. -/
lemma Sfinal_det (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) :
    (Sfinal n m a b t).det = (sylvester n m a b).det * evalPoly m b t := by
  have h := Sfinal_block n m a b t
  have hdet : (Sfinal n m a b t).det
      = (fromBlocks (sylvester n m a b) (Bcol n m b t) 0 (Dblk m b t)).det := by
    have h1 : (Sfinal n m a b t).det
        = ((Sfinal n m a b t).submatrix finSumFinEquiv finSumFinEquiv).det := by
      rw [Matrix.det_submatrix_equiv_self]
    rw [h1, ← h]
  rw [hdet, det_fromBlocks_final, Matrix.det_fin_one]
  rfl

private noncomputable def Nstep (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) (s : ℕ) :
    Matrix (Fin (m + n + 1)) (Fin (m + n + 1)) ℤ :=
  fun i j => if (j : ℕ) < m then coeffOf a n ((i : ℤ) - (j : ℤ))
    else if ((j : ℕ) - m) < s then coeffOf b m ((i : ℤ) - (((j : ℕ) - m : ℕ) : ℤ))
    else G b t ((i : ℤ) - (((j : ℕ) - m : ℕ) : ℤ))

lemma Nstep_zero (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) : Nstep n m a b t 0 = S1 n m a b t := by
  ext i j
  rw [Nstep]
  by_cases hj : (j : ℕ) < m
  · rw [if_pos hj, S1_entry_f n m a b t i j hj]
  · rw [if_neg hj, if_neg (Nat.not_lt_zero _), S1_entry_b n m a b t i j hj]
    congr 1
    rw [Nat.cast_sub (by omega : m ≤ (j:ℕ))]

lemma Nstep_natAdd (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) (s : ℕ) (i : Fin (m+n+1)) (r : Fin (n+1)) :
    Nstep n m a b t s i (Fin.natAdd m r)
      = if (r:ℕ) < s then coeffOf b m ((i:ℤ) - (r:ℤ)) else G b t ((i:ℤ) - (r:ℤ)) := by
  rw [Nstep]
  rw [if_neg (by show ¬ (m + (r:ℕ) < m); omega)]
  rw [show ((Fin.natAdd m r : Fin (m+n+1)) : ℕ) - m = (r:ℕ) from by show m + (r:ℕ) - m = _; omega]

lemma Nstep_castAdd (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) (s : ℕ) (i : Fin (m+n+1)) (r : Fin m) :
    Nstep n m a b t s i (Fin.castAdd (n+1) r) = coeffOf a n ((i:ℤ) - (r:ℤ)) := by
  rw [Nstep]
  rw [if_pos (by show (r:ℕ) < m; exact r.isLt)]
  rfl
lemma Nstep_b (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) (s : ℕ) (i : Fin (m+n+1)) (r : ℕ)
    (h : m + r < m + n + 1) :
    Nstep n m a b t s i ⟨m + r, h⟩
      = if r < s then coeffOf b m ((i:ℤ) - r) else G b t ((i:ℤ) - r) := by
  rw [Nstep]
  rw [if_neg (by show ¬ (m + r < m); omega)]
  have hcm : ((⟨m + r, h⟩ : Fin (m+n+1)) : ℕ) - m = r := by
    show m + r - m = r; omega
  rw [hcm]

lemma Nstep_f (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) (s : ℕ) (i : Fin (m+n+1)) (r : ℕ)
    (h : r < m + n + 1) (hr : r < m) :
    Nstep n m a b t s i ⟨r, h⟩ = coeffOf a n ((i:ℤ) - r) := by
  rw [Nstep]
  rw [if_pos hr]
lemma Nstep_succ (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) (s : ℕ) (hs : s < n)
    (hb : ∀ k, m < k → b k = 0) :
    Nstep n m a b t (s+1)
      = updateCol (Nstep n m a b t s) ⟨m + s, by omega⟩
          (fun i => Nstep n m a b t s i ⟨m + s, by omega⟩
            - t * Nstep n m a b t s i ⟨m + s + 1, by omega⟩) := by
  ext i j
  rw [updateCol_apply]
  by_cases hj : (j:ℕ) < m
  · have hne : ¬ j = ⟨m + s, by omega⟩ := by
      intro h
      rw [h] at hj
      simp only [Fin.val_mk] at hj
      omega
    rw [if_neg hne]
    rw [Nstep_f n m a b t (s+1) i (j:ℕ) j.isLt hj, Nstep_f n m a b t s i (j:ℕ) j.isLt hj]
  · obtain ⟨r, hr⟩ : ∃ r, (j:ℕ) = m + r := ⟨(j:ℕ) - m, by omega⟩
    have hjval : ((⟨m + r, by omega⟩ : Fin (m+n+1)) : ℕ) = (j:ℕ) := by
      simp only [Fin.val_mk]; omega
    rw [if_congr (show (j = ⟨m + s, by omega⟩) ↔ (r = s) from by
      constructor
      · intro h
        have h1 : ((⟨m + s, by omega⟩ : Fin (m+n+1)) : ℕ) = m + s := rfl
        have h2 : (j:ℕ) = m + s := by rw [h, h1]
        omega
      · intro h
        apply Fin.ext
        show (j:ℕ) = m + s
        omega) rfl rfl]
    by_cases hrs : r < s
    · rw [if_neg (by omega : ¬ r = s)]
      rw [show Nstep n m a b t s i j = Nstep n m a b t s i ⟨m+r, by omega⟩ from by
        congr 2
        apply Fin.ext
        simp only [Fin.val_mk]
        omega]
      rw [Nstep_b n m a b t s i r (h := by omega), if_pos hrs]
      rw [show Nstep n m a b t (s+1) i j = Nstep n m a b t (s+1) i ⟨m+r, by omega⟩ from by
        congr 2
        apply Fin.ext
        simp only [Fin.val_mk]
        omega]
      rw [Nstep_b n m a b t (s+1) i r (h := by omega), if_pos (by omega : r < s+1)]
    · by_cases hre : r = s
      · rw [if_pos hre]
        rw [show Nstep n m a b t (s+1) i j = Nstep n m a b t (s+1) i ⟨m+s, by omega⟩ from by
          congr 2
          apply Fin.ext
          simp only [Fin.val_mk]
          omega]
        rw [Nstep_b n m a b t (s+1) i s (h := by omega)]
        rw [if_pos (by omega : s < s+1)]
        rw [show Nstep n m a b t s i ⟨m + s, by omega⟩ = G b t ((i:ℤ) - s) from by
          rw [Nstep_b n m a b t s i s (h := by omega)]
          rw [if_neg (by omega : ¬ s < s)]]
        rw [show Nstep n m a b t s i ⟨m + s + 1, by omega⟩ = G b t ((i:ℤ) - ((s:ℤ) + 1)) from by
          have h1 : (⟨m + s + 1, by omega⟩ : Fin (m+n+1)) = ⟨m + (s+1), by omega⟩ := rfl
          rw [h1]
          rw [Nstep_b n m a b t s i (r := s+1) (h := by omega)]
          rw [if_neg (by omega : ¬ s+1 < s)]
          have h2 : ((s + 1 : ℕ) : ℤ) = (s:ℤ) + 1 := by push_cast; ring
          rw [h2]]
        rw [show G b t ((i:ℤ) - (s:ℤ))
            = coeffOf b m ((i:ℤ) - (s:ℤ)) + t * G b t (((i:ℤ) - (s:ℤ)) - 1) from by
          have := G_succ' m b hb t (((i:ℤ) - (s:ℤ)) - 1)
          rwa [show ((i:ℤ) - (s:ℤ)) - 1 + 1 = ((i:ℤ) - (s:ℤ)) by ring] at this]
        have h3 : ((i:ℤ) - ((s:ℤ) + 1)) = (((i:ℤ) - (s:ℤ)) - 1) := by ring
        rw [h3]
        ring
      · rw [if_neg hre]
        rw [show Nstep n m a b t (s+1) i j = Nstep n m a b t (s+1) i ⟨m+r, by omega⟩ from by
          congr 2
          apply Fin.ext
          simp only [Fin.val_mk]
          omega]
        rw [show Nstep n m a b t s i j = Nstep n m a b t s i ⟨m+r, by omega⟩ from by
          congr 2
          apply Fin.ext
          simp only [Fin.val_mk]
          omega]
        rw [Nstep_b n m a b t (s+1) i r (h := by omega), Nstep_b n m a b t s i r (h := by omega)]
        rw [if_congr (show r < s + 1 ↔ r < s by omega) rfl rfl]
lemma Nstep_det (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) (hb0 : ∀ k, m < k → b k = 0) (s : ℕ) (hs : s ≤ n) :
    (Nstep n m a b t s).det = (S1 n m a b t).det := by
  induction s with
  | zero => rw [Nstep_zero]
  | succ s ih =>
    have hs' : s < n := by omega
    rw [Nstep_succ n m a b t s hs' hb0]
    have hne : (⟨m + s, by omega⟩ : Fin (m+n+1)) ≠ ⟨m + s + 1, by omega⟩ := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_mk] at hh
      omega
    rw [show (fun i => Nstep n m a b t s i ⟨m + s, by omega⟩ - t * Nstep n m a b t s i ⟨m + s + 1, by omega⟩)
        = (fun i => Nstep n m a b t s i ⟨m + s, by omega⟩ + (-t) • Nstep n m a b t s i ⟨m + s + 1, by omega⟩) from by
      funext i; rw [smul_eq_mul]; ring]
    rw [Matrix.det_updateCol_add_smul_self _ hne]
    exact ih (by omega)
lemma Sfinal_eq_Nstep (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ) :
    Sfinal n m a b t = Nstep n m a b t n := by
  ext i j
  rw [Sfinal, Nstep]

/-- Value of the cyclic rotation `finRotate N` at `j`. -/
lemma finRotate_val {N : ℕ} (j : Fin N) :
    ((finRotate N j : Fin N) : ℕ) = ((j : ℕ) + 1) % N := by
  match N with
  | 0 => exact j.elim0
  | N + 1 =>
    rw [coe_finRotate]
    split_ifs with h
    · rw [h, Fin.val_last, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt]
      have : (j : ℕ) < N := Fin.val_lt_last h
      omega

lemma finRotate_pow_val {N : ℕ} (k : ℕ) (j : Fin N) :
    (((finRotate N) ^ k) j : ℕ) = ((j : ℕ) + k) % N := by
  induction k with
  | zero => rw [pow_zero, Equiv.Perm.one_apply, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val, ih, Nat.mod_add_mod,
      show (j : ℕ) + k + 1 = (j : ℕ) + (k + 1) from by omega]

lemma neg_one_pow_mod_two (x : ℕ) : (-1 : ℤˣ) ^ x = (-1) ^ (x % 2) := by
  conv => lhs; rw [← Nat.div_add_mod x 2]
  rw [pow_add, pow_mul, show ((-1 : ℤˣ)) ^ 2 = 1 by rw [pow_two]; exact Int.units_mul_self _]
  rw [one_pow, one_mul]

lemma neg_one_pow_eq_of_mod_two (x y : ℕ) (h : x % 2 = y % 2) :
    (-1 : ℤˣ) ^ x = (-1) ^ y := by
  rw [neg_one_pow_mod_two x, neg_one_pow_mod_two y, h]

lemma parity_mul_sub (N k : ℕ) (hk : k + 1 ≤ N) :
    (k * (N - k) + (N - 1)) % 2 = ((k + 1) * (N - (k + 1))) % 2 := by
  have h : k * (N - k) + (N - 1) = (k + 1) * (N - (k + 1)) + 2 * k := by
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub (show k ≤ N by omega), Nat.cast_sub hk, Nat.cast_sub (show 1 ≤ N by omega)]
    ring
  rw [h]
  omega

lemma sign_finRotate_pow (N k : ℕ) : k ≤ N →
    ((finRotate N) ^ k).sign = (-1 : ℤˣ) ^ (k * (N - k)) := by
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [pow_succ, Equiv.Perm.sign_mul, ih (by omega)]
    have hsign : (finRotate N).sign = (-1 : ℤˣ) ^ (N - 1) := by
      match N with
      | 0 => omega
      | N' + 1 =>
        rw [sign_finRotate]
        exact congrArg (fun x => (-1 : ℤˣ) ^ x) (by omega)
    rw [hsign, ← pow_add]
    exact neg_one_pow_eq_of_mod_two _ _ (parity_mul_sub N k hk)

lemma swap_entry (n m : ℕ) (a b : ℕ → ℤ) (i j : Fin (n + m)) :
    sylvester m n b a i j
      = sylvester n m a b (finCongr (Nat.add_comm n m) i)
          (((finRotate (m + n)) ^ m) (finCongr (Nat.add_comm n m) j)) := by
  rw [sylvester, sylvester]
  have hj : (((finRotate (m + n)) ^ m) (finCongr (Nat.add_comm n m) j) : ℕ)
      = ((j : ℕ) + m) % (m + n) := by
    rw [finRotate_pow_val]
    have : ((finCongr (Nat.add_comm n m) j : Fin (m + n)) : ℕ) = (j : ℕ) := by
      rw [finCongr_apply]; simp
    rw [this]
  have hi : ((finCongr (Nat.add_comm n m) i : Fin (m + n)) : ℤ) = (i : ℤ) := by
    rw [finCongr_apply]; simp
  by_cases h : (j : ℕ) < n
  · rw [if_pos h]
    have hlt : ((j : ℕ) + m) % (m + n) = (j : ℕ) + m := by rw [Nat.mod_eq_of_lt]; omega
    rw [hj, hlt]
    rw [if_neg (by omega : ¬ ((j : ℕ) + m) < m)]
    rw [hi]
    congr 1
    push_cast
    ring
  · rw [if_neg h]
    have hlt : ((j : ℕ) + m) % (m + n) = (j : ℕ) + m - (m + n) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hj, hlt]
    rw [if_pos (by omega : ((j : ℕ) + m - (m + n)) < m)]
    rw [hi]
    have h' : (j : ℕ) + m - (m + n) = (j : ℕ) - n := by omega
    rw [h', Nat.cast_sub (by omega : n ≤ (j : ℕ))]

/-- 11. Theorem: (1) `S(g,f;m,n)` is obtained from `S(f,g;n,m)` by the column
permutation rotating columns by `m` positions (column `j` of `S(f,g;n,m)` goes to
column `n+j` of `S(g,f;m,n)` for `j ≤ m` and column `j-m` for `j > m`, in 1-based
notation); entrywise, `S(g,f;m,n) i j = S(f,g;n,m) i' (rot^m j')` with `i'`, `j'`
the canonical index identifications; (2) `det(S(g,f;m,n)) = (-1)^{mn} det(S(f,g;n,m))`. -/
theorem resultant_swap (n m : ℕ) (a b : ℕ → ℤ) :
    (∀ i j : Fin (n + m),
      sylvester m n b a i j =
        sylvester n m a b (finCongr (Nat.add_comm n m) i)
          (((finRotate (m + n)) ^ m) (finCongr (Nat.add_comm n m) j))) ∧
    resultant m n b a = (-1) ^ (m * n) * resultant n m a b := by
  have hsub : sylvester m n b a
      = ((sylvester n m a b).submatrix id ((finRotate (m + n)) ^ m)).submatrix
          (finCongr (Nat.add_comm n m)) (finCongr (Nat.add_comm n m)) := by
    ext i j
    exact swap_entry n m a b i j
  refine ⟨fun i j => swap_entry n m a b i j, ?_⟩
  rw [resultant, resultant, hsub]
  rw [Matrix.det_submatrix_equiv_self (finCongr (Nat.add_comm n m))]
  rw [Matrix.det_permute', sign_finRotate_pow]
  · rw [show m + n - m = n from by omega]
    push_cast
    ring
  · omega

/-- 12. Theorem: for `h(x) = f(x)(x - t)`, where `f` has coefficients `a` truncated
at degree `n` (`ha : ∀ k, n < k → a k = 0`) and `g` has coefficients `b` truncated
at degree `m` (`hb : ∀ k, m < k → b k = 0`):
`det(S(h,g;n+1,m)) = det(S(f,g;n,m)) g(t)`, and
`det(S(g,h;m,n+1)) = (-1)^m det(S(g,f;m,n)) g(t)`. -/
theorem resultant_recursive (n m : ℕ) (a b : ℕ → ℤ) (t : ℤ)
    (ha : ∀ k, n < k → a k = 0) (hb : ∀ k, m < k → b k = 0) :
    resultant (n + 1) m (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) b
      = resultant n m a b * evalPoly m b t ∧
    resultant m (n + 1) b (fun k => if k = 0 then a 0 else a k - t * a (k - 1))
      = (-1) ^ m * resultant m n b a * evalPoly m b t := by
  have hmain : resultant (n + 1) m (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) b
      = resultant n m a b * evalPoly m b t := by
    have hcol : (Sfinal n m a b t).det = (S1 n m a b t).det := by
      rw [Sfinal_eq_Nstep, Nstep_det n m a b t hb n (le_refl n)]
    rw [resultant, ← S1_det n m a b t ha hb, ← hcol, Sfinal_det, resultant]
  refine ⟨hmain, ?_⟩
  have hswap1 := (resultant_swap m (n + 1) b (fun k => if k = 0 then a 0 else a k - t * a (k - 1))).2
  have hswap2 := (resultant_swap n m a b).2
  have hR : resultant (n + 1) m (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) b
      = (-1) ^ ((n + 1) * m) * resultant m (n + 1) b (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) :=
    hswap1
  have hv : (-1 : ℤ) ^ ((n + 1) * m) * (-1 : ℤ) ^ ((n + 1) * m) = 1 := by
    rw [← pow_add, show (n + 1) * m + (n + 1) * m = 2 * ((n + 1) * m) from by ring,
      pow_mul]
    norm_num
  have h1 : (-1 : ℤ) ^ ((n + 1) * m) * resultant m (n + 1) b (fun k => if k = 0 then a 0 else a k - t * a (k - 1))
      = resultant n m a b * evalPoly m b t := by
    rw [← hR, hmain]
  have hgoal : resultant m (n + 1) b (fun k => if k = 0 then a 0 else a k - t * a (k - 1))
      = (-1) ^ ((n + 1) * m) * (resultant n m a b * evalPoly m b t) := by
    calc resultant m (n + 1) b (fun k => if k = 0 then a 0 else a k - t * a (k - 1))
        = 1 * resultant m (n + 1) b (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) := by rw [one_mul]
      _ = ((-1 : ℤ) ^ ((n + 1) * m) * (-1 : ℤ) ^ ((n + 1) * m)) * resultant m (n + 1) b (fun k => if k = 0 then a 0 else a k - t * a (k - 1)) := by rw [hv]
      _ = (-1 : ℤ) ^ ((n + 1) * m) * ((-1 : ℤ) ^ ((n + 1) * m) * resultant m (n + 1) b (fun k => if k = 0 then a 0 else a k - t * a (k - 1))) := by ring
      _ = (-1 : ℤ) ^ ((n + 1) * m) * (resultant n m a b * evalPoly m b t) := by rw [h1]
  have hgoal2 : resultant m (n + 1) b (fun k => if k = 0 then a 0 else a k - t * a (k - 1))
      = (-1 : ℤ) ^ m * resultant m n b a * evalPoly m b t := by
    rw [hgoal, hswap2]
    rw [show (n + 1) * m = m * n + m from by ring, pow_add]
    ring
  exact hgoal2

/-- The polynomial `∑ₖ a k X^(d-k)` attached to `evalPoly d a`. -/
private noncomputable def polyOf (d : ℕ) (a : ℕ → ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (a k) * Polynomial.X ^ (d - k)

private theorem eval_polyOf (d : ℕ) (a : ℕ → ℤ) (z : ℤ) :
    Polynomial.eval z (polyOf d a) = evalPoly d a z := by
  rw [evalPoly, polyOf]
  rw [show (∑ k ∈ Finset.range (d + 1), Polynomial.C (a k) * Polynomial.X ^ (d - k))
      = ∑ k ∈ Finset.range (d + 1), Polynomial.monomial (d - k) (a k) from by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Polynomial.C_mul_X_pow_eq_monomial]]
  rw [Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Polynomial.eval_monomial, mul_comm]

private theorem natDegree_polyOf_le (d : ℕ) (a : ℕ → ℤ) : (polyOf d a).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [polyOf, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have : N ≠ d - k := by omega
  rw [if_neg this, mul_zero]

private theorem coeff_polyOf (d : ℕ) (a : ℕ → ℤ) (j : ℕ) (hj : j ≤ d) :
    (polyOf d a).coeff (d - j) = a j := by
  rw [polyOf, Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
  · intro k hk hkj
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [if_neg, mul_zero]
    intro h
    apply hkj
    omega
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private theorem polyOf_eq_mul_div (d : ℕ) (a : ℕ → ℤ) (r : ℤ)
    (hr : evalPoly d a r = 0) :
    polyOf d a = (Polynomial.X - Polynomial.C r) * (polyOf d a /ₘ (Polynomial.X - Polynomial.C r)) := by
  have hmonic : (Polynomial.X - Polynomial.C r : Polynomial ℤ).Monic := Polynomial.monic_X_sub_C r
  have hdvd : (Polynomial.X - Polynomial.C r) ∣ polyOf d a := by
    rw [Polynomial.dvd_iff_isRoot]
    rw [Polynomial.IsRoot]
    rw [eval_polyOf]
    exact hr
  have hmod : polyOf d a %ₘ (Polynomial.X - Polynomial.C r) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).mpr hdvd
  have h := Polynomial.modByMonic_add_div (polyOf d a) hmonic
  rw [hmod, zero_add] at h
  exact h.symm

private theorem natDegree_div_center (d : ℕ) (a : ℕ → ℤ) (r : ℤ) (hd : 1 ≤ d) :
    (polyOf d a /ₘ (Polynomial.X - Polynomial.C r)).natDegree ≤ d - 1 := by
  have hmonic : (Polynomial.X - Polynomial.C r : Polynomial ℤ).Monic := Polynomial.monic_X_sub_C r
  have h2 := natDegree_polyOf_le d a
  rcases eq_or_ne (polyOf d a /ₘ (Polynomial.X - Polynomial.C r)) 0 with h | h
  · rw [h]
    simp
  · rcases eq_or_ne (polyOf d a) 0 with h0 | h0
    · rw [h0, Polynomial.zero_divByMonic] at h
      exact absurd rfl h
    · have hdeg := Polynomial.degree_divByMonic_lt (polyOf d a) hmonic h0 (by
        rw [Polynomial.degree_X_sub_C]
        exact WithBot.coe_lt_coe.mpr (by omega))
      rw [Polynomial.degree_eq_natDegree h] at hdeg
      have hp : (polyOf d a).degree ≤ (d : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree h0]
        exact_mod_cast h2
      have hlt : ((polyOf d a /ₘ (Polynomial.X - Polynomial.C r)).natDegree : WithBot ℕ) < (d : WithBot ℕ) :=
        lt_of_lt_of_le hdeg hp
      have : (polyOf d a /ₘ (Polynomial.X - Polynomial.C r)).natDegree < d := by
        exact_mod_cast hlt
      omega

private theorem evalPoly_split (N : ℕ) (A : ℕ → ℤ) (t z : ℤ)
    (hr : evalPoly (N + 1) A t = 0) :
    evalPoly (N + 1) A z
      = (z - t) * evalPoly N (fun k => ∑ j ∈ Finset.range (k + 1), A j * t ^ (k - j)) z := by
  set A' : ℕ → ℤ := fun k => ∑ j ∈ Finset.range (k + 1), A j * t ^ (k - j) with hA'
  have hA0 : A' 0 = A 0 := by simp [hA']
  have hA_rec : ∀ k, A' (k + 1) = A (k + 1) + t * A' k := by
    intro k
    show (∑ j ∈ Finset.range (k + 1 + 1), A j * t ^ (k + 1 - j)) = _
    rw [Finset.sum_range_succ]
    have hsp : (∑ j ∈ Finset.range (k + 1), A j * t ^ (k + 1 - j))
        = t * ∑ j ∈ Finset.range (k + 1), A j * t ^ (k - j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show k + 1 - j = (k - j) + 1 from by omega, pow_succ]
      ring
    rw [hsp]
    rw [show k + 1 - (k + 1) = 0 from by omega, pow_zero, mul_one]
    ring
  have hroot : t * A' N = - A (N + 1) := by
    have h := hr
    rw [evalPoly, Finset.sum_range_succ] at h
    have hsp : (∑ k ∈ Finset.range (N + 1), A k * t ^ (N + 1 - k)) = t * A' N := by
      rw [hA', Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show N + 1 - k = (N - k) + 1 from by omega, pow_succ]
      ring
    rw [hsp] at h
    rw [show N + 1 - (N + 1) = 0 from by omega, pow_zero, mul_one] at h
    omega
  rw [evalPoly, evalPoly, Finset.sum_range_succ, Finset.sum_range_succ]
  rw [show N + 1 - N = 1 from by omega, pow_one]
  rw [show N + 1 - (N + 1) = 0 from by omega, pow_zero, mul_one]
  -- telescoping
  have htel : (z - t) * (∑ k ∈ Finset.range (N + 1), A' k * z ^ (N - k))
      = (∑ k ∈ Finset.range (N + 1), A k * z ^ (N + 1 - k)) - t * A' N := by
    rw [sub_mul]
    have hz : z * (∑ k ∈ Finset.range (N + 1), A' k * z ^ (N - k))
        = ∑ k ∈ Finset.range (N + 1), A' k * z ^ (N + 1 - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show N + 1 - k = (N - k) + 1 from by omega, pow_succ]
      ring
    rw [hz]
    have ht : t * (∑ k ∈ Finset.range (N + 1), A' k * z ^ (N - k))
        = (∑ x ∈ Finset.range N, t * (A' x * z ^ (N - x))) + t * A' N := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      rw [show N - N = 0 from by omega, pow_zero, mul_one]
    rw [ht]
    have hz2 : (∑ k ∈ Finset.range (N + 1), A' k * z ^ (N + 1 - k))
        = (∑ x ∈ Finset.range N, A' (x + 1) * z ^ (N - x)) + A' 0 * z ^ (N + 1) := by
      rw [Finset.sum_range_succ' (n := N)]
      rw [show N + 1 - 0 = N + 1 from by omega]
      rw [show (∑ x ∈ Finset.range N, A' (x + 1) * z ^ (N + 1 - (x + 1)))
          = ∑ x ∈ Finset.range N, A' (x + 1) * z ^ (N - x) from by
        apply Finset.sum_congr rfl
        intro x hx
        rw [show N + 1 - (x + 1) = N - x from by omega]]
    rw [hz2, hA0]
    have hp : (∑ x ∈ Finset.range N, A' (x + 1) * z ^ (N - x))
        - (∑ x ∈ Finset.range N, t * (A' x * z ^ (N - x)))
        = ∑ x ∈ Finset.range N, A (x + 1) * z ^ (N - x) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [hA_rec x]
      ring
    have hz3 : (∑ k ∈ Finset.range (N + 1), A k * z ^ (N + 1 - k))
        = (∑ x ∈ Finset.range N, A (x + 1) * z ^ (N - x)) + A 0 * z ^ (N + 1) := by
      rw [Finset.sum_range_succ' (n := N)]
      rw [show N + 1 - 0 = N + 1 from by omega]
      rw [show (∑ x ∈ Finset.range N, A (x + 1) * z ^ (N + 1 - (x + 1)))
          = ∑ x ∈ Finset.range N, A (x + 1) * z ^ (N - x) from by
        apply Finset.sum_congr rfl
        intro x hx
        rw [show N + 1 - (x + 1) = N - x from by omega]]
    rw [hz3]
    rw [← hp]
    ring
  rw [htel]
  rw [hroot]
  have hsum : (∑ k ∈ Finset.range (N + 1), A k * z ^ (N + 1 - k))
      = (∑ x ∈ Finset.range N, A x * z ^ (N + 1 - x)) + A N * z := by
    rw [Finset.sum_range_succ, show N + 1 - N = 1 from by omega, pow_one]
  rw [hsum, sub_neg_eq_add]

-- N+1 root split: polyOf (N+1) A = (X - t) * polyOf N A' where A' is synthetic division
private theorem polyOf_split (N : ℕ) (A : ℕ → ℤ) (t : ℤ)
    (hr : evalPoly (N + 1) A t = 0) :
    polyOf (N + 1) A
      = (Polynomial.X - Polynomial.C t) * polyOf N (fun k => ∑ j ∈ Finset.range (k + 1), A j * t ^ (k - j)) := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, eval_polyOf, eval_polyOf]
  exact evalPoly_split N A t z hr

private theorem hfac_gen : ∀ (N : ℕ) (M : ℕ) (A B : ℕ → ℤ) (r : Fin N → ℤ) (A0 : ℤ),
    polyOf N A = Polynomial.C A0 * ∏ i : Fin N, (Polynomial.X - Polynomial.C (r i)) →
    (∀ k, N < k → A k = 0) → (∀ k, M < k → B k = 0) →
    resultant N M A B = A0 ^ M * ∏ i : Fin N, evalPoly M B (r i) := by
  intro N
  induction N with
  | zero =>
    intro M A B r A0 hA hAz hBz
    have hA' : polyOf 0 A = Polynomial.C A0 := by simpa using hA
    have hA0 : A 0 = A0 := by
      have := congrArg (fun p => p.coeff 0) hA'
      simpa [polyOf] using this
    have hconst : ∀ z : ℤ, evalPoly 0 B z = B 0 := by
      intro z
      rw [evalPoly, Finset.sum_range_one, pow_zero, mul_one]
    rw [show (∏ i : Fin 0, evalPoly M B (r i)) = 1 from by simp]
    rw [mul_one, (sylvester_example_constant 0 M A B).1.2]
    rw [hA0]
  | succ N ih =>
    intro M A B r A0 hA hAz hBz
    by_cases hM : M = 0
    · subst hM
      have hconst : ∀ z : ℤ, evalPoly 0 B z = B 0 := by
        intro z
        rw [evalPoly, Finset.sum_range_one, pow_zero, mul_one]
      rw [show (∏ i : Fin (N + 1), evalPoly 0 B (r i)) = ∏ _i : Fin (N + 1), B 0 from
        Finset.prod_congr rfl (fun i _ => hconst (r i))]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [(sylvester_example_constant (N + 1) 0 A B).2.2]
      simp only [pow_zero, mul_one, one_mul]
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
      set t : ℤ := r (Fin.last N) with ht
      set A' : ℕ → ℤ := fun k => ∑ j ∈ Finset.range (k + 1), A j * t ^ (k - j) with hA'def
      have hrlast : evalPoly (N + 1) A t = 0 := by
        have h := congrArg (Polynomial.eval t) hA
        have hev : Polynomial.eval t (polyOf (N + 1) A) = evalPoly (N + 1) A t :=
          eval_polyOf (N + 1) A t
        rw [hev] at h
        have h3 : Polynomial.eval t (Polynomial.C A0 * ∏ i : Fin (N + 1), (Polynomial.X - Polynomial.C (r i))) = 0 := by
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.last N))]
          · ring
          · simp [t]
        rw [h3] at h
        exact h
      have hroot' : t * A' N = - A (N + 1) := by
        have h := hrlast
        rw [evalPoly, Finset.sum_range_succ] at h
        rw [show (∑ k ∈ Finset.range (N + 1), A k * t ^ (N + 1 - k)) = t * A' N from by
          rw [hA'def, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          rw [show N + 1 - k = (N - k) + 1 from by omega, pow_succ]
          ring] at h
        rw [show N + 1 - (N + 1) = 0 from by omega, pow_zero, mul_one] at h
        omega
      have hA'z : ∀ k, N < k → A' k = 0 := by
        have hmul : ∀ k, A' (k + 1) = A (k + 1) + t * A' k := by
          intro k
          show (∑ j ∈ Finset.range (k + 1 + 1), A j * t ^ (k + 1 - j)) = _
          rw [Finset.sum_range_succ]
          have hsp : (∑ j ∈ Finset.range (k + 1), A j * t ^ (k + 1 - j))
              = t * ∑ j ∈ Finset.range (k + 1), A j * t ^ (k - j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mem_range] at hj
            rw [show k + 1 - j = (k - j) + 1 from by omega, pow_succ]
            ring
          rw [hsp]
          rw [show k + 1 - (k + 1) = 0 from by omega, pow_zero, mul_one]
          ring
        intro k hk
        induction k with
        | zero => omega
        | succ k ihk =>
          rw [hmul]
          by_cases hkN : k = N
          · rw [hkN, hroot']
            ring
          · rw [show A' k = 0 from ihk (by omega)]
            rw [hAz (k + 1) (by omega)]
            ring
      have hA'' : polyOf N A' = Polynomial.C A0 * ∏ i : Fin N, (Polynomial.X - Polynomial.C ((r ∘ Fin.castSucc) i)) := by
        have hsplit := polyOf_split N A t hrlast
        rw [show (fun k => ∑ j ∈ Finset.range (k + 1), A j * t ^ (k - j)) = A' from rfl] at hsplit
        have h1 : (Polynomial.X - Polynomial.C t) * polyOf N A' = polyOf (N + 1) A := by
          rw [hsplit]
        have h2 : (Polynomial.X - Polynomial.C t) * polyOf N A'
            = (Polynomial.X - Polynomial.C t)
              * (Polynomial.C A0 * ∏ i : Fin N, (Polynomial.X - Polynomial.C ((r ∘ Fin.castSucc) i))) := by
          rw [h1, hA, Fin.prod_univ_castSucc]
          rw [show (r (Fin.last N)) = t from rfl]
          rw [show (∏ i : Fin N, (Polynomial.X - Polynomial.C (r i.castSucc)))
              = ∏ i : Fin N, (Polynomial.X - Polynomial.C ((r ∘ Fin.castSucc) i)) from rfl]
          ring
        exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero t) h2
      have hih := ih M A' B (r ∘ Fin.castSucc) A0 hA'' hA'z hBz
      have hprod : (∏ i : Fin (N + 1), evalPoly M B (r i))
          = evalPoly M B t * ∏ i : Fin N, evalPoly M B ((r ∘ Fin.castSucc) i) := by
        rw [Fin.prod_univ_castSucc]
        rw [show (r (Fin.last N)) = t from rfl]
        rw [mul_comm]
        rfl
      rw [hprod]
      have hArec : ∀ k, A k = if k = 0 then A' 0 else A' k - t * A' (k - 1) := by
        intro k
        by_cases hk : k = 0
        · subst hk
          rw [if_pos rfl]
          simp [hA'def]
        · rw [if_neg hk]
          have hgoal : A k = (∑ j ∈ Finset.range (k + 1), A j * t ^ (k - j))
              - t * (∑ j ∈ Finset.range k, A j * t ^ (k - 1 - j)) := by
            rw [Finset.sum_range_succ]
            rw [show k - k = 0 from by omega, pow_zero, mul_one]
            rw [show (∑ j ∈ Finset.range k, A j * t ^ (k - j))
                = t * ∑ j ∈ Finset.range k, A j * t ^ (k - 1 - j) from by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mem_range] at hj
              rw [show k - j = (k - 1 - j) + 1 from by omega, pow_succ]
              ring]
            ring
          rw [hgoal]
          have hA'sum : A' (k - 1) = ∑ j ∈ Finset.range ((k - 1) + 1), A j * t ^ (k - 1 - j) := rfl
          rw [show (∑ j ∈ Finset.range k, A j * t ^ (k - 1 - j)) = A' (k - 1) from by
            rw [hA'sum, show (k - 1) + 1 = k from by omega]]
      have hAfun : A = fun k => if k = 0 then A' 0 else A' k - t * A' (k - 1) := funext hArec
      rw [show A = fun k => if k = 0 then A' 0 else A' k - t * A' (k - 1) from hAfun,
        (resultant_recursive N M A' B t hA'z hBz).1]
      rw [hih]
      ring

-- Application: hfac from a pointwise factorization of evalPoly
private theorem coeffOf_trunc (X : ℕ → ℤ) (n : ℕ) :
    coeffOf (fun k => if k ≤ n then X k else 0) n = coeffOf X n := by
  funext k
  rw [coeffOf, coeffOf]
  by_cases h : 0 ≤ k ∧ k ≤ (n : ℤ)
  · rw [if_pos h, if_pos h, if_pos]
    exact Int.toNat_le.mpr h.2
  · rw [if_neg h, if_neg h]

private theorem hfac_of_roots (N M : ℕ) (A B : ℕ → ℤ) (r : Fin N → ℤ)
    (hf : ∀ z : ℤ, evalPoly N A z = A 0 * ∏ i : Fin N, (z - r i)) :
    resultant N M A B = A 0 ^ M * ∏ i : Fin N, evalPoly M B (r i) := by
  let Atr : ℕ → ℤ := fun k => if k ≤ N then A k else 0
  let Btr : ℕ → ℤ := fun k => if k ≤ M then B k else 0
  have hAtr : ∀ k, N < k → Atr k = 0 := by
    intro k hk
    show (if k ≤ N then A k else 0) = 0
    rw [if_neg (by omega)]
  have hBtr : ∀ k, M < k → Btr k = 0 := by
    intro k hk
    show (if k ≤ M then B k else 0) = 0
    rw [if_neg (by omega)]
  have hevalA : ∀ z, evalPoly N Atr z = evalPoly N A z := by
    intro z
    rw [evalPoly, evalPoly]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    show (if k ≤ N then A k else 0) * z ^ (N - k) = A k * z ^ (N - k)
    rw [if_pos (show k ≤ N from by omega)]
  have hevalB : ∀ z, evalPoly M Btr z = evalPoly M B z := by
    intro z
    rw [evalPoly, evalPoly]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    show (if k ≤ M then B k else 0) * z ^ (M - k) = B k * z ^ (M - k)
    rw [if_pos (show k ≤ M from by omega)]
  have hpoly : polyOf N Atr = Polynomial.C (A 0) * ∏ i : Fin N, (Polynomial.X - Polynomial.C (r i)) := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, eval_polyOf]
    rw [hevalA z, hf z]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hres : resultant N M Atr Btr = resultant N M A B := by
    rw [resultant, resultant]
    congr 1
    ext i j
    rw [sylvester, sylvester]
    split_ifs with hj
    · rw [coeffOf_trunc A N]
    · rw [coeffOf_trunc B M]
  rw [← hres, hfac_gen N M Atr Btr r (A 0) hpoly hAtr hBtr]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hevalB]


/-- 13. Theorem: if `f(x) = a₀(x - x₁)…(x - xₙ)`, then
`det(S(f,g;n,m)) = a₀^m g(x₁)…g(xₙ)`; if `g(x) = b₀(x - y₁)…(x - yₘ)`, then
`det(S) = (-1)^{mn} b₀^n f(y₁)…f(yₘ)`. -/
theorem resultant_factorized (n m : ℕ) (a b : ℕ → ℤ) (x : Fin n → ℤ) (y : Fin m → ℤ) :
    ((∀ z : ℤ, evalPoly n a z = a 0 * ∏ i : Fin n, (z - x i)) →
      resultant n m a b = a 0 ^ m * ∏ i : Fin n, evalPoly m b (x i)) ∧
    ((∀ z : ℤ, evalPoly m b z = b 0 * ∏ i : Fin m, (z - y i)) →
      resultant n m a b = (-1) ^ (m * n) * b 0 ^ n * ∏ i : Fin m, evalPoly n a (y i)) := by
  have hfac : ∀ (N M : ℕ) (A B : ℕ → ℤ) (r : Fin N → ℤ),
      (∀ z : ℤ, evalPoly N A z = A 0 * ∏ i : Fin N, (z - r i)) →
      resultant N M A B = A 0 ^ M * ∏ i : Fin N, evalPoly M B (r i) :=
    fun N M A B r => hfac_of_roots N M A B r
  refine ⟨fun h => hfac n m a b x h, fun h => ?_⟩
  have hK : resultant m n b a = b 0 ^ n * ∏ i : Fin m, evalPoly n a (y i) := hfac m n b a y h
  have hswap := (resultant_swap n m a b).2
  rw [hK] at hswap
  have h2 : (-1 : ℤ) ^ (m * n) * (-1) ^ (m * n) = 1 := by
    rw [← pow_add]
    have : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rw [show m * n + m * n = 2 * (m * n) by ring, pow_mul, this, one_pow]
  calc resultant n m a b = 1 * resultant n m a b := (one_mul _).symm
    _ = ((-1 : ℤ) ^ (m * n) * (-1) ^ (m * n)) * resultant n m a b := by rw [h2]
    _ = (-1 : ℤ) ^ (m * n) * ((-1) ^ (m * n) * resultant n m a b) := by ring
    _ = (-1 : ℤ) ^ (m * n) * (b 0 ^ n * ∏ i : Fin m, evalPoly n a (y i)) := by rw [← hswap]
    _ = (-1 : ℤ) ^ (m * n) * b 0 ^ n * ∏ i : Fin m, evalPoly n a (y i) := by ring

theorem aeval_map_intCast (z : ℂ) (p : Polynomial ℤ) :
    (Polynomial.aeval z) (Polynomial.map (Int.castRingHom ℂ) p) = (Polynomial.aeval z) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

private theorem aeval_eval_self (z : ℂ) (p : Polynomial ℂ) : (Polynomial.aeval z) p = Polynomial.eval z p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.eval_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    rw [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl]
    rw [RingHom.id_apply]

/-- 14. Theorem: (1) a common root implies the resultant is `0`; (2) conversely, if
the resultant is `0` and `a₀ ≠ 0` or `b₀ ≠ 0`, then (over `ℂ`, where the book's
polynomials live) `f` and `g` have a common root, as complex polynomials via `aeval`.
The integer-root form is FALSE, e.g. `f = g = 2X - 1`. -/
theorem resultant_common_root_iff (n m : ℕ) (hnm : 1 ≤ m + n) (a b : ℕ → ℤ) :
    ((∃ c : ℤ, evalPoly n a c = 0 ∧ evalPoly m b c = 0) → resultant n m a b = 0) ∧
    (resultant n m a b = 0 → (a 0 ≠ 0 ∨ b 0 ≠ 0) →
      ∃ c : ℂ, Polynomial.aeval c (polyOf n a) = 0 ∧ Polynomial.aeval c (polyOf m b) = 0) := by
  constructor
  · rintro ⟨c, hf, hg⟩
    exact resultant_eq_zero_of_common_root n m hnm a b c hf hg
  · intro hres hne
    by_contra hcon
    push_neg at hcon
    obtain ⟨v, hv, hSv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hres
    set F : Polynomial ℂ := Polynomial.map (Int.castRingHom ℂ) (polyOf n a) with hF
    set G : Polynomial ℂ := Polynomial.map (Int.castRingHom ℂ) (polyOf m b) with hG
    have hFcoeff : F.coeff n = (a 0 : ℂ) := by
      rw [hF, Polynomial.coeff_map]
      exact congrArg (fun z : ℤ => (z : ℂ)) (coeff_polyOf n a 0 (by omega))
    have hGcoeff : G.coeff m = (b 0 : ℂ) := by
      rw [hG, Polynomial.coeff_map]
      exact congrArg (fun z : ℤ => (z : ℂ)) (coeff_polyOf m b 0 (by omega))
    have hF0 : Polynomial.eval 0 F = ((a n : ℤ) : ℂ) := by
      rw [hF]
      rw [show Polynomial.eval (0:ℂ) (Polynomial.map (Int.castRingHom ℂ) (polyOf n a)) = (evalPoly n a 0 : ℂ) from by
        rw [Polynomial.eval_map]
        have h1 : Polynomial.eval₂ (Int.castRingHom ℂ) (0:ℂ) (polyOf n a)
            = (Int.castRingHom ℂ) (Polynomial.eval (0:ℤ) (polyOf n a)) := by
          rw [show ((0:ℂ)) = (Int.castRingHom ℂ) 0 from by simp]
          rw [Polynomial.eval₂_at_apply]
        rw [h1, eval_polyOf]
        rfl]
      rw [evalPoly]
      rw [Finset.sum_eq_single n]
      · rw [show n - n = 0 from by omega, pow_zero, mul_one]
      · intro k hk hkn
        rw [Finset.mem_range] at hk
        have h1 : n - k ≠ 0 := by omega
        rw [zero_pow h1, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    have hG0 : Polynomial.eval 0 G = ((b m : ℤ) : ℂ) := by
      rw [hG]
      rw [show Polynomial.eval (0:ℂ) (Polynomial.map (Int.castRingHom ℂ) (polyOf m b)) = (evalPoly m b 0 : ℂ) from by
        rw [Polynomial.eval_map]
        have h1 : Polynomial.eval₂ (Int.castRingHom ℂ) (0:ℂ) (polyOf m b)
            = (Int.castRingHom ℂ) (Polynomial.eval (0:ℤ) (polyOf m b)) := by
          rw [show ((0:ℂ)) = (Int.castRingHom ℂ) 0 from by simp]
          rw [Polynomial.eval₂_at_apply]
        rw [h1, eval_polyOf]
        rfl]
      rw [evalPoly]
      rw [Finset.sum_eq_single m]
      · rw [show m - m = 0 from by omega, pow_zero, mul_one]
      · intro k hk hkn
        rw [Finset.mem_range] at hk
        have h1 : m - k ≠ 0 := by omega
        rw [zero_pow h1, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    set Uz : Polynomial ℤ :=
      ∑ j : Fin m, Polynomial.C (v (Fin.castAdd n j)) * Polynomial.X ^ (m - 1 - (j : ℕ)) with hUz
    set Vz : Polynomial ℤ :=
      ∑ j : Fin n, Polynomial.C (v (Fin.natAdd m j)) * Polynomial.X ^ (n - 1 - (j : ℕ)) with hVz
    set U : Polynomial ℂ := Polynomial.map (Int.castRingHom ℂ) Uz with hU
    set V : Polynomial ℂ := Polynomial.map (Int.castRingHom ℂ) Vz with hV
    have hUdeg : U.natDegree ≤ m - 1 := by
      rw [hU, hUz]
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      refine le_trans (Polynomial.natDegree_C_mul_X_pow_le (v (Fin.castAdd n j)) (m - 1 - (j : ℕ))) ?_
      omega
    have hVdeg : V.natDegree ≤ n - 1 := by
      rw [hV, hVz]
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      refine le_trans (Polynomial.natDegree_C_mul_X_pow_le (v (Fin.natAdd m j)) (n - 1 - (j : ℕ))) ?_
      omega
    have hUcoeff : ∀ j : Fin m, U.coeff (m - 1 - (j : ℕ)) = ((v (Fin.castAdd n j) : ℤ) : ℂ) := by
      intro j
      rw [hU, Polynomial.coeff_map, hUz, Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
        rfl
      · intro i _ hij
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [if_neg, mul_zero]
        intro h
        apply hij
        apply Fin.ext
        omega
      · intro h
        exact absurd (Finset.mem_univ j) h
    have hVcoeff : ∀ j : Fin n, V.coeff (n - 1 - (j : ℕ)) = ((v (Fin.natAdd m j) : ℤ) : ℂ) := by
      intro j
      rw [hV, Polynomial.coeff_map, hVz, Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
        rfl
      · intro i _ hij
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [if_neg, mul_zero]
        intro h
        apply hij
        apply Fin.ext
        omega
      · intro h
        exact absurd (Finset.mem_univ j) h
    -- the key polynomial identity, proved over ℤ then mapped to ℂ
    have hUVz : polyOf n a * Uz + polyOf m b * Vz = 0 := by
      apply Polynomial.funext
      intro z
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_zero,
        eval_polyOf, eval_polyOf]
      rw [hUz, hVz, Polynomial.eval_finset_sum, Polynomial.eval_finset_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hrow := (sylvester_row_combination n m a b z v).2.1
      have hzero : (∑ k : Fin (m + n), z ^ (m + n - 1 - (k : ℕ)) * (sylvester n m a b *ᵥ v) k) = 0 := by
        rw [hSv]
        simp
      rw [show (∑ k : Fin (m + n), z ^ (m + n - 1 - (k : ℕ)) * (sylvester n m a b *ᵥ v) k)
          = ∑ k : Fin (m + n), z ^ (m + n - 1 - (k : ℕ)) * ∑ j : Fin (m + n), sylvester n m a b k j * v j from by
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.mulVec, dotProduct]] at hzero
      rw [hzero] at hrow
      exact hrow.symm
    have hUV : F * U + G * V = 0 := by
      rw [hF, hG, hU, hV, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add,
        hUVz, Polynomial.map_zero]
    have hFG : IsCoprime F G := by
      rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
      intro z
      rw [aeval_eval_self, aeval_eval_self]
      by_cases h1 : Polynomial.eval z F = 0
      · right
        have h1z : (Polynomial.aeval z) (polyOf n a) = 0 := by
          have e1 : (Polynomial.aeval z) (Polynomial.map (Int.castRingHom ℂ) (polyOf n a))
              = Polynomial.eval z (Polynomial.map (Int.castRingHom ℂ) (polyOf n a)) :=
            aeval_eval_self z _
          rw [hF] at h1
          rw [← e1] at h1
          rwa [aeval_map_intCast] at h1
        intro h2
        have h2z : (Polynomial.aeval z) (polyOf m b) = 0 := by
          have e2 : (Polynomial.aeval z) (Polynomial.map (Int.castRingHom ℂ) (polyOf m b))
              = Polynomial.eval z (Polynomial.map (Int.castRingHom ℂ) (polyOf m b)) :=
            aeval_eval_self z _
          rw [hG] at h2
          rw [← e2] at h2
          rwa [aeval_map_intCast] at h2
        exact hcon z h1z h2z
      · left
        exact h1
    have hGU : G ∣ U := by
      have h2 : G ∣ F * U := by
        have h4 := hUV
        rw [add_eq_zero_iff_eq_neg] at h4
        rw [h4]
        exact dvd_neg.mpr ⟨V, by ring⟩
      exact hFG.symm.dvd_of_dvd_mul_left h2
    have hFV : F ∣ V := by
      have h2 : F ∣ G * V := by
        have h4 := hUV
        rw [add_comm] at h4
        rw [add_eq_zero_iff_eq_neg] at h4
        rw [h4]
        exact dvd_neg.mpr ⟨U, by ring⟩
      exact hFG.dvd_of_dvd_mul_left h2
    have hzeros : U = 0 ∧ V = 0 := by
      rcases hne with ha | hb
      · have ha' : (a 0 : ℂ) ≠ 0 := by exact_mod_cast ha
        have hFne : F ≠ 0 := by
          intro h
          have h2 : F.coeff n = 0 := by rw [h]; exact Polynomial.coeff_zero n
          rw [hFcoeff] at h2
          exact ha' h2
        have hV0 : V = 0 := by
          rcases Nat.eq_zero_or_pos n with hn0 | hn1
          · subst hn0
            rw [hV, hVz]
            simp
          · have hnF : n ≤ F.natDegree := Polynomial.le_natDegree_of_ne_zero (by
              rw [hF, Polynomial.coeff_map]
              rw [show (polyOf n a).coeff n = a 0 from coeff_polyOf n a 0 (by omega)]
              exact ha')
            exact Polynomial.eq_zero_of_dvd_of_natDegree_lt hFV (by have := hVdeg; omega)
        have h4 : F * U = 0 := by
          have h5 := hUV
          rw [hV0, mul_zero, add_zero] at h5
          exact h5
        rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 hFne
        · exact ⟨h5, hV0⟩
      · have hb' : (b 0 : ℂ) ≠ 0 := by exact_mod_cast hb
        rcases Nat.eq_zero_or_pos m with hm0 | hm1
        · subst hm0
          exfalso
          have hdet : resultant n 0 a b = (b 0) ^ n := (sylvester_example_constant n 0 a b).2.2
          rw [hdet] at hres
          have hb0 : (b 0 : ℤ) = 0 := pow_eq_zero hres
          have hbz : (b 0 : ℂ) = 0 := by rw [hb0]; exact Int.cast_zero
          exact hb' hbz
        · have hmG : m ≤ G.natDegree := Polynomial.le_natDegree_of_ne_zero (by
            rw [hG, Polynomial.coeff_map]
            rw [show (polyOf m b).coeff m = b 0 from coeff_polyOf m b 0 (by omega)]
            exact hb')
          have hU0 : U = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hGU (by have := hUdeg; omega)
          have hGne : G ≠ 0 := by
            intro h
            have h2 : G.coeff m = 0 := by rw [h]; exact Polynomial.coeff_zero m
            rw [hGcoeff] at h2
            exact hb' h2
          have h4 : G * V = 0 := by
            have h5 := hUV
            rw [hU0, mul_zero, zero_add] at h5
            exact h5
          rcases mul_eq_zero.mp h4 with h5 | h5
          · exact absurd h5 hGne
          · exact ⟨hU0, h5⟩
    obtain ⟨hU0, hV0⟩ := hzeros
    apply hv
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have h1 := hUcoeff i
      rw [hU0, Polynomial.coeff_zero] at h1
      exact_mod_cast h1.symm
    · have h1 := hVcoeff i
      rw [hV0, Polynomial.coeff_zero] at h1
      exact_mod_cast h1.symm

/-- On a truncated sequence, `coeffOf` agrees with the sequence itself. -/
private lemma coeffOf_eq_of_truncated (A : ℕ → ℤ) (n k : ℕ) (hA : ∀ j, n < j → A j = 0) :
    coeffOf A n (k : ℤ) = A k := by
  by_cases hk : k ≤ n
  · exact coeffOf_ofNat_of_le A n k hk
  · rw [coeffOf_zero_of_gt A n k (by omega), hA k (by omega)]

/-- Truncating a sum of a sequence that vanishes beyond `t` at `min K t`. -/
private lemma sum_range_min (K t : ℕ) (g : ℕ → ℤ) (hg : ∀ s, t < s → g s = 0) :
    (∑ s ∈ Finset.range (K + 1), g s) = ∑ s ∈ Finset.range (min K t + 1), g s := by
  rcases le_total K t with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact (Finset.sum_subset (by intro x hx; rw [Finset.mem_range] at hx ⊢; omega)
      (fun x _ hx => by rw [Finset.mem_range] at hx; exact hg x (by omega))).symm

/-- The convolution identity behind the block factorization: for `A` truncated at `n`,
`Q` truncated at `m - n`, `d < n`, `i < m + n` and `d ≤ i`, the `(i - d)`-th
coefficient of `A * Q` equals the corresponding sum over the first `m` columns of the
Sylvester matrix. -/
private lemma conv_sum (A : ℕ → ℤ) (n : ℕ) (hA : ∀ k, n < k → A k = 0)
    (Q : ℕ → ℤ) {m : ℕ} (hQ : ∀ k, m - n < k → Q k = 0)
    {d i : ℕ} (hd : d < n) (hm : n ≤ m) (_hi : i < m + n) (hdi : d ≤ i) :
    (∑ s ∈ Finset.range (i - d + 1), A s * Q (i - d - s))
      = ∑ c ∈ Finset.range m,
          coeffOf A n ((i : ℤ) - (c : ℤ)) * (if d ≤ c then Q (c - d) else 0) := by
  have hL : (∑ s ∈ Finset.range (i - d + 1), A s * Q (i - d - s))
      = ∑ s ∈ Finset.range (i - d + 1), A (i - d - s) * Q s := by
    conv_lhs => rw [← Finset.sum_range_reflect (fun j => A j * Q (i - d - j)) (i - d + 1)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_range] at hs
    rw [show i - d + 1 - 1 = i - d by omega]
    exact congrArg (fun x => A (i - d - s) * Q x) (by omega : i - d - (i - d - s) = s)
  have hLmin : (∑ s ∈ Finset.range (i - d + 1), A (i - d - s) * Q s)
      = ∑ s ∈ Finset.range (min (i - d) (m - n) + 1), A (i - d - s) * Q s :=
    sum_range_min (i - d) (m - n) (fun s => A (i - d - s) * Q s)
      (fun s hs => by simp only [hQ s hs, mul_zero])
  have hR : (∑ c ∈ Finset.range m,
        coeffOf A n ((i : ℤ) - (c : ℤ)) * (if d ≤ c then Q (c - d) else 0))
      = ∑ s ∈ Finset.range (m - d), coeffOf A n ((i : ℤ) - ((d + s : ℕ) : ℤ)) * Q s := by
    conv_lhs => rw [show m = d + (m - d) by omega]
    rw [Finset.sum_range_add]
    rw [show (∑ c ∈ Finset.range d,
        coeffOf A n ((i : ℤ) - (c : ℤ)) * (if d ≤ c then Q (c - d) else 0)) = 0 by
      apply Finset.sum_eq_zero
      intro c hc
      rw [Finset.mem_range] at hc
      rw [if_neg (Nat.not_le.mpr hc), mul_zero]]
    rw [zero_add]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_range] at hs
    rw [if_pos (by omega), show d + s - d = s by omega]
  have hRmin : (∑ s ∈ Finset.range (m - d),
        coeffOf A n ((i : ℤ) - ((d + s : ℕ) : ℤ)) * Q s)
      = ∑ s ∈ Finset.range (min (i - d) (m - n) + 1),
          coeffOf A n ((i : ℤ) - ((d + s : ℕ) : ℤ)) * Q s := by
    have hsubset : Finset.range (min (i - d) (m - n) + 1) ⊆ Finset.range (m - d) := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      have h1 : min (i - d) (m - n) ≤ m - n := min_le_right _ _
      omega
    rw [← Finset.sum_subset hsubset (fun x hx hx' => by
      rw [Finset.mem_range] at hx
      rw [Finset.mem_range] at hx'
      by_cases hxm : x ≤ m - n
      · have hix : i - d < x := by
          by_contra hcontra
          rw [not_lt] at hcontra
          exact hx' (Nat.lt_succ_of_le (Nat.le_min.mpr ⟨hcontra, hxm⟩))
        have hneg : ((i : ℤ) - ((d + x : ℕ) : ℤ)) < 0 := by
          have h1 : i < d + x := by omega
          have hc2 : (i : ℤ) < ((d + x : ℕ) : ℤ) := by exact_mod_cast h1
          omega
        rw [coeffOf_zero_of_lt A n _ hneg, zero_mul]
      · rw [hQ x (by omega), mul_zero])]
  rw [hL, hLmin, hR, hRmin]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_range, Nat.lt_succ_iff] at hs
  have hds : d + s ≤ i := by
    have h1 : s ≤ i - d := le_trans hs (min_le_left _ _)
    omega
  have h2 : i - d - s = i - (d + s) := by omega
  have hcast : ((i : ℤ) - ((d + s : ℕ) : ℤ)) = ((i - d - s : ℕ) : ℤ) := by
    rw [h2]
    push_cast [hds]
    ring
  rw [hcast, coeffOf_eq_of_truncated A n (i - d - s) hA]

/-- The block factor `E` used in item 15: `[[1, Q], [0, 1]]` with
`Q c d = q (c - d)` for `d ≤ c` and `0` otherwise, reindexed to `Fin (m + n)`. -/
private noncomputable def blockFactor (m n : ℕ) (q : ℕ → ℤ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℤ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ)
      (fun c d => if (d : ℕ) ≤ (c : ℕ) then q ((c : ℕ) - (d : ℕ)) else 0) 0
      (1 : Matrix (Fin n) (Fin n) ℤ))

private lemma blockFactor_apply_left_left (m n : ℕ) (q : ℕ → ℤ) (c : Fin m) (d : Fin m) :
    blockFactor m n q (Fin.castAdd n c) (Fin.castAdd n d) = if c = d then 1 else 0 := by
  simp only [blockFactor, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]

private lemma blockFactor_apply_left_right (m n : ℕ) (q : ℕ → ℤ) (c : Fin m) (d : Fin n) :
    blockFactor m n q (Fin.castAdd n c) (Fin.natAdd m d)
      = if (d : ℕ) ≤ (c : ℕ) then q ((c : ℕ) - (d : ℕ)) else 0 := by
  simp only [blockFactor, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₁₂]

private lemma blockFactor_apply_right_left (m n : ℕ) (q : ℕ → ℤ) (c : Fin n) (d : Fin m) :
    blockFactor m n q (Fin.natAdd m c) (Fin.castAdd n d) = 0 := by
  simp only [blockFactor, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
    Matrix.fromBlocks_apply₂₁, zero_apply]

private lemma blockFactor_apply_right_right (m n : ℕ) (q : ℕ → ℤ) (c : Fin n) (d : Fin n) :
    blockFactor m n q (Fin.natAdd m c) (Fin.natAdd m d) = if c = d then 1 else 0 := by
  simp only [blockFactor, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

private lemma blockFactor_det (m n : ℕ) (q : ℕ → ℤ) : (blockFactor m n q).det = 1 := by
  rw [blockFactor, Matrix.det_reindex_self]
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]

/-- The Sylvester matrix of `(a, b₀ + a * q)` is the Sylvester matrix of `(a, b₀)`
times the block factor, when `a` is truncated at `n` and `q` at `m - n`. -/
private lemma sylvester_mul_blockFactor (n m : ℕ) (hnm : n ≤ m) (a b q : ℕ → ℤ)
    (ha : ∀ k, n < k → a k = 0) (hq : ∀ k, m - n < k → q k = 0) :
    sylvester n m a (fun k => b k + ∑ i ∈ Finset.range (k + 1), a i * q (k - i))
      = sylvester n m a b * blockFactor m n q := by
  ext i j
  rw [Matrix.mul_apply, sylvester]
  rw [← Fintype.sum_equiv finSumFinEquiv (fun x => sylvester n m a b i (finSumFinEquiv x) *
    blockFactor m n q (finSumFinEquiv x) j) _ (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  refine Fin.addCases (motive := fun (j : Fin (m + n)) =>
    (if (j : ℕ) < m then coeffOf a n ((i : ℕ) - (j : ℕ))
      else coeffOf (fun k => b k + ∑ i ∈ Finset.range (k + 1), a i * q (k - i)) m
        ((i : ℕ) - ((j : ℕ) - m))) =
    (∑ c : Fin m, sylvester n m a b i (Fin.castAdd n c) * blockFactor m n q (Fin.castAdd n c) j) +
    (∑ c : Fin n, sylvester n m a b i (Fin.natAdd m c) * blockFactor m n q (Fin.natAdd m c) j))
    (fun j => ?_) (fun j => ?_) j
  · -- `j` in the `a` block
    simp only [Fin.coe_castAdd]
    rw [if_pos j.isLt]
    rw [show (∑ c : Fin m, sylvester n m a b i (Fin.castAdd n c) *
        blockFactor m n q (Fin.castAdd n c) (Fin.castAdd n j)) = sylvester n m a b i (Fin.castAdd n j) by
      rw [Finset.sum_eq_single j]
      · rw [blockFactor_apply_left_left, if_pos rfl, mul_one]
      · intro c _ hc
        rw [blockFactor_apply_left_left]
        split_ifs with h
        · exact absurd (by simpa using h) hc
        · rw [mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem]
    have hz : (∑ c : Fin n, sylvester n m a b i (Fin.natAdd m c) *
        blockFactor m n q (Fin.natAdd m c) (Fin.castAdd n j)) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      rw [blockFactor_apply_right_left, mul_zero]
    rw [hz, add_zero, sylvester, if_pos (by exact j.isLt), Fin.coe_castAdd]
  · -- `j` in the `b` block
    set d : ℕ := (j : ℕ) with hd
    have hdlt : d < n := j.isLt
    have hif : ¬ ((Fin.natAdd m j : Fin (m + n)) : ℕ) < m := by
      rw [Fin.coe_natAdd]
      omega
    simp only [hif, if_false]
    have hright : (∑ c : Fin n, sylvester n m a b i (Fin.natAdd m c) *
        blockFactor m n q (Fin.natAdd m c) (Fin.natAdd m j)) = coeffOf b m ((i : ℤ) - (d : ℤ)) := by
      rw [Finset.sum_eq_single j]
      · rw [blockFactor_apply_right_right, if_pos rfl, mul_one]
        rw [sylvester, if_neg (by rw [Fin.coe_natAdd]; omega : ¬ ((Fin.natAdd m j : Fin (m + n)) : ℕ) < m)]
        have hv : ((Fin.natAdd m j : Fin (m + n)) : ℤ) = (m : ℤ) + (j : ℤ) := by
          rw [Fin.coe_natAdd]
          push_cast
          ring
        rw [hv]
        ring
        exact congrArg (fun x : ℕ => coeffOf b m ((i : ℤ) - (x : ℤ))) hd
      · intro c _ hc
        rw [blockFactor_apply_right_right]
        split_ifs with h
        · exact absurd h hc
        · rw [mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hleft : (∑ c : Fin m, sylvester n m a b i (Fin.castAdd n c) *
        blockFactor m n q (Fin.castAdd n c) (Fin.natAdd m j)) =
        ∑ c : Fin m, coeffOf a n ((i : ℤ) - (c : ℤ)) *
          (if d ≤ (c : ℕ) then q ((c : ℕ) - d) else 0) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [sylvester, if_pos (by exact c.isLt)]
      rw [blockFactor_apply_left_right]
      rw [Fin.coe_castAdd]
    have harg : ((i : ℤ) - (((Fin.natAdd m j : Fin (m + n)) : ℤ) - m)) = ((i : ℤ) - (d : ℤ)) := by
      rw [show ((Fin.natAdd m j : Fin (m + n)) : ℤ) = (m : ℤ) + (j : ℤ) by
        rw [Fin.coe_natAdd]; push_cast; ring]
      rw [hd]
      ring
    rw [harg, hright, hleft]
    rw [show (∑ c : Fin m, coeffOf a n ((i : ℤ) - (c : ℤ)) *
        (if d ≤ (c : ℕ) then q ((c : ℕ) - d) else 0))
      = ∑ c ∈ Finset.range m, coeffOf a n ((i : ℤ) - (c : ℤ)) * (if d ≤ c then q (c - d) else 0)
      from (Finset.sum_fin_eq_sum_range (fun x => coeffOf a n ((i : ℤ) - (x : ℤ)) *
        (if d ≤ x then q (x - d) else 0))).trans (Finset.sum_congr rfl (fun x hx => by
          rw [dif_pos (Finset.mem_range.mp hx)]))]
    rw [show (∑ c ∈ Finset.range m, coeffOf a n ((i : ℤ) - (c : ℤ)) * (if d ≤ c then q (c - d) else 0))
        = ∑ c : Fin m, coeffOf a n ((i : ℤ) - (c : ℤ)) * (if d ≤ (c : ℕ) then q ((c : ℕ) - d) else 0)
        from ((Finset.sum_fin_eq_sum_range (fun x => coeffOf a n ((i : ℤ) - (x : ℤ)) *
          (if d ≤ x then q (x - d) else 0))).trans (Finset.sum_congr rfl (fun x hx => by
            rw [dif_pos (Finset.mem_range.mp hx)]))).symm]
    rw [show (∑ c : Fin m, coeffOf a n ((i : ℤ) - (c : ℤ)) * (if d ≤ (c : ℕ) then q ((c : ℕ) - d) else 0))
        = ∑ c : Fin m, coeffOf a n (↑↑i - ↑↑c) * (if d ≤ (c : ℕ) then q ((c : ℕ) - d) else 0) from rfl]
    ring
    rcases lt_or_ge (i : ℕ) d with hid | hid
    · -- `i < d`: everything vanishes
      have h1 : coeffOf (fun k => b k + ∑ i ∈ Finset.range (1 + k), a i * q (k - i)) m
          ((i : ℤ) - (d : ℤ)) = 0 := by
        apply coeffOf_zero_of_lt
        have : (i : ℤ) < (d : ℤ) := by exact_mod_cast hid
        omega
      have h2 : coeffOf b m ((i : ℤ) - (d : ℤ)) = 0 := by
        apply coeffOf_zero_of_lt
        omega
      have h3 : (∑ c : Fin m, coeffOf a n ((i : ℤ) - (c : ℤ)) *
          (if d ≤ (c : ℕ) then q ((c : ℕ) - d) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        have hc : (c : ℕ) < m := c.isLt
        by_cases hdc : d ≤ (c : ℕ)
        · rw [if_pos hdc]
          have hcoe : coeffOf a n ((i : ℤ) - (c : ℤ)) = 0 := by
            apply coeffOf_zero_of_lt
            omega
          rw [hcoe, zero_mul]
        · rw [if_neg hdc, mul_zero]
      rw [h1, h2, h3]
      ring
    · have hcast : ((i : ℤ) - (d : ℤ)) = ((i - d : ℕ) : ℤ) := by
        have h : ((i : ℤ) - (d : ℤ)) = ((↑i : ℤ) - ↑d) := by ring
        rw [h, Nat.cast_sub hid]
      by_cases hle : i - d ≤ m
      · -- the interesting case
        have hfcast : (fun k => b k + ∑ i ∈ Finset.range (k + 1), a i * q (k - i)) (i - d)
            = b (i - d) + ∑ s ∈ Finset.range (i - d + 1), a s * q (i - d - s) := rfl
        have hp2 : coeffOf (fun k => b k + ∑ i ∈ Finset.range (1 + k), a i * q (k - i)) m
            ((i : ℤ) - (d : ℤ))
            = b (i - d) + ∑ s ∈ Finset.range (i - d + 1), a s * q (i - d - s) := by
          rw [show ((i : ℤ) - (d : ℤ)) = (↑(↑i - d) : ℤ) from hcast]
          rw [coeffOf_ofNat_of_le _ m _ hle]
          rw [show (∑ i_1 ∈ Finset.range (1 + (↑i - d)), a i_1 * q (↑i - d - i_1))
              = ∑ s ∈ Finset.range (↑i - d + 1), a s * q (↑i - d - s) from
            Finset.sum_congr (by rw [Nat.add_comm]) (fun _ _ => rfl)]
        rw [hp2]
        have hb : coeffOf b m ((i : ℤ) - (d : ℤ)) = b (i - d) := by
          rw [show ((i : ℤ) - (d : ℤ)) = (↑(↑i - d) : ℤ) from hcast]
          exact coeffOf_ofNat_of_le b m _ hle
        have hconv := conv_sum a n ha q hq hdlt hnm (i := i) i.isLt (d := d) hid
        rw [hconv]
        rw [show (∑ c ∈ Finset.range m, coeffOf a n (↑↑i - ↑c) * if d ≤ c then q (c - d) else 0)
            = (∑ c : Fin m, coeffOf a n (↑↑i - ↑↑c) * if d ≤ ↑c then q (↑c - d) else 0) from
          ((Finset.sum_fin_eq_sum_range (fun x => coeffOf a n ((i : ℤ) - (x : ℤ)) *
            (if d ≤ x then q (x - d) else 0))).trans (Finset.sum_congr rfl (fun x hx => by
              rw [dif_pos (Finset.mem_range.mp hx)]))).symm]
        rw [hb]
        ring
      · -- beyond the `b` block
        have hp : coeffOf (fun k => b k + ∑ i ∈ Finset.range (1 + k), a i * q (k - i)) m
            ((i : ℤ) - (d : ℤ)) = 0 := by
          apply coeffOf_zero_of_gt
          rw [hcast]
          exact_mod_cast Nat.lt_of_not_le hle
        have hb : coeffOf b m ((i : ℤ) - (d : ℤ)) = 0 := by
          apply coeffOf_zero_of_gt
          rw [hcast]
          exact_mod_cast Nat.lt_of_not_le hle
        have hsum : (∑ c : Fin m, coeffOf a n ((i : ℤ) - (c : ℤ)) *
            (if d ≤ (c : ℕ) then q ((c : ℕ) - d) else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          by_cases hcoe : coeffOf a n ((i : ℤ) - (c : ℤ)) = 0
          · rw [hcoe, zero_mul]
          · have hx2 : (i : ℤ) - (c : ℤ) ≤ (n : ℤ) := by
              rw [coeffOf] at hcoe
              split_ifs at hcoe with h
              · exact h.2
              · exact absurd rfl hcoe
            by_cases hdc : d ≤ (c : ℕ)
            · rw [if_pos hdc]
              have hq0 : q ((c : ℕ) - d) = 0 := by
                apply hq
                have hltz : ((m - n : ℕ) : ℤ) < (((c : ℕ) - d : ℕ) : ℤ) := by
                  rw [Nat.cast_sub hdc, Nat.cast_sub hnm]
                  have : (m : ℤ) < (i : ℤ) - (d : ℤ) := by
                    rw [hcast]
                    exact_mod_cast Nat.lt_of_not_le hle
                  have hx2' : (i : ℤ) - (c : ℤ) ≤ (n : ℤ) := hx2
                  omega
                exact_mod_cast hltz
              rw [hq0, mul_zero]
            · rw [if_neg hdc, mul_zero]
        rw [hp, hb, hsum, add_zero]

/-- 15. Theorem: for `m ≥ n` and `p(x) = g(x) + f(x)q(x)`:
`det(S(f,p;n,m)) = det(S(f,g;n,m))` and `det(S(p,f;m,n)) = det(S(g,f;n,m))`.
The truncation hypotheses `ha` (`a_k = 0` for `k > n`) and `hq` (`q_k = 0` for
`k > m - n`) are the book's standing coefficient conventions: `a` represents a
polynomial of degree at most `n` and `q` is given by `q(x) = ∑_{k=0}^{m-n} q_k x^{m-n-k}`
with `q_k = 0` outside `0 ≤ k ≤ m - n`. -/
theorem resultant_invariant (n m : ℕ) (hnm : n ≤ m) (a b : ℕ → ℤ) (q : ℕ → ℤ)
    (ha : ∀ k, n < k → a k = 0) (hq : ∀ k, m - n < k → q k = 0) :
    resultant n m a (fun k => b k + ∑ i ∈ Finset.range (k + 1), a i * q (k - i))
      = resultant n m a b ∧
    resultant m n (fun k => b k + ∑ i ∈ Finset.range (k + 1), a i * q (k - i)) a
      = resultant m n b a := by
  have h1 : resultant n m a (fun k => b k + ∑ i ∈ Finset.range (k + 1), a i * q (k - i))
      = resultant n m a b := by
    rw [resultant, resultant, sylvester_mul_blockFactor n m hnm a b q ha hq]
    rw [Matrix.det_mul, blockFactor_det, mul_one]
  refine ⟨h1, ?_⟩
  rw [(resultant_swap n m a (fun k => b k + ∑ i ∈ Finset.range (k + 1), a i * q (k - i))).2]
  rw [(resultant_swap n m a b).2, h1]

/-- Shifting the coefficient sequence by one and increasing the degree by one
leaves `coeffOf` unchanged. -/
private theorem coeffOf_shift_pad (h : ℕ → ℤ) (M : ℕ) (z : ℤ) :
    coeffOf (fun k => if k = 0 then 0 else h (k - 1)) (M + 1) (z + 1) = coeffOf h M z := by
  rw [coeffOf, coeffOf]
  by_cases hz : 0 ≤ z
  · have htoNat : (z + 1).toNat = z.toNat + 1 := by
      have hh := Int.toNat_add hz (show (0 : ℤ) ≤ 1 by norm_num)
      rw [hh]
      rfl
    rw [htoNat]
    have h0' : (z.toNat + 1 : ℕ) ≠ 0 := by omega
    rw [if_neg h0']
    rw [show z.toNat + 1 - 1 = z.toNat from by omega]
    by_cases hzM : z.toNat ≤ M
    · have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
      rw [if_pos (by omega : 0 ≤ z + 1 ∧ z + 1 ≤ ((M + 1 : ℕ) : ℤ)),
        if_pos (by omega : 0 ≤ z ∧ z ≤ (M : ℤ))]
    · have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
      rw [if_neg (by omega : ¬ (0 ≤ z + 1 ∧ z + 1 ≤ ((M + 1 : ℕ) : ℤ))),
        if_neg (by omega : ¬ (0 ≤ z ∧ z ≤ (M : ℤ)))]
  · have hzneg : z < 0 := by omega
    have hcond2 : ¬ (0 ≤ z ∧ z ≤ (M : ℤ)) := by
      intro h
      exact absurd h.1 hz
    rw [if_neg hcond2]
    have h0 : (z + 1).toNat = 0 := by omega
    rw [h0]
    by_cases hpos : 0 ≤ z + 1
    · have hz1 : z + 1 = 0 := le_antisymm (by omega) hpos
      rw [if_pos (by omega : 0 ≤ z + 1 ∧ z + 1 ≤ ((M + 1 : ℕ) : ℤ))]
      rfl
    · rw [if_neg (by omega : ¬ (0 ≤ z + 1 ∧ z + 1 ≤ ((M + 1 : ℕ) : ℤ)))]

/-- Row `0` of the padded matrix is `a₀` at column `0` and `0` elsewhere. -/
private theorem sylvester_row_zero_pad (n M : ℕ) (a h : ℕ → ℤ) : ∀ j : Fin (M + 1 + n),
    sylvester n (M + 1) a (fun k => if k = 0 then 0 else h (k - 1)) 0 j
      = if j = 0 then a 0 else 0 := by
  intro j
  by_cases h0 : j = 0
  · subst h0
    rw [if_pos rfl]
    simp [sylvester, coeffOf]
  · rw [if_neg h0]
    rw [sylvester]
    norm_num
    by_cases hj : (j : ℕ) < M + 1
    · rw [if_pos hj]
      rw [coeffOf]
      rw [if_neg (by
        intro hcon
        have h1 : 0 < (j : ℕ) := Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv))
        have h2 : (0 : ℤ) < (j : ℤ) := by exact_mod_cast h1
        omega)]
    · rw [if_neg hj]
      have hge : (M : ℕ) + 1 ≤ (j : ℕ) := by omega
      by_cases hje : (j : ℕ) = M + 1
      · rw [show (↑M + 1 : ℤ) - (j : ℤ) = 0 by rw [hje]; push_cast; ring]
        simp [coeffOf]
      · rw [show (↑M + 1 : ℤ) - (j : ℤ) = -(((j : ℕ) : ℤ) - ((M : ℕ) + 1 : ℕ)) by push_cast; ring]
        rw [coeffOf]
        rw [if_neg (by
          intro hcon
          have h1 : (((M : ℕ) + 1 : ℕ) : ℤ) < ((j : ℕ) : ℤ) := by
            have h2 : M + 1 < (j : ℕ) := by omega
            exact_mod_cast h2
          omega)]

/-- Deleting row `0` and column `0` of `S(f, xh; n, M+1)` gives `S(f, h; n, M)`. -/
private theorem sylvester_minor_zero_pad (n M : ℕ) (a h : ℕ → ℤ) :
    (sylvester n (M + 1) a (fun k => if k = 0 then 0 else h (k - 1))).submatrix
        (fun i => Fin.cast (by omega : M + n + 1 = M + 1 + n) (Fin.succAbove (0 : Fin (M + n + 1)) i))
        (fun i => Fin.cast (by omega : M + n + 1 = M + 1 + n) (Fin.succAbove (0 : Fin (M + n + 1)) i))
      = sylvester n M a h := by
  have hcomp : ∀ i : Fin (M + n), (Fin.cast (by omega : M + n + 1 = M + 1 + n)
      (Fin.succAbove (0 : Fin (M + n + 1)) i) : Fin (M + 1 + n))
      = finCongr (by omega : M + n + 1 = M + 1 + n) (Fin.succ i) := by
    intro i
    rw [Fin.succAbove_zero_apply]
    rfl
  ext i j
  rw [Matrix.submatrix_apply, hcomp i, hcomp j, sylvester, sylvester]
  have hiv : ((finCongr (by omega : M + n + 1 = M + 1 + n) (Fin.succ i) : Fin (M + 1 + n)) : ℕ)
      = (i : ℕ) + 1 := by rw [finCongr_apply_coe, Fin.val_succ]
  have hjv : ((finCongr (by omega : M + n + 1 = M + 1 + n) (Fin.succ j) : Fin (M + 1 + n)) : ℕ)
      = (j : ℕ) + 1 := by rw [finCongr_apply_coe, Fin.val_succ]
  have hiz : ((finCongr (by omega : M + n + 1 = M + 1 + n) (Fin.succ i) : Fin (M + 1 + n)) : ℤ)
      = (i : ℤ) + 1 := by exact_mod_cast hiv
  have hjz : ((finCongr (by omega : M + n + 1 = M + 1 + n) (Fin.succ j) : Fin (M + 1 + n)) : ℤ)
      = (j : ℤ) + 1 := by exact_mod_cast hjv
  rw [hiz, hjz]
  rw [hjv]
  by_cases hj : (j : ℕ) < M
  · rw [if_pos (by omega : (j : ℕ) + 1 < M + 1), if_pos hj]
    congr 1
    ring
  · rw [if_neg (by omega : ¬ (j : ℕ) + 1 < M + 1), if_neg hj]
    have hz : ((i : ℤ) + 1) - (((j : ℤ) + 1) - ((M + 1 : ℕ) : ℤ))
        = ((i : ℤ) - ((j : ℤ) - (M : ℤ))) + 1 := by
      push_cast
      ring
    rw [hz]
    rw [coeffOf_shift_pad]

/-- Determinant form of the padding identity. -/
private theorem det_pad (n M : ℕ) (a h : ℕ → ℤ) :
    (sylvester n (M + 1) a (fun k => if k = 0 then 0 else h (k - 1))).det
      = a 0 * (sylvester n M a h).det := by
  set g : ℕ → ℤ := fun k => if k = 0 then 0 else h (k - 1) with hg
  set e : Fin (M + n + 1) ≃ Fin (M + 1 + n) := finCongr (by omega) with hedef
  have he0 : e 0 = 0 := by
    apply Fin.ext
    rw [show (e 0 : Fin (M + 1 + n)) = finCongr (by omega) (0 : Fin (M + n + 1)) from rfl]
    rw [finCongr_apply_coe]
    rfl
  have heinj : Function.Injective e := e.injective
  have hrow : ∀ j : Fin (M + n + 1),
      (sylvester n (M + 1) a g).submatrix e e 0 j = if j = 0 then a 0 else 0 := by
    intro j
    rw [Matrix.submatrix_apply]
    show sylvester n (M + 1) a (fun k => if k = 0 then 0 else h (k - 1)) 0 (e j)
      = if j = 0 then a 0 else 0
    rw [sylvester_row_zero_pad n M a h (e j)]
    by_cases hj : e j = 0
    · rw [if_pos hj]
      have hje : j = 0 := heinj (by rw [hj, he0])
      rw [hje]
      rw [if_pos rfl]
    · rw [if_neg hj]
      rw [if_neg (fun hh => hj (by rw [hh, he0]))]

  rw [← Matrix.det_submatrix_equiv_self e (sylvester n (M + 1) a g)]
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (M + n + 1))]
  · rw [hrow 0, if_pos rfl]
    rw [show ((-1 : ℤ) ^ ((0 : Fin (M + n + 1)) : ℕ)) = 1 from by simp]
    rw [one_mul]
    have hmin : ((sylvester n (M + 1) a g).submatrix e e).submatrix Fin.succ
        (Fin.succAbove 0) = sylvester n M a h := by
      rw [Matrix.submatrix_submatrix]
      rw [show g = fun k => if k = 0 then 0 else h (k - 1) from hg]
      have h1 : (⇑e ∘ Fin.succ) = (fun i => finCongr (by omega : M + n + 1 = M + 1 + n) (Fin.succ i)) := rfl
      have h2 : (⇑e ∘ Fin.succAbove 0)
          = (fun i => Fin.cast (by omega : M + n + 1 = M + 1 + n) (Fin.succAbove (0 : Fin (M + n + 1)) i)) := rfl
      rw [h1, h2]
      exact sylvester_minor_zero_pad n M a h
    rw [hmin]
  · intro j _ hj
    rw [hrow j, if_neg hj]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Padding `h` by one more zero coefficient multiplies the Sylvester determinant
by `a₀`: `det S(f, xh; n, M+1) = a₀ det S(f, h; n, M)`. -/
private theorem resultant_pad_one (n M : ℕ) (a h : ℕ → ℤ) :
    resultant n (M + 1) a (fun k => if k = 0 then 0 else h (k - 1))
      = a 0 * resultant n M a h := by
  rw [resultant, resultant]
  exact det_pad n M a h


/-- Iterating `resultant_pad_one`: padding by `d` zero coefficients multiplies by `a₀^d`. -/
private theorem resultant_pad (n M : ℕ) (a h : ℕ → ℤ) :
    ∀ d : ℕ, resultant n (M + d) a (fun k => if k < d then 0 else h (k - d))
      = a 0 ^ d * resultant n M a h
  | 0 => by
    rw [pow_zero, one_mul]
    congr 1
  | d + 1 => by
    have hstep : (fun k => if k < d + 1 then 0 else h (k - (d + 1)))
        = fun k => if k = 0 then 0 else if k - 1 < d then 0 else h (k - 1 - d) := by
      funext k
      by_cases hk : k = 0
      · subst hk
        rw [if_pos (by omega : (0 : ℕ) < d + 1), if_pos rfl]
      · rw [if_neg hk]
        by_cases hlt : k < d + 1
        · rw [if_pos hlt]
          rw [if_pos (by omega : k - 1 < d)]
        · rw [if_neg hlt]
          rw [if_neg (by omega : ¬ k - 1 < d)]
          rw [show k - 1 - d = k - (d + 1) from by omega]
    rw [hstep]
    have hrec : resultant n (M + d + 1) a
          (fun k => if k = 0 then 0 else if k - 1 < d then 0 else h (k - 1 - d))
        = a 0 * resultant n (M + d) a (fun k => if k < d then 0 else h (k - d)) := by
      have h1 := resultant_pad_one n (M + d) a (fun k => if k < d then 0 else h (k - d))
      rw [show M + d + 1 = (M + d) + 1 from by omega] at h1
      rw [h1]
    rw [show M + (d + 1) = M + d + 1 from by omega]
    rw [show resultant n (M + d + 1) a
          (fun k => if k = 0 then 0 else if k - 1 < d then 0 else h (k - 1 - d))
        = a 0 * resultant n (M + d) a (fun k => if k < d then 0 else h (k - d)) from hrec]
    rw [resultant_pad n M a h d]
    ring

/-- Padded form of item 16: shifting the index set of `g` by `d`,
`G` at formal degree `m+d` with `c_k = b_{k-d}` (the same polynomial `g`, as TeX notes), gives
`det(S(f,G;n,m+d)) = a₀^d det(S(f,g;n,m))`. No truncation hypothesis on `b` is
needed, in contrast to the `0 :: b` form. -/
theorem sylvester_shift_index_pad (n m d : ℕ) (a b : ℕ → ℤ) :
    resultant n (m + d) a (fun k => if k < d then 0 else b (k - d))
      = a 0 ^ d * resultant n m a b :=
  resultant_pad n m a b d

/-- 17. Example: with `F`, `G` indexed in reverse (`c_ℓ = a_{n-ℓ}`, `d_ℓ = b_{m-ℓ}`),
the Sylvester determinant only changes by `(-1)^{mn}`.

The reversal acts on both indices: with `N = m + n`,
`S(n,m,c,d) i j = S(n,m,a,b) (Fin.rev i) (((finRotate N)^m * Fin.rev) j)`. The two
permutations contribute `sign (rev) * sign (rot^m * rev) = sign (rot^m)` since
`rev * rev = 1`, and `sign (rot^m) = (-1)^{m (N - m)} = (-1)^{mn}`. -/
theorem sylvester_reverse_index (n m : ℕ) (a b : ℕ → ℤ) :
    resultant n m (fun k => a (n - k)) (fun k => b (m - k))
      = (-1) ^ (m * n) * resultant n m a b := by
  have hcoeff : ∀ (a : ℕ → ℤ) (n : ℕ) (k : ℤ),
      coeffOf (fun k => a (n - k)) n k = coeffOf a n ((n : ℤ) - k) := by
    intro a n k
    rw [coeffOf, coeffOf]
    by_cases h : 0 ≤ k ∧ k ≤ (n : ℤ)
    · rw [if_pos h, if_pos (by omega)]
      congr 1
      have h1 := Int.toNat_sub_of_le (a := (n : ℤ)) (b := k) h.2
      have h2 := Int.toNat_of_nonneg h.1
      omega
    · rw [if_neg h, if_neg]
      omega
  have hsign : ∀ N m : ℕ, (↑(Equiv.Perm.sign (Fin.revPerm (n := N))) : ℤ) *
      (↑(Equiv.Perm.sign ((finRotate N) ^ m * Fin.revPerm)) : ℤ)
      = (↑(Equiv.Perm.sign ((finRotate N) ^ m)) : ℤ) := by
    intro N m
    rw [← Units.val_mul]
    rw [show Equiv.Perm.sign (Fin.revPerm (n := N)) *
        (Equiv.Perm.sign ((finRotate N) ^ m * Fin.revPerm))
        = Equiv.Perm.sign ((finRotate N) ^ m) from by
      rw [Equiv.Perm.sign_mul]
      rw [mul_comm (Equiv.Perm.sign ((finRotate N) ^ m)) (Equiv.Perm.sign Fin.revPerm)]
      rw [← mul_assoc, Int.units_mul_self, one_mul]]
  have hentry : ∀ i j : Fin (m + n),
      sylvester n m (fun k => a (n - k)) (fun k => b (m - k)) i j
        = sylvester n m a b (Fin.revPerm i)
            ((((finRotate (m + n)) ^ m * Fin.revPerm : Equiv.Perm (Fin (m + n)))) j) := by
    intro i j
    rw [sylvester, sylvester, hcoeff, hcoeff, Equiv.Perm.mul_apply]
    simp only [Fin.revPerm_apply]
    have hi : ((Fin.rev i : Fin (m + n)) : ℤ) = ((m + n : ℕ) : ℤ) - 1 - (i : ℤ) := by
      rw [Fin.val_rev]; omega
    have hjnat : (((finRotate (m + n)) ^ m) (Fin.rev j) : ℕ)
        = ((m + n - 1 - (j : ℕ)) + m) % (m + n) := by
      rw [finRotate_pow_val, Fin.val_rev]; congr 1; omega
    rw [hi, hjnat]
    by_cases h : (j : ℕ) < m
    · rw [if_pos h]
      have hmod : ((m + n - 1 - (j : ℕ)) + m) % (m + n) = m - 1 - (j : ℕ) := by
        rw [show (m + n - 1 - (j : ℕ)) + m = (m - 1 - (j : ℕ)) + (m + n) from by omega,
          Nat.add_mod_right,
          Nat.mod_eq_of_lt (by have := Nat.sub_le (m - 1) (j : ℕ); omega)]
      have hj' : ((m + n - 1 - (j : ℕ)) + m) % (m + n) < m := by
        rw [hmod]; omega
      rw [if_pos hj', hmod]
      congr 1
      push_cast
      omega
    · rw [if_neg h]
      have hmod : ((m + n - 1 - (j : ℕ)) + m) % (m + n) = m + n - 1 - (j : ℕ) + m := by
        rw [Nat.mod_eq_of_lt]; omega
      have hj' : ¬ ((m + n - 1 - (j : ℕ)) + m) % (m + n) < m := by
        rw [hmod]; omega
      rw [if_neg hj', hmod]
      congr 1
      push_cast
      omega
  rw [resultant, resultant]
  have hsub : sylvester n m (fun k => a (n - k)) (fun k => b (m - k))
      = (sylvester n m a b).submatrix Fin.revPerm
          (((finRotate (m + n)) ^ m * Fin.revPerm : Equiv.Perm (Fin (m + n)))) := by
    ext i j
    rw [Matrix.submatrix_apply]
    exact hentry i j
  rw [hsub]
  rw [show (sylvester n m a b).submatrix Fin.revPerm
        (((finRotate (m + n)) ^ m * Fin.revPerm : Equiv.Perm (Fin (m + n))))
      = ((sylvester n m a b).submatrix id
          (((finRotate (m + n)) ^ m * Fin.revPerm : Equiv.Perm (Fin (m + n))))).submatrix
          Fin.revPerm id from rfl]
  rw [Matrix.det_permute, Matrix.det_permute']
  simp only [Int.cast_id]
  rw [← mul_assoc, hsign]
  have hval : (↑(Equiv.Perm.sign ((finRotate (m + n)) ^ m)) : ℤ) = (-1 : ℤ) ^ (m * n) := by
    have h1 : Equiv.Perm.sign ((finRotate (m + n)) ^ m) = (-1 : ℤˣ) ^ (m * n) := by
      have := sign_finRotate_pow (m + n) m (by omega)
      rwa [show m + n - m = n from by omega] at this
    rw [h1, Units.val_pow_eq_pow_val]
    rfl
  rw [hval]
/-- Appending a trailing zero coefficient to `h` (of degree at most `M`) multiplies
the Sylvester determinant by `(-1)^n a_n`:
`det S(f, h; n, M+1) = (-1)^n a_n det S(f, h; n, M)`. -/
private theorem resultant_endpad_one (n M : ℕ) (a h : ℕ → ℤ)
    (hb : ∀ k, M < k → h k = 0) :
    resultant n (M + 1) a h = (-1) ^ n * a n * resultant n M a h := by
  have hrev : (fun k => h (M + 1 - k)) = fun k => if k = 0 then 0 else h (M - (k - 1)) := by
    funext k
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, Nat.sub_zero]
      exact hb (M + 1) (by omega)
    · rw [if_neg hk]
      congr 1
      omega
  have h1 := sylvester_reverse_index n (M + 1) a h
  rw [hrev] at h1
  have h2 := resultant_pad_one n M (fun k => a (n - k)) (fun k => h (M - k))
  have h3 := sylvester_reverse_index n M a h
  have hsign : (-1 : ℤ) ^ ((M + 1) * n) * (-1) ^ (M * n) = (-1) ^ n := by
    rw [← pow_add]
    have h2k : (M + 1) * n + M * n = n + 2 * (M * n) := by ring
    rw [h2k, pow_add, show (-1 : ℤ) ^ (2 * (M * n)) = 1 from by
      rw [show 2 * (M * n) = 2 * (M * n) from rfl, pow_mul]
      norm_num]
    ring
  have hunit : (-1 : ℤ) ^ ((M + 1) * n) * (-1) ^ ((M + 1) * n) = 1 := by
    rw [← pow_add]
    rw [show (M + 1) * n + (M + 1) * n = 2 * ((M + 1) * n) from by ring, pow_mul]
    norm_num
  calc resultant n (M + 1) a h
      = 1 * resultant n (M + 1) a h := (one_mul _).symm
    _ = ((-1 : ℤ) ^ ((M + 1) * n) * (-1) ^ ((M + 1) * n)) * resultant n (M + 1) a h := by rw [hunit]
    _ = (-1 : ℤ) ^ ((M + 1) * n) * ((-1) ^ ((M + 1) * n) * resultant n (M + 1) a h) := by ring
    _ = (-1 : ℤ) ^ ((M + 1) * n)
          * resultant n (M + 1) (fun k => a (n - k)) (fun k => if k = 0 then 0 else h (M - (k - 1))) := by rw [← h1]
    _ = (-1 : ℤ) ^ ((M + 1) * n)
          * ((fun k => a (n - k)) 0 * resultant n M (fun k => a (n - k)) (fun k => h (M - k))) := by rw [h2]
    _ = (-1 : ℤ) ^ ((M + 1) * n) * (a n * ((-1) ^ (M * n) * resultant n M a h)) := by
      rw [h3]
      rfl
    _ = (-1) ^ n * a n * resultant n M a h := by
      rw [← hsign]
      ring

/-- 16. Example: shifting the coefficient indexing. Prepending `d` zero
coefficients (`w_k = b_{k-d}` for `k ≥ d`, `0` for `k < d`) represents the same
polynomial `g` at formal degree `m + d` (book notes `其实 G(x)=g(x)`), and
`sylvester_shift_index_pad` gives the first two formulas
`det(S(f,G;n,m+d)) = a₀^d det(S(f,g;n,m))` (and for `d = 1`,
`det(S(f,G;n,m+1)) = a₀ det(S(f,g;n,m))`). Applying the swap formula and then that
padding identity with `f` and `g` interchanged gives the last formula for the
leading-zero-shifted `f` at formal degree `n + d`:
`(-1)^{m d} b₀^d det(S(f,g;n,m))` for every `d ≥ 0` (for `d = 0` both sides are
`resultant n m a b`). -/
theorem sylvester_shift_index (n m d : ℕ) (a b : ℕ → ℤ) :
    resultant (n + d) m (fun k => if k < d then 0 else a (k - d)) b
      = (-1) ^ (m * d) * b 0 ^ d * resultant n m a b := by
  have hs1 := (resultant_swap m (n + d) b (fun k => if k < d then 0 else a (k - d))).2
  have hpad := sylvester_shift_index_pad m n d b a
  have hs2 := (resultant_swap n m a b).2
  rw [hs1, hpad, hs2]
  have hsign : (-1 : ℤ) ^ ((n + d) * m) * (-1) ^ (m * n) = (-1) ^ (m * d) := by
    rw [← pow_add]
    have hexp : (n + d) * m + m * n = 2 * (m * n) + m * d := by ring
    rw [hexp, pow_add, pow_mul]
    norm_num
  rw [show (-1 : ℤ) ^ ((n + d) * m) * (b 0 ^ d * ((-1) ^ (m * n) * resultant n m a b))
      = ((-1 : ℤ) ^ ((n + d) * m) * (-1) ^ (m * n)) * b 0 ^ d * resultant n m a b by ring, hsign]

/-! ## Derivatives -/

/-- 18. Definition: the derivative `D f(x) = ∑_{i=0}^{n-1} (n-i) a_i x^{n-1-i}` of a
polynomial. -/
def polyDeriv (n : ℕ) (a : ℕ → ℤ) : ℕ → ℤ := fun i => if i < n then ((n : ℤ) - i) * a i else 0

/-- The derivative of `polyOf`: `d/dX (polyOf n a) = polyOf (n-1) (polyDeriv n a)`. -/
private theorem derivative_polyOf (n : ℕ) (a : ℕ → ℤ) :
    Polynomial.derivative (polyOf n a) = polyOf (n - 1) (polyDeriv n a) := by
  ext j
  rw [Polynomial.coeff_derivative]
  have hL : (polyOf n a).coeff (j + 1) = if j + 1 ≤ n then a (n - (j + 1)) else 0 := by
    by_cases h : j + 1 ≤ n
    · rw [if_pos h]
      have := coeff_polyOf n a (n - (j + 1)) (by omega)
      rwa [show n - (n - (j + 1)) = j + 1 from by omega] at this
    · rw [if_neg h]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_polyOf_le n a) (by omega))
  have hR : (polyOf (n - 1) (polyDeriv n a)).coeff j
      = if j ≤ n - 1 then polyDeriv n a (n - 1 - j) else 0 := by
    by_cases h : j ≤ n - 1
    · rw [if_pos h]
      have := coeff_polyOf (n - 1) (polyDeriv n a) (n - 1 - j) (by omega)
      rwa [show n - 1 - (n - 1 - j) = j from by omega] at this
    · rw [if_neg h]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_polyOf_le (n - 1) (polyDeriv n a)) (by omega))
  rw [hL, hR]
  rcases n with _ | n
  · simp [polyDeriv]
  · rw [show n + 1 - 1 = n from rfl, polyDeriv]
    by_cases h : j + 1 ≤ n + 1
    · have h' : j ≤ n := by omega
      rw [if_pos h, if_pos h']
      rw [if_pos (by omega : n - j < n + 1)]
      have hidx : n + 1 - (j + 1) = n - j := by omega
      rw [hidx]
      have hcast : (((n + 1 : ℕ) : ℤ) - ((n - j : ℕ) : ℤ)) = ((j : ℤ) + 1) := by
        have hcastj : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := Nat.cast_sub (by omega : j ≤ n)
        rw [hcastj]
        push_cast
        ring
      rw [hcast]
      ring
    · have h' : ¬ j ≤ n := by omega
      rw [if_neg h, if_neg h']
      ring

/-- The derivative at a root: for `f` with roots `x`, the derivative of `polyOf n a`
at `x i` factors as `a₀` times the product of `x i - x j` over the other roots. -/
private theorem derivPoly_at_root (n : ℕ) (a : ℕ → ℤ) (x : Fin n → ℤ) (a0 : ℤ)
    (hf : ∀ z, evalPoly n a z = a0 * ∏ i : Fin n, (z - x i)) (i : Fin n) :
    evalPoly (n - 1) (polyDeriv n a) (x i) = a0 * ∏ j ∈ (Finset.univ.erase i), (x i - x j) := by
  have hfP : polyOf n a = Polynomial.C a0 * ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) := by
    apply Polynomial.funext
    intro z
    rw [eval_polyOf, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    rw [hf z]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hev : evalPoly (n - 1) (polyDeriv n a) (x i)
      = Polynomial.eval (x i) (Polynomial.derivative (polyOf n a)) := by
    rw [derivative_polyOf, eval_polyOf]
  rw [hev, hfP]
  rw [show Polynomial.derivative (Polynomial.C a0 * ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)))
      = Polynomial.C a0 * Polynomial.derivative (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))) from
    Polynomial.derivative_C_mul _ _]
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hder : Polynomial.derivative (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)))
      = ∑ b : Fin n, (∏ j ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (x j)))
          * Polynomial.derivative (Polynomial.X - Polynomial.C (x b)) := by
    rw [show (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)))
        = (Finset.univ : Finset (Fin n)).prod (fun i => Polynomial.X - Polynomial.C (x i)) from rfl]
    rw [Finset.prod_eq_multiset_prod, Polynomial.derivative_prod, Finset.sum]
    rw [show (Multiset.map (fun i => (Multiset.map (fun j => Polynomial.X - Polynomial.C (x j))
          ((Finset.univ : Finset (Fin n)).val.erase i)).prod
          * Polynomial.derivative (Polynomial.X - Polynomial.C (x i))) (Finset.univ : Finset (Fin n)).val)
        = Multiset.map (fun i => (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x j)))
          * Polynomial.derivative (Polynomial.X - Polynomial.C (x i))) (Finset.univ : Finset (Fin n)).val from by
      apply Multiset.map_congr rfl
      intro i _
      rw [Finset.prod]
      rw [show ((Finset.univ : Finset (Fin n)).erase i).val = (Finset.univ : Finset (Fin n)).val.erase i from
        Finset.erase_val _ _]]
  rw [hder, Polynomial.eval_finset_sum]
  rw [Finset.sum_eq_single i]
  · rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hder_i : Polynomial.derivative (Polynomial.X - Polynomial.C (x i)) = 1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
    rw [hder_i, Polynomial.eval_one, mul_one]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  · intro b _ hbi
    have hmem : i ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨Ne.symm hbi, Finset.mem_univ i⟩
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero hmem]
    · ring
    · rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  · intro h
    exact absurd (Finset.mem_univ i) h


/-- The derivative evaluated at `x`. -/
def derivEval (n : ℕ) (a : ℕ → ℤ) (x : ℤ) : ℤ := evalPoly (n - 1) (polyDeriv n a) x



/-- 19. Example: `D(ax² + bx + c) = 2ax + b`. -/
theorem polyDeriv_quadratic (a b c : ℤ) :
    polyDeriv 2 (fun k => if k = 0 then a else if k = 1 then b else c) 0 = 2 * a ∧
    polyDeriv 2 (fun k => if k = 0 then a else if k = 1 then b else c) 1 = b ∧
    (∀ x : ℤ, derivEval 2 (fun k => if k = 0 then a else if k = 1 then b else c) x
      = 2 * a * x + b) := by
  have h0 : polyDeriv 2 (fun k => if k = 0 then a else if k = 1 then b else c) 0 = 2 * a := by
    rw [polyDeriv]; norm_num
  have h1 : polyDeriv 2 (fun k => if k = 0 then a else if k = 1 then b else c) 1 = b := by
    rw [polyDeriv]; norm_num
  refine ⟨h0, h1, ?_⟩
  intro x
  rw [derivEval, evalPoly]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [h0, show (2 - 1) = 1 by norm_num, h1]
  norm_num

/-- 20. Example: `D(c x^i) = i c x^{i-1}` for `i ≥ 1`, and `D(c x^0) = 0`. -/
theorem polyDeriv_monomial (i : ℕ) (c : ℤ) (hi : 1 ≤ i) :
    (∀ k : ℕ, polyDeriv i (fun j => if j = 0 then c else 0) k
      = if k = 0 then (i : ℤ) * c else 0) ∧
    (polyDeriv 0 (fun _ => c) = fun _ => 0) := by
  refine ⟨?_, ?_⟩
  · intro k
    rw [polyDeriv]
    by_cases hk : k < i
    · rw [if_pos hk]
      by_cases h0 : k = 0
      · subst h0
        rw [if_pos rfl]
        rw [if_pos rfl]
        ring
      · rw [if_neg h0]
        rw [if_neg h0]
        ring
    · rw [if_neg hk, if_neg (by omega : k ≠ 0)]
  · funext k
    rw [polyDeriv]
    rw [if_neg (by omega : ¬ k < 0)]

/-- 21. Theorem: `D ∑ c_k f_k = ∑ c_k D f_k` (linearity). -/
theorem polyDeriv_linear (n r : ℕ) (c : ℕ → ℤ) (f : ℕ → ℕ → ℤ) :
    polyDeriv n (fun k => ∑ j ∈ Finset.range r, c j * f j k)
      = fun k => ∑ j ∈ Finset.range r, c j * polyDeriv n (f j) k := by
  funext k
  rw [polyDeriv]
  by_cases hk : k < n
  · rw [if_pos hk]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [polyDeriv, if_pos hk]
    ring
  · rw [if_neg hk]
    rw [eq_comm]
    apply Finset.sum_eq_zero
    intro j hj
    rw [polyDeriv, if_neg hk, mul_zero]
/-- 22. Theorem: product rule `D(fg) = (Df)g + f(Dg)`. The coefficients are
truncated: `a k = 0` for `k > n` and `b k = 0` for `k > m` (otherwise the
convolution `∑_{i≤k} a i b (k-i)` is not the product of the two polynomials). -/
theorem polyDeriv_mul (n m : ℕ) (a b : ℕ → ℤ) (x : ℤ)
    (ha : ∀ k, n < k → a k = 0) (hb : ∀ k, m < k → b k = 0) :
    derivEval (n + m) (fun k => ∑ i ∈ Finset.range (k + 1), a i * b (k - i)) x
      = derivEval n a x * evalPoly m b x + evalPoly n a x * derivEval m b x := by
  classical
  set A : Polynomial ℤ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (a k) * Polynomial.X ^ (n - k)
    with hA
  set B : Polynomial ℤ := ∑ k ∈ Finset.range (m + 1), Polynomial.C (b k) * Polynomial.X ^ (m - k)
    with hB
  have hAeval : ∀ x, A.eval x = evalPoly n a x := by
    intro x
    rw [hA, evalPoly, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hBeval : ∀ x, B.eval x = evalPoly m b x := by
    intro x
    rw [hB, evalPoly, Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hAcoeff : ∀ d, Polynomial.coeff A d = if d ≤ n then a (n - d) else 0 := by
    intro d
    rw [hA, Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single (n - d)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h1 h2 <;> omega
    · intro k hk hk'
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
      intro h
      rw [Finset.mem_range] at hk
      exact hk' (by omega)
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega : n - d < n + 1)) h
  have hBcoeff : ∀ d, Polynomial.coeff B d = if d ≤ m then b (m - d) else 0 := by
    intro d
    rw [hB, Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single (m - d)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h1 h2 <;> omega
    · intro k hk hk'
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
      intro h
      rw [Finset.mem_range] at hk
      exact hk' (by omega)
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega : m - d < m + 1)) h
  have hAdeg : ∀ d, n < d → Polynomial.coeff A d = 0 := by
    intro d hd; rw [hAcoeff]; rw [if_neg (by omega)]
  have hBdeg : ∀ d, m < d → Polynomial.coeff B d = 0 := by
    intro d hd; rw [hBcoeff]; rw [if_neg (by omega)]
  -- R_A = ∑ a k X^k, R_B likewise
  set RA : Polynomial ℤ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (a k) * Polynomial.X ^ k
    with hRA
  set RB : Polynomial ℤ := ∑ k ∈ Finset.range (m + 1), Polynomial.C (b k) * Polynomial.X ^ k
    with hRB
  have hRAcoeff : ∀ d, RA.coeff d = if d ≤ n then a d else 0 := by
    intro d
    rw [hRA, Polynomial.finset_sum_coeff]
    by_cases hd : d ≤ n
    · rw [if_pos hd, Finset.sum_eq_single d]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro j _ hj
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hd]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hRBcoeff : ∀ d, RB.coeff d = if d ≤ m then b d else 0 := by
    intro d
    rw [hRB, Polynomial.finset_sum_coeff]
    by_cases hd : d ≤ m
    · rw [if_pos hd, Finset.sum_eq_single d]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro j _ hj
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hd]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hRA : ∀ d, Polynomial.coeff (Polynomial.reflect n A) d = RA.coeff d := by
    intro d
    rw [Polynomial.coeff_reflect, hAcoeff, hRAcoeff]
    by_cases hd : d ≤ n
    · rw [Polynomial.revAt_le hd, if_pos (by omega), if_pos hd]
      rw [show n - (n - d) = d from by omega]
    · rw [Polynomial.revAt_eq_self_of_lt (by omega), if_neg (by omega), if_neg hd]
  have hRB : ∀ d, Polynomial.coeff (Polynomial.reflect m B) d = RB.coeff d := by
    intro d
    rw [Polynomial.coeff_reflect, hBcoeff, hRBcoeff]
    by_cases hd : d ≤ m
    · rw [Polynomial.revAt_le hd, if_pos (by omega), if_pos hd]
      rw [show m - (m - d) = d from by omega]
    · rw [Polynomial.revAt_eq_self_of_lt (by omega), if_neg (by omega), if_neg hd]
  have hAd : A.natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd; exact hAdeg d hd
  have hBd : B.natDegree ≤ m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd; exact hBdeg d hd
  -- the coefficient is the convolution
  have hABcoeff : ∀ k, k ≤ n + m → Polynomial.coeff (A * B) (n + m - k)
      = ∑ i ∈ Finset.range (k + 1), a i * b (k - i) := by
    intro k hk
    have hrr : (A * B).coeff (n + m - k)
        = (Polynomial.reflect (n + m) (A * B)).coeff k := by
      nth_rewrite 2 [show k = Polynomial.revAt (n + m) (n + m - k) from by
        rw [show (Polynomial.revAt (n + m)) (n + m - k) = k from by
          rw [Polynomial.revAt_le (by omega : n + m - k ≤ n + m)]
          omega]]
      rw [Polynomial.coeff_reflect, Polynomial.revAt_invol]
    rw [hrr]
    rw [Polynomial.reflect_mul A B hAd hBd]
    rw [show Polynomial.reflect n A = RA from Polynomial.ext hRA]
    rw [show Polynomial.reflect m B = RB from Polynomial.ext hRB]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hRAcoeff i, hRBcoeff (k - i)]
    by_cases h1 : i ≤ n
    · rw [if_pos h1]
      by_cases h2 : k - i ≤ m
      · rw [if_pos h2]
      · rw [if_neg h2, hb (k - i) (by omega), mul_zero]
    · rw [if_neg h1, ha i (by omega)]
      show (0 * (if k - i ≤ m then b (k - i) else 0) : ℤ) = 0 * b (k - i)
      ring
  -- derivEval as the evaluation of the derivative
  have hdeval : ∀ N (f : ℕ → ℤ) (P : Polynomial ℤ),
      (∀ d, d ≤ N → P.coeff (N - d) = f d) → (∀ d, N < d → P.coeff d = 0) →
      derivEval N f x = (Polynomial.derivative P).eval x := by
    intro N f P hcoeff hdeg
    rcases N with _ | M
    · rw [derivEval, evalPoly]
      have hP' : Polynomial.derivative P = 0 := by
        ext d
        rw [Polynomial.coeff_derivative, hdeg (d + 1) (by omega)]
        simp
      rw [hP', Polynomial.eval_zero]
      simp [polyDeriv]
    · have hev : derivEval (M + 1) f x
          = ∑ k ∈ Finset.range (M + 1), (((M - k : ℕ) : ℤ) + 1) * f k * x ^ (M - k) := by
        rw [derivEval, evalPoly]
        rw [show M + 1 - 1 = M from by omega]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [polyDeriv, if_pos hk]
        push_cast
        have hstep : (M : ℤ) + 1 - k = (M : ℤ) - k + 1 := by ring
        rw [hstep]
        congr 1
        rw [Nat.cast_sub (by omega : k ≤ M)]
      rw [hev]
      rw [show (∑ k ∈ Finset.range (M + 1), (((M - k : ℕ) : ℤ) + 1) * f k * x ^ (M - k))
          = ∑ j ∈ Finset.range (M + 1), (((j : ℕ) : ℤ) + 1) * f (M - j) * x ^ j from by
        rw [← Finset.sum_range_reflect (fun j => (((j : ℕ) : ℤ) + 1) * f (M - j) * x ^ j) (M + 1)]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [show M + 1 - 1 - k = M - k from by omega]
        rw [show M - (M - k) = k from by omega]]
      rw [Polynomial.eval_eq_sum_range' (p := Polynomial.derivative P) (n := M + 1) ?_]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [Polynomial.coeff_derivative]
        have hh := hcoeff (M - j) (by omega : M - j ≤ M + 1)
        rw [show M + 1 - (M - j) = j + 1 from by omega] at hh
        rw [hh]
        ring
      · rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro d hd
        rw [Polynomial.coeff_derivative, hdeg (d + 1) (by omega)]
        simp
  -- assemble
  have h1 : derivEval n a x = (Polynomial.derivative A).eval x :=
    hdeval n a A (fun d hd => by rw [hAcoeff, if_pos (by omega : n - d ≤ n)]; rw [show n - (n - d) = d from by omega]) hAdeg
  have h2 : derivEval m b x = (Polynomial.derivative B).eval x :=
    hdeval m b B (fun d hd => by rw [hBcoeff, if_pos (by omega : m - d ≤ m)]; rw [show m - (m - d) = d from by omega]) hBdeg
  have h3 : derivEval (n + m) (fun k => ∑ i ∈ Finset.range (k + 1), a i * b (k - i)) x
      = (Polynomial.derivative (A * B)).eval x :=
    hdeval (n + m) _ (A * B) (fun d hd => (hABcoeff d hd)) (by
      intro d hd
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨i, j⟩ hij
      have hij' : i + j = d := Finset.mem_antidiagonal.mp hij
      by_cases hi : n < i
      · rw [hAdeg i hi, zero_mul]
      · have hj : m < j := by omega
        rw [hBdeg j hj, mul_zero])
  rw [h3, h1, h2, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, hAeval, hBeval]

/-- Helper for item 23: product rule over a finite index set. -/
private lemma deriv_prod_finset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial ℤ) :
    Polynomial.derivative (∏ j ∈ s, f j)
      = ∑ i ∈ s, Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j := by
  classical
  rw [Finset.prod, Polynomial.derivative_prod]
  rw [Finset.sum]
  rw [show (Multiset.map (fun i => (Multiset.map (fun j => f j) (s.val.erase i)).prod
        * Polynomial.derivative (f i)) s.val)
      = Multiset.map (fun i => Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j) s.val from by
    apply Multiset.map_congr rfl
    intro i _
    rw [Finset.prod]
    rw [show (s.erase i).val = s.val.erase i from Finset.erase_val s i]
    rw [mul_comm]]
/-- 23. Theorem: generalized product rule for `D(f₁ f₂ ⋯ f_r)`:
`D(∏_j f_j) = ∑_s (D f_s) ∏_{j ≠ s} f_j`, stated for the polynomials
`f_j = polyOf (n j) (a j)`. -/
theorem polyDeriv_prod {r : ℕ} (n : Fin r → ℕ) (a : Fin r → ℕ → ℤ) (x : ℤ) :
    Polynomial.eval x (Polynomial.derivative (∏ j, polyOf (n j) (a j)))
      = ∑ s : Fin r, Polynomial.eval x
          (Polynomial.derivative (polyOf (n s) (a s)) *
            ∏ j ∈ (Finset.univ.erase s), polyOf (n j) (a j)) := by
  rw [deriv_prod_finset]
  rw [Polynomial.eval_finset_sum]

/-- Item 23, power special case: `D((f(x))^r) = r (f(x))^{r-1} D f(x)`. -/
theorem polyDeriv_pow (n : ℕ) (a : ℕ → ℤ) (r : ℕ) (x : ℤ) :
    Polynomial.eval x (Polynomial.derivative (polyOf n a ^ r))
      = (r : ℤ) * Polynomial.eval x (polyOf n a ^ (r - 1)) *
          Polynomial.eval x (Polynomial.derivative (polyOf n a)) := by
  rw [Polynomial.derivative_pow, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow]

/-- 24. Theorem: (1) if `f(x) = (x - c)q(x)`, then `Df(c) = q(c)`; (2) for
`f(x) = a₀∏(x - x_i)` with Lagrange basis `L_v(x) = ∏_{j ≠ v}(x - x_j)`,
`Df(x) = a₀∑_v L_v(x)` and `Df(x_i) = a₀L_i(x_i) = a₀∏_{j ≠ i}(x_i - x_j)`. -/
theorem deriv_factor_theorem (n : ℕ) (a q : ℕ → ℤ) (c : ℤ)
    (hf : ∀ x, evalPoly n a x = (x - c) * evalPoly (n - 1) q x) :
    derivEval n a c = evalPoly (n - 1) q c := by
  classical
  rcases n with _ | n
  · -- n = 0
    have h1 : a 0 = q 0 := by
      have := hf (c + 1)
      simpa [evalPoly] using this
    have h2 : a 0 = 0 := by
      have := hf c
      simpa [evalPoly] using this
    have h3 : q 0 = 0 := by omega
    rw [show evalPoly (0 - 1) q c = 0 from by
      rw [show 0 - 1 = 0 from rfl, evalPoly, Finset.sum_range_one, h3]; ring]
    rw [show derivEval 0 a c = 0 from by
      rw [derivEval, evalPoly, Finset.sum_range_one]
      simp [polyDeriv]]
  · -- n + 1
    set P : Polynomial ℤ :=
      ∑ k ∈ Finset.range (n + 1 + 1), Polynomial.C (a k) * Polynomial.X ^ (n + 1 - k) with hP
    set Q : Polynomial ℤ :=
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (q k) * Polynomial.X ^ (n + 1 - 1 - k) with hQ
    have hPeval : ∀ x, P.eval x = evalPoly (n + 1) a x := by
      intro x
      rw [hP, evalPoly, Polynomial.eval_finset_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hQeval : ∀ x, Q.eval x = evalPoly n q x := by
      intro x
      rw [hQ, evalPoly, Polynomial.eval_finset_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [show n + 1 - 1 - k = n - k from by omega]
    have hPQ : P = (Polynomial.X - Polynomial.C c) * Q := by
      apply Polynomial.funext
      intro z
      rw [hPeval, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, hQeval]
      exact hf z
    have hderiv : Polynomial.derivative P
        = Q + (Polynomial.X - Polynomial.C c) * Polynomial.derivative Q := by
      rw [hPQ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero]
      ring
    -- coefficients of `P`
    have hPcoeff : ∀ d, Polynomial.coeff P d = if d ≤ n + 1 then a (n + 1 - d) else 0 := by
      intro d
      rw [hP, Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single (n + 1 - d)]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h1 h2
        · ring
        · omega
        · omega
        · ring
      · intro k hk hk'
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
        intro h
        rw [Finset.mem_range] at hk
        exact hk' (by omega)
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega : n + 1 - d < n + 1 + 1)) h
    -- coefficients of `P'`
    have hcoeff : ∀ j, Polynomial.coeff (Polynomial.derivative P) j
        = if j < n + 1 then ((j : ℤ) + 1) * a (n - j) else 0 := by
      intro j
      rw [Polynomial.coeff_derivative, hPcoeff]
      by_cases hj : j < n + 1
      · rw [if_pos hj, if_pos (by omega : j + 1 ≤ n + 1)]
        rw [show n + 1 - (j + 1) = n - j from by omega]
        ring
      · rw [if_neg hj, if_neg (by omega : ¬ j + 1 ≤ n + 1)]
        ring
    -- `derivEval` is `P'` evaluated at `c`
    have hdeval : derivEval (n + 1) a c = (Polynomial.derivative P).eval c := by
      rw [derivEval, evalPoly]
      rw [show n + 1 - 1 + 1 = n + 1 from by omega]
      rw [Polynomial.eval_eq_sum_range' (p := Polynomial.derivative P) (n := n + 1) ?_]
      · rw [show (∑ k ∈ Finset.range (n + 1), (Polynomial.derivative P).coeff k * c ^ k)
            = ∑ k ∈ Finset.range (n + 1), (((k : ℤ) + 1) * a (n - k)) * c ^ k from
          Finset.sum_congr rfl fun k hk => by
            rw [hcoeff k, if_pos (Finset.mem_range.mp hk)]]
        rw [← Finset.sum_range_reflect (fun k => (((k : ℤ) + 1) * a (n - k)) * c ^ k) (n + 1)]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [show n + 1 - 1 - k = n - k from by omega]
        rw [show n - (n - k) = k from by omega]
        rw [polyDeriv, if_pos (by omega : k < n + 1)]
        rw [Nat.cast_sub (by omega : k ≤ n)]
        push_cast
        ring
      · rw [Nat.lt_succ_iff, Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro d hd
        rw [hcoeff d, if_neg (by omega : ¬ d < n + 1)]
    rw [hdeval]
    rw [show (Polynomial.derivative P).eval c
        = (Q + (Polynomial.X - Polynomial.C c) * Polynomial.derivative Q).eval c from by
      rw [hderiv]]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, hQeval c, sub_self, zero_mul, add_zero]
    rw [show n + 1 - 1 = n from by omega]


/-- Part (2) of item 24: Lagrange form of the derivative, for `f(x) = a₀∏_i (x - x_i)`,
`Df(x) = a₀∑_v ∏_{j ≠ v}(x - x_j)` and `Df(x_i) = a₀∏_{j ≠ i}(x_i - x_j)`. -/
theorem deriv_lagrange (n : ℕ) (a : ℕ → ℤ) (x : Fin n → ℤ) (a0 : ℤ)
    (hf : ∀ z, evalPoly n a z = a0 * ∏ i : Fin n, (z - x i)) :
    (∀ z, derivEval n a z = a0 * ∑ v : Fin n, ∏ j ∈ (Finset.univ.erase v), (z - x j)) ∧
    (∀ i, derivEval n a (x i) = a0 * ∏ j ∈ (Finset.univ.erase i), (x i - x j)) := by
  classical
  have hderiv : ∀ z, derivEval n a z
      = a0 * ∑ v : Fin n, ∏ j ∈ (Finset.univ.erase v), (z - x j) := by
    intro z
    rw [derivEval, ← eval_polyOf, ← derivative_polyOf]
    have hfP : polyOf n a = Polynomial.C a0 * ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) := by
      apply Polynomial.funext
      intro w
      rw [eval_polyOf, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      rw [hf w]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hfP, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    rw [deriv_prod_finset]
    rw [Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hder_v : Polynomial.derivative (Polynomial.X - Polynomial.C (x v)) = 1 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
    rw [hder_v, Polynomial.eval_one, one_mul]
    apply Finset.prod_congr rfl
    intro j _
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨hderiv, ?_⟩
  intro i
  rw [hderiv]
  congr 1
  have hsum : ∑ v : Fin n, ∏ j ∈ Finset.univ.erase v, (x i - x j)
      = ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
    apply Finset.sum_eq_single i
    · intro b _ hbi
      have hmem : i ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨Ne.symm hbi, Finset.mem_univ i⟩
      exact Finset.prod_eq_zero hmem (sub_self _)
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hsum]

/-- 25. Theorem: division with remainder, `f(x) = (x - c)q(x) + f(c)`, with
`deg q = n - 1` when `n ≥ 1` and `a₀ ≠ 0`. -/
theorem division_with_remainder (n : ℕ) (a : ℕ → ℤ) (c : ℤ) :
    ∃ q : ℕ → ℤ, (∀ x : ℤ, evalPoly n a x = (x - c) * evalPoly (n - 1) q x + evalPoly n a c) ∧
      (n ≥ 1 → a 0 ≠ 0 → q 0 = a 0) := by
  rcases n with _ | n
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro x
      simp only [evalPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      ring
    · intro h; omega
  · -- n + 1
    set Q : Polynomial ℤ := polyOf (n + 1) a /ₘ (Polynomial.X - Polynomial.C c) with hQ
    have hmonic : (Polynomial.X - Polynomial.C c : Polynomial ℤ).Monic := Polynomial.monic_X_sub_C c
    have hdiv := Polynomial.modByMonic_add_div (polyOf (n + 1) a) hmonic
    have hmod : polyOf (n + 1) a %ₘ (Polynomial.X - Polynomial.C c) = Polynomial.C (evalPoly (n + 1) a c) := by
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, eval_polyOf]
    rw [hmod] at hdiv
    have hQdeg : Q.natDegree ≤ n := by
      rw [hQ]
      have := natDegree_div_center (n + 1) a c (by omega)
      omega
    refine ⟨fun k => Q.coeff (n - k), ?_, ?_⟩
    · intro x
      have hev := congrArg (fun p => Polynomial.eval x p) hdiv
      beta_reduce at hev
      rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, eval_polyOf] at hev
      rw [← hev]
      rw [evalPoly]
      rw [Polynomial.eval_eq_sum_range' (p := Q) (n := n + 1) (by omega)]
      rw [show (∑ i ∈ Finset.range (n + 1), Q.coeff i * x ^ i)
          = ∑ k ∈ Finset.range (n + 1), Q.coeff (n - k) * x ^ (n - k) from by
        rw [← Finset.sum_range_reflect (fun k => Q.coeff k * x ^ k) (n + 1)]
        apply Finset.sum_congr rfl
        intro k hk
        rw [show n + 1 - 1 - k = n - k from by omega]]
      rw [evalPoly]
      have hB : (∑ k ∈ Finset.range (n + 1), Q.coeff (n - k) * x ^ (n - k))
          = ∑ k ∈ Finset.range (n + 1 - 1 + 1), Q.coeff (n - k) * x ^ (n + 1 - 1 - k) := by
        rw [show n + 1 - 1 + 1 = n + 1 from by omega]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [show n + 1 - 1 - k = n - k from by omega]
      rw [hB]
      ring
    · intro h a0
      -- leading coefficient: `q 0 = Q.coeff n = a 0`
      have hcoeff := congrArg (fun p => p.coeff (n + 1)) hdiv
      beta_reduce at hcoeff
      rw [Polynomial.coeff_add, Polynomial.coeff_C] at hcoeff
      rw [show (if n + 1 = 0 then evalPoly (n + 1) a c else 0) = 0 from if_neg (by omega)] at hcoeff
      rw [zero_add] at hcoeff
      have hXQ : ((Polynomial.X - Polynomial.C c) * Q).coeff (n + 1) = Q.coeff n := by
        rw [Polynomial.coeff_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_eq_single 1]
        · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          simp
        · intro i hi hin
          rw [Finset.mem_range] at hi
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
          rw [if_neg (by omega : ¬ 1 = i)]
          by_cases hi0 : i = 0
          · subst hi0
            rw [if_pos rfl]
            rw [show Q.coeff (0, n + 1 - 0).2 = 0 from by
              show Q.coeff (n + 1) = 0
              apply Polynomial.coeff_eq_zero_of_natDegree_lt
              omega]
            ring
          · rw [if_neg hi0]
            ring
        · intro h'
          exact absurd (Finset.mem_range.mpr (by omega : 1 < n + 1 + 1)) h'
      rw [hXQ] at hcoeff
      rw [show (polyOf (n + 1) a).coeff (n + 1) = a 0 from by
        rw [show n + 1 = (n + 1) - 0 from by omega]
        exact coeff_polyOf (n + 1) a 0 (by omega)] at hcoeff
      exact hcoeff

/-- 26. Theorem: factor theorem (standalone clauses). (1) `f(x) = (x - d)p(x)` implies
`f(d) = 0`; (2) conversely, if `n ≥ 1` and `a₀ ≠ 0`, then `f(c) = 0` implies
`f(x) = (x - c)q(x)` for a quotient `q` with leading coefficient `q 0 = a₀`
(so `deg q = n - 1`). -/
theorem factor_theorem (n : ℕ) (a : ℕ → ℤ) (hn : 1 ≤ n) (ha0 : a 0 ≠ 0) :
    (∀ (d : ℤ) (p : ℕ → ℤ), (∀ x, evalPoly n a x = (x - d) * evalPoly (n - 1) p x) →
      evalPoly n a d = 0) ∧
    (∀ c : ℤ, evalPoly n a c = 0 → ∃ q : ℕ → ℤ,
      (∀ x : ℤ, evalPoly n a x = (x - c) * evalPoly (n - 1) q x) ∧ q 0 = a 0) := by
  constructor
  · intro d p hf
    rw [hf d, sub_self, zero_mul]
  · intro c hc
    obtain ⟨q, hq, hq0⟩ := division_with_remainder n a c
    refine ⟨q, fun x => ?_, hq0 hn ha0⟩
    rw [hq x, hc, add_zero]

/-- 27. Theorem (Viete): `∏_{i=1}^n (x + w_i) = x^n + ∑_k x^{n-k}
∑_{ℓ₁ < … < ℓ_k} w_{ℓ₁}…w_{ℓ_k}`. -/
theorem viete (n : ℕ) (w : Fin n → ℤ) (x : ℤ) :
    ∏ i : Fin n, (x + w i)
      = x ^ n + ∑ k ∈ Finset.range n,
          x ^ (n - (k + 1)) * ∑ t ∈ (Finset.univ : Finset (Finset (Fin n))),
            if t.card = k + 1 then ∏ i ∈ t, w i else 0 := by
  have hF : ∀ j : ℕ, (∑ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∏ i ∈ t, w i)
      = ∑ t ∈ (Finset.univ : Finset (Finset (Fin n))),
          if t.card = j then ∏ i ∈ t, w i else 0 := by
    intro j
    rw [show Finset.powersetCard j (Finset.univ : Finset (Fin n))
        = (Finset.univ : Finset (Finset (Fin n))).filter (fun t => t.card = j) from by
      ext t
      rw [Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · intro h
        exact ⟨Finset.mem_univ _, h.2⟩
      · intro h
        exact ⟨Finset.subset_univ _, h.2⟩]
    rw [Finset.sum_filter]
  have hF0 : (∑ t ∈ Finset.powersetCard 0 (Finset.univ : Finset (Fin n)), ∏ i ∈ t, w i) = 1 := by
    rw [show Finset.powersetCard 0 (Finset.univ : Finset (Fin n)) = {∅} from by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, by simp⟩, ?_⟩
      intro t ht
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.eq_empty_iff_forall_not_mem]
      intro i hi
      have h1 := ht.2
      have h2 := Finset.card_pos.mpr ⟨i, hi⟩
      omega]
    rw [Finset.sum_singleton, Finset.prod_empty]
  have hmain : (∏ i : Fin n, (x + w i))
      = ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, x ^ (n - t.card) * ∏ i ∈ t, w i := by
    rw [Finset.prod_add]
    refine Finset.sum_bij (fun t _ => tᶜ) ?_ ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    · intro t1 ht1 t2 ht2 h
      simpa using congrArg (fun u => uᶜ) h
    · intro t ht
      exact ⟨tᶜ, Finset.mem_powerset.mpr (Finset.subset_univ _), by simp⟩
    · intro t ht
      show (∏ i ∈ t, x) * ∏ i ∈ tᶜ, w i = x ^ (n - tᶜ.card) * ∏ i ∈ tᶜ, w i
      rw [Finset.prod_const]
      have hcompl : tᶜ.card = n - t.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      rw [hcompl]
      rw [show n - (n - t.card) = t.card from by
        have hlt := Finset.card_le_univ t
        rw [Fintype.card_fin] at hlt
        omega]
  rw [hmain]
  have hp := Finset.sum_powerset (s := (Finset.univ : Finset (Fin n)))
    (f := fun t => x ^ (n - t.card) * ∏ i ∈ t, w i)
  rw [Finset.card_univ, Fintype.card_fin] at hp
  rw [hp]
  rw [show (∑ j ∈ Finset.range (n + 1),
        ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), x ^ (n - t.card) * ∏ i ∈ t, w i)
      = ∑ j ∈ Finset.range (n + 1),
        ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), x ^ (n - j) * ∏ i ∈ t, w i from by
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_powersetCard] at ht
    rw [ht.2]]
  rw [show (∑ j ∈ Finset.range (n + 1),
        ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), x ^ (n - j) * ∏ i ∈ t, w i)
      = ∑ j ∈ Finset.range (n + 1),
        x ^ (n - j) * ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∏ i ∈ t, w i from by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]]
  rw [Finset.sum_range_succ']
  rw [hF0, Nat.sub_zero, mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [hF]

/-- 28. Theorem: for `f(x) = a₀∏(x - x_i)`: (1) coefficients in terms of elementary
symmetric sums, `b_k = (-1)^k a₀ ∑ x_{ℓ₁}…x_{ℓ_k}` (for `k ≤ n`; for `k > n` the
coefficient is unconstrained by `hf`); (2) the leading (`x^n`) coefficient is `a₀`
(`a 0 = a0`), so if `a₀ ≠ 0` then `f` has degree `n` and `a 0 ≠ 0`;
(3) `c` among the `x_i` implies `f(c) = 0`, and conversely (if `a₀ ≠ 0`) `d` not
among them implies `f(d) ≠ 0`. -/
theorem resultant_coefficients (n : ℕ) (a : ℕ → ℤ) (x : Fin n → ℤ) (a0 : ℤ)
    (hf : ∀ z, evalPoly n a z = a0 * ∏ i : Fin n, (z - x i)) :
    (∀ k, k ≤ n → a k = (-1) ^ k * a0 * ∑ t ∈ (Finset.univ : Finset (Finset (Fin n))),
        if t.card = k then ∏ i ∈ t, x i else 0) ∧
    (a0 ≠ 0 → a 0 = a0 ∧ a 0 ≠ 0) ∧
    (∀ c : ℤ, (∃ i, x i = c) → evalPoly n a c = 0) ∧
    (a0 ≠ 0 → ∀ d : ℤ, (∀ i, x i ≠ d) → evalPoly n a d ≠ 0) := by
  have h3 : ∀ c : ℤ, (∃ i, x i = c) → evalPoly n a c = 0 := by
    intro c ⟨i, hi⟩
    rw [hf c]
    rw [Finset.prod_eq_zero (i := i) (Finset.mem_univ i) (by rw [hi, sub_self])]
    rw [mul_zero]
  have h4 : a0 ≠ 0 → ∀ d : ℤ, (∀ i, x i ≠ d) → evalPoly n a d ≠ 0 := by
    intro ha0 d hd h
    rw [hf d] at h
    have hne : (∏ i : Fin n, (d - x i)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact sub_ne_zero.mpr (fun h' => hd i h'.symm)
    exact mul_ne_zero ha0 hne h
  refine ⟨?_, ?_, h3, h4⟩
  · -- part (1): Vieta on ∏ (X - C (x i)); the statement is false for k > n
    intro k hk
    set P : Polynomial ℤ := ∑ i ∈ Finset.range (n + 1), Polynomial.C (a i) * Polynomial.X ^ (n - i) with hP
    set G : Polynomial ℤ := Polynomial.C a0 * ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) with hG
    have hPeval : ∀ z, P.eval z = evalPoly n a z := by
      intro z
      rw [hP, evalPoly, Polynomial.eval_finset_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hGeval : ∀ z, G.eval z = a0 * ∏ i : Fin n, (z - x i) := by
      intro z
      rw [hG, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hPG : P = G := by
      apply Polynomial.funext
      intro z
      rw [hPeval, hGeval]
      exact hf z
    have hPcoeff : P.coeff (n - k) = a k := by
      rw [hP, Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro i hi hik
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [← hPcoeff, hPG, hG, Polynomial.coeff_C_mul]
    have hfac : (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)))
        = ∏ i : Fin n, (Polynomial.X + Polynomial.C (- x i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [map_neg]; ring
    rw [hfac]
    rw [Finset.prod_X_add_C_coeff]
    · rw [Finset.card_univ, Fintype.card_fin]
      rw [show n - (n - k) = k from by omega]
      rw [show (∑ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ i ∈ t, -x i)
          = ∑ t ∈ (Finset.univ : Finset (Finset (Fin n))), if t.card = k then ∏ i ∈ t, -x i else 0 from by
        rw [← Finset.sum_filter]
        congr 1
        ext t
        rw [Finset.mem_powersetCard, Finset.mem_filter]
        simp]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.card = k
      · rw [if_pos ht, if_pos ht]
        rw [show (∏ i ∈ t, -x i) = (-1) ^ t.card * ∏ i ∈ t, x i from by
          rw [show (∏ i ∈ t, -x i) = (∏ _ ∈ t, (-1 : ℤ)) * ∏ i ∈ t, x i from by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl
            intro i _
            ring]
          rw [Finset.prod_const, ht]]
        rw [ht]
        ring
      · rw [if_neg ht, if_neg ht, mul_zero, mul_zero]
    · rw [Finset.card_univ, Fintype.card_fin]; omega
  · -- part (2): `a 0 = a0` from part (1)-style leading coefficient extraction
    intro ha0'
    have ha0eq : a 0 = a0 := by
      set P : Polynomial ℤ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (a k) * Polynomial.X ^ (n - k) with hP
      set G : Polynomial ℤ := Polynomial.C a0 * ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) with hG
      have hPG : P = G := by
        apply Polynomial.funext
        intro z
        have hPeval : P.eval z = evalPoly n a z := by
          rw [hP, evalPoly, Polynomial.eval_finset_sum]
          exact Finset.sum_congr rfl fun k _ => by
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hGeval : G.eval z = a0 * ∏ i : Fin n, (z - x i) := by
          rw [hG, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [hPeval, hGeval, hf z]
      have hPcoeff : P.coeff n = a 0 := by
        rw [hP, Polynomial.finset_sum_coeff, Finset.sum_eq_single 0]
        · simp
        · intro i hi hi0
          rw [Finset.mem_range] at hi
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
        · intro h
          exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [← hPcoeff, hPG, hG, Polynomial.coeff_C_mul]
      have hfac : (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)))
          = ∏ i : Fin n, (Polynomial.X + Polynomial.C (-x i)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [map_neg]; ring
      rw [hfac, Finset.prod_X_add_C_coeff]
      · simp
      · rw [Finset.card_univ, Fintype.card_fin]
    exact ⟨ha0eq, by rw [ha0eq]; exact ha0'⟩

/-- 29. Example: eliminating between two quadratic equations in `x`, `y`:
`11x² - 2xy - 44y² - x + 26y - 32 = 0`, `4x² - 18xy + 49y² - 4x + 9y - 118 = 0`.
The resultant in `x` of `f(x;b) = 11x² + (-2b-1)x + (-44b²+26b-32)` and
`g(x;b) = 4x² + (-18b-4)x + (49b²+9b-118)` is `342125(b²-1)(b²-4)`, so `b ∈ {1,-1,2,-2}`,
giving respectively `a = -2, 3, 4, -5`; conversely each of these four pairs solves the
system, since `11 ≠ 0`. -/
theorem elimination_two_quadratics (x y : ℤ) :
    ((11 * x ^ 2 - 2 * x * y - 44 * y ^ 2 - x + 26 * y - 32 = 0 ∧
        4 * x ^ 2 - 18 * x * y + 49 * y ^ 2 - 4 * x + 9 * y - 118 = 0) ↔
      (x = -2 ∧ y = 1) ∨ (x = 3 ∧ y = -1) ∨ (x = 4 ∧ y = 2) ∨ (x = -5 ∧ y = -2)) ∧
    (∀ b : ℤ, resultant 2 2
        (fun k => if k = 0 then 11 else if k = 1 then -2 * b - 1 else -44 * b ^ 2 + 26 * b - 32)
        (fun k => if k = 0 then 4 else if k = 1 then -18 * b - 4 else 49 * b ^ 2 + 9 * b - 118)
      = 342125 * (b ^ 2 - 1) * (b ^ 2 - 4)) := by
  have det_four : ∀ a b c d e f g h i j k l m n o p : ℤ,
      (!![a, b, c, d; e, f, g, h; i, j, k, l; m, n, o, p] : Matrix (Fin 4) (Fin 4) ℤ).det =
      a * f * k * p - a * f * l * o - a * k * n * h - a * p * g * j + a * l * g * n + a * o * j * h
      - f * k * m * d - f * p * i * c + f * l * m * c + f * o * i * d
      - k * p * b * e + k * n * e * d + k * h * b * m
      + p * g * b * i + p * j * e * c
      + l * o * b * e - l * g * b * m - l * n * e * c
      - o * j * e * d - o * h * b * i
      + g * j * m * d - g * n * i * d - j * h * m * c
      + n * h * i * c := by
    intro a b c d e f g h i j k l m n o p
    have e0 : ((!![a, b, c, d; e, f, g, h; i, j, k, l; m, n, o, p] : Matrix (Fin 4) (Fin 4) ℤ).submatrix
        Fin.succ (0 : Fin 4).succAbove) = !![f, g, h; j, k, l; n, o, p] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.submatrix_apply, show (Fin.succAbove 1 2 : Fin 4) = 3 from by decide,
          show (Fin.succAbove 2 1 : Fin 4) = 1 from by decide,
          show (Fin.succAbove 2 2 : Fin 4) = 3 from by decide,
          show (Fin.succAbove 3 1 : Fin 4) = 1 from by decide,
          show (Fin.succAbove 3 2 : Fin 4) = 2 from by decide]
    have e1 : ((!![a, b, c, d; e, f, g, h; i, j, k, l; m, n, o, p] : Matrix (Fin 4) (Fin 4) ℤ).submatrix
        Fin.succ (1 : Fin 4).succAbove) = !![e, g, h; i, k, l; m, o, p] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.submatrix_apply, show (Fin.succAbove 1 2 : Fin 4) = 3 from by decide,
          show (Fin.succAbove 2 1 : Fin 4) = 1 from by decide,
          show (Fin.succAbove 2 2 : Fin 4) = 3 from by decide,
          show (Fin.succAbove 3 1 : Fin 4) = 1 from by decide,
          show (Fin.succAbove 3 2 : Fin 4) = 2 from by decide]
    have e2 : ((!![a, b, c, d; e, f, g, h; i, j, k, l; m, n, o, p] : Matrix (Fin 4) (Fin 4) ℤ).submatrix
        Fin.succ (2 : Fin 4).succAbove) = !![e, f, h; i, j, l; m, n, p] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.submatrix_apply, show (Fin.succAbove 1 2 : Fin 4) = 3 from by decide,
          show (Fin.succAbove 2 1 : Fin 4) = 1 from by decide,
          show (Fin.succAbove 2 2 : Fin 4) = 3 from by decide,
          show (Fin.succAbove 3 1 : Fin 4) = 1 from by decide,
          show (Fin.succAbove 3 2 : Fin 4) = 2 from by decide]
    have e3 : ((!![a, b, c, d; e, f, g, h; i, j, k, l; m, n, o, p] : Matrix (Fin 4) (Fin 4) ℤ).submatrix
        Fin.succ (3 : Fin 4).succAbove) = !![e, f, g; i, j, k; m, n, o] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.submatrix_apply, show (Fin.succAbove 1 2 : Fin 4) = 3 from by decide,
          show (Fin.succAbove 2 1 : Fin 4) = 1 from by decide,
          show (Fin.succAbove 2 2 : Fin 4) = 3 from by decide,
          show (Fin.succAbove 3 1 : Fin 4) = 1 from by decide,
          show (Fin.succAbove 3 2 : Fin 4) = 2 from by decide]
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, e0, e1, e2, e3, Matrix.det_fin_three]
    simp
    rw [show (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) = -1 from by
      rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]; norm_num]
    ring
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨hf, hg⟩
      have hlin : (190 * y + 40) * x = 715 * y ^ 2 - 5 * y - 1170 := by
        linear_combination 4 * hf - 11 * hg
      have hpoly : 11 * x * (715 * y ^ 2 - 5 * y - 1170)
          + (-2 * y - 1) * (715 * y ^ 2 - 5 * y - 1170)
          + (190 * y + 40) * (-44 * y ^ 2 + 26 * y - 32) = 0 := by
        linear_combination (190 * y + 40) * hf - (11 * x + (-2 * y - 1)) * hlin
      have hkey : (715 * y ^ 2 - 5 * y - 1170)
            * (11 * (715 * y ^ 2 - 5 * y - 1170) + (190 * y + 40) * (-2 * y - 1))
          + (190 * y + 40) * ((190 * y + 40) * (-44 * y ^ 2 + 26 * y - 32)) = 0 := by
        linear_combination (190 * y + 40) * hpoly
          - 11 * (715 * y ^ 2 - 5 * y - 1170) * hlin
      have hpoly_eq : (715 * y ^ 2 - 5 * y - 1170)
            * (11 * (715 * y ^ 2 - 5 * y - 1170) + (190 * y + 40) * (-2 * y - 1))
          + (190 * y + 40) * ((190 * y + 40) * (-44 * y ^ 2 + 26 * y - 32))
          = 3763375 * ((y - 2) * (y - 1) * (y + 1) * (y + 2)) := by ring
      rw [hpoly_eq] at hkey
      have hy : y = 1 ∨ y = -1 ∨ y = 2 ∨ y = -2 := by
        have hprod : (y ^ 2 - 1) * (y ^ 2 - 4) = 0 := by
          have h0 : (y - 2) * (y - 1) * (y + 1) * (y + 2) = 0 :=
            (mul_eq_zero.mp hkey).resolve_left (by norm_num)
          rw [show (y ^ 2 - 1) * (y ^ 2 - 4) = (y - 2) * (y - 1) * (y + 1) * (y + 2) by ring]
          exact h0
        rcases mul_eq_zero.mp hprod with h | h
        · have h' : (y - 1) * (y + 1) = 0 := by nlinarith [h]
          rcases mul_eq_zero.mp h' with h'' | h''
          · left; omega
          · right; left; omega
        · have h' : (y - 2) * (y + 2) = 0 := by nlinarith [h]
          rcases mul_eq_zero.mp h' with h'' | h''
          · right; right; left; omega
          · right; right; right; omega
      rcases hy with h1 | h1 | h1 | h1
      · subst h1; left; exact ⟨by nlinarith [hf], rfl⟩
      · subst h1; right; left; exact ⟨by nlinarith [hf], rfl⟩
      · subst h1; right; right; left; exact ⟨by nlinarith [hf], rfl⟩
      · subst h1; right; right; right; exact ⟨by nlinarith [hf], rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> norm_num
  · intro b
    rw [resultant]
    have hmat : sylvester 2 2
        (fun k => if k = 0 then 11 else if k = 1 then -2 * b - 1 else -44 * b ^ 2 + 26 * b - 32)
        (fun k => if k = 0 then 4 else if k = 1 then -18 * b - 4 else 49 * b ^ 2 + 9 * b - 118)
        = !![11, 0, 4, 0;
             -2 * b - 1, 11, -18 * b - 4, 4;
             -44 * b ^ 2 + 26 * b - 32, -2 * b - 1, 49 * b ^ 2 + 9 * b - 118, -18 * b - 4;
             0, -44 * b ^ 2 + 26 * b - 32, 0, 49 * b ^ 2 + 9 * b - 118] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sylvester, coeffOf] <;> norm_num
    rw [hmat, det_four]
    ring

/-- 30. Example: eliminating `t` from `x = (1 + 8t - t²)/(1 + t²)`, `y = 4t/(1 + t²)`
gives the relation `4(x + 1 - 2y)² - 8(x + 1 - 2y) + y² = 0` between `x` and `y`. -/
theorem elimination_parametrization (x y t : ℤ) (ht : 0 < 1 + t ^ 2)
    (hx : x * (1 + t ^ 2) = 1 + 8 * t - t ^ 2)
    (hy : y * (1 + t ^ 2) = 4 * t) :
    4 * (x + 1 - 2 * y) ^ 2 - 8 * (x + 1 - 2 * y) + y ^ 2 = 0 := by
  have hy' : 2 * y * (1 + t ^ 2) = 2 * (4 * t) := by rw [mul_assoc, hy]
  have h1 : (x + 1 - 2 * y) * (1 + t ^ 2) = 2 := by
    have h0 : (x + 1 - 2 * y) * (1 + t ^ 2)
        = x * (1 + t ^ 2) + 1 * (1 + t ^ 2) - 2 * y * (1 + t ^ 2) := by ring
    rw [h0, hx, hy']
    ring
  have hkey : (4 * (x + 1 - 2 * y) ^ 2 - 8 * (x + 1 - 2 * y) + y ^ 2) * (1 + t ^ 2) ^ 2 = 0 := by
    calc (4 * (x + 1 - 2 * y) ^ 2 - 8 * (x + 1 - 2 * y) + y ^ 2) * (1 + t ^ 2) ^ 2
        = 4 * ((x + 1 - 2 * y) * (1 + t ^ 2)) ^ 2
          - 8 * ((x + 1 - 2 * y) * (1 + t ^ 2)) * (1 + t ^ 2)
          + (y * (1 + t ^ 2)) ^ 2 := by ring
      _ = 4 * 2 ^ 2 - 8 * 2 * (1 + t ^ 2) + (4 * t) ^ 2 := by
        rw [h1, hy]
      _ = 0 := by ring
  have hpos : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp hkey).resolve_right hpos

/-- Converse of item 30. Over `ℚ`, if `4x² - 16xy + 17y² - 4 = 0` and `(x, y) ≠ (-1, 0)`, then there
is `t` with `x(1 + t²) = 1 + 8t - t²` and `y(1 + t²) = 4t`; the parameter is
`t = y / (2(x + 1 - 2y))`. -/
theorem elimination_parametrization_converse (x y : ℚ)
    (hR : 4 * x ^ 2 - 16 * x * y + 17 * y ^ 2 - 4 = 0)
    (hne : (x, y) ≠ (-1, 0)) :
    ∃ t : ℚ, x * (1 + t ^ 2) = 1 + 8 * t - t ^ 2 ∧ y * (1 + t ^ 2) = 4 * t := by
  have hR' : 4 * (x + 1 - 2 * y) ^ 2 - 8 * (x + 1 - 2 * y) + y ^ 2 = 0 := by
    rw [show 4 * (x + 1 - 2 * y) ^ 2 - 8 * (x + 1 - 2 * y) + y ^ 2
        = 4 * x ^ 2 - 16 * x * y + 17 * y ^ 2 - 4 from by ring]
    exact hR
  set A := x + 1 - 2 * y with hAdef
  have hR'' : 4 * A ^ 2 - 8 * A + y ^ 2 = 0 := hR'
  have hA : A ≠ 0 := by
    intro h
    apply hne
    have hy : y = 0 := by
      have hy2 : y ^ 2 = 0 := by rw [h] at hR''; linarith
      exact sq_eq_zero_iff.mp hy2
    have hx : x = -1 := by rw [h, hy] at hAdef; linarith
    simp [hx, hy]
  have h2A : 2 * A ≠ 0 := mul_ne_zero (by norm_num) hA
  have hy2 : y ^ 2 = 8 * A - 4 * A ^ 2 := by linarith
  have hA2 : (2 * A) ^ 2 + y ^ 2 = 8 * A := by rw [hy2]; ring
  have hyt : y * (1 + (y / (2 * A)) ^ 2) = 4 * (y / (2 * A)) := by
    field_simp [h2A]
    rw [hA2]
    ring
  have hAt : A * (1 + (y / (2 * A)) ^ 2) = 2 := by
    field_simp [h2A]
    rw [hA2]
    ring
  refine ⟨y / (2 * A), ?_, hyt⟩
  calc x * (1 + (y / (2 * A)) ^ 2)
      = (A - 1 + 2 * y) * (1 + (y / (2 * A)) ^ 2) := by rw [hAdef]; ring
    _ = 1 + 8 * (y / (2 * A)) - (y / (2 * A)) ^ 2 := by
        rw [show (A - 1 + 2 * y) * (1 + (y / (2 * A)) ^ 2)
            = A * (1 + (y / (2 * A)) ^ 2) - (1 + (y / (2 * A)) ^ 2)
              + 2 * (y * (1 + (y / (2 * A)) ^ 2)) from by ring,
          hAt, hyt]
        ring

/-- Non-existence of `t` at the exceptional point `(x, y) = (-1, 0)` of item 30. -/
theorem elimination_parametrization_singular :
    ∀ t : ℚ, ¬((-1) * (1 + t ^ 2) = 1 + 8 * t - t ^ 2 ∧ 0 * (1 + t ^ 2) = 4 * t) := by
  intro t h
  have ht : t = 0 := by linarith [h.2]
  rw [ht] at h
  norm_num at h

/-- 31. Example: for `c² + c = 1`, computing `c⁴ - c² + 2c + 1` via resultants,
getting `v(c) = y = 2`. -/
theorem elimination_cubic (c : ℤ) (hc : c ^ 2 + c = 1) :
    c ^ 4 - c ^ 2 + 2 * c + 1 = 2 := by
  have h2 : c ^ 2 = 1 - c := by linarith
  have h4 : c ^ 4 = (1 - c) ^ 2 := by rw [← h2]; ring
  rw [h4]
  nlinarith [hc]

/-! ## Multiple roots and the discriminant -/

/-- Evaluation of a polynomial with coefficients in a commutative ring `R`. -/
def evalPolyR {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), a k * x ^ (n - k)

/-- Formal derivative coefficients over a commutative ring `R`. -/
def polyDerivR {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) : ℕ → R :=
  fun i => if i < n then ((n - i : ℕ) : R) * a i else 0

/-- Derivative evaluated at `x` over a commutative ring `R`. -/
def derivEvalR {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (x : R) : R :=
  evalPolyR (n - 1) (polyDerivR n a) x

/-- 32. Definition: a *root* of a polynomial `f` is a number `c` with `f(c) = 0`
(stated over an arbitrary commutative ring `R`, covering the integers, rationals
and real or complex numbers). -/
def IsRoot {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (c : R) : Prop :=
  evalPolyR n a c = 0

/-- A *multiple root* of `f` is a number `c` with `f(c) = 0` and `D f(c) = 0` (item 32, part (2)). -/
def IsMultipleRoot {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (c : R) : Prop :=
  evalPolyR n a c = 0 ∧ derivEvalR n a c = 0

private lemma evalPolyR_int (n : ℕ) (a : ℕ → ℤ) (x : ℤ) : evalPolyR n a x = evalPoly n a x := rfl

private lemma polyDerivR_int (n : ℕ) (a : ℕ → ℤ) : polyDerivR n a = polyDeriv n a := by
  funext i
  simp only [polyDerivR, polyDeriv]
  by_cases h : i < n
  · simp [h, Nat.cast_sub (Nat.le_of_lt h)]
  · simp [h]

private lemma derivEvalR_int (n : ℕ) (a : ℕ → ℤ) (x : ℤ) : derivEvalR n a x = derivEval n a x := by
  rw [derivEvalR, derivEval, polyDerivR_int]
  rfl

/-- 33. Example: for real (or any linearly ordered field) `a, b, c` with `a ≠ 0` and
discriminant `0`, the double root `r = -b/(2a)` is a multiple root. -/
theorem quadratic_double_root {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (ha : a ≠ 0) (hdisc : b ^ 2 - 4 * a * c = 0) :
    IsMultipleRoot 2 (fun k => if k = 0 then a else if k = 1 then b else c) (-b / (2 * a)) := by
  have hval : evalPolyR 2 (fun k => if k = 0 then a else if k = 1 then b else c) (-b / (2 * a))
      = a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c := by
    simp [evalPolyR, Finset.sum_range_succ]
  have hder : derivEvalR 2 (fun k => if k = 0 then a else if k = 1 then b else c) (-b / (2 * a))
      = 2 * a * (-b / (2 * a)) + b := by
    simp [derivEvalR, evalPolyR, polyDerivR, Finset.sum_range_succ]
  constructor
  · rw [hval]
    field_simp
    nlinarith [hdisc]
  · rw [hder]
    field_simp
    ring

/-- 34. Example (over any field `K` of characteristic 0, covering `ℚ`, `ℝ`, `ℂ`): the zero
polynomial has every number as a root and as a multiple root; a nonzero constant `c₀`
has no roots and no multiple roots; a linear polynomial `a x + b` with `a ≠ 0` has
root `-b/a` and no multiple root. -/
theorem roots_degrees {K : Type*} [Field K] [CharZero K] :
    ((∀ c : K, IsMultipleRoot 0 (fun _ => 0) c) ∧
      (∀ c : K, IsRoot 0 (fun _ => 0) c)) ∧
    ((c0 : K) → c0 ≠ 0 → (∀ c : K, ¬ IsRoot 0 (fun _ => c0) c) ∧
      (∀ c : K, ¬ IsMultipleRoot 0 (fun _ => c0) c)) ∧
    ((a b : K) → a ≠ 0 → IsRoot 1 (fun k => if k = 0 then a else b) (-b / a) ∧
      ∀ c : K, ¬ IsMultipleRoot 1 (fun k => if k = 0 then a else b) c) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro c
    simp [IsMultipleRoot, evalPolyR, derivEvalR, polyDerivR]
  · intro c
    simp [IsRoot, evalPolyR]
  · intro c0 hc0
    constructor
    · intro c hc
      exact hc0 (by simpa [IsRoot, evalPolyR] using hc)
    · intro c hc
      exact hc0 (by simpa [IsRoot, evalPolyR] using (hc.1 : evalPolyR 0 (fun _ => c0) c = 0))
  · intro a b ha
    constructor
    · simp [IsRoot, evalPolyR, Finset.sum_range_succ]
      field_simp
      ring
    · intro c hc
      have h2 : derivEvalR 1 (fun k => if k = 0 then a else b) c = 0 := hc.2
      have hd : derivEvalR 1 (fun k => if k = 0 then a else b) c = a := by
        simp [derivEvalR, evalPolyR, polyDerivR, Finset.sum_range_succ]
      rw [hd] at h2
      exact ha h2

/-- 35. Theorem: `c` is a multiple root iff `f(x) = (x - c)² s(x)` for some `s`;
conversely `f(x) = (x - d)² u(x)` makes `d` a multiple root (over `ℤ`). -/
theorem multiple_root_iff_double_factor (n : ℕ) (a : ℕ → ℤ) (c : ℤ) :
    (IsMultipleRoot n a c ↔
      ∃ s : ℕ → ℤ, ∀ x : ℤ, evalPoly n a x = (x - c) ^ 2 * evalPoly (n - 2) s x) ∧
    (∀ (d : ℤ) (u : ℕ → ℤ), (∀ x : ℤ, evalPoly n a x = (x - d) ^ 2 * evalPoly (n - 2) u x)
      → IsMultipleRoot n a d) := by
  simp only [IsMultipleRoot, evalPolyR_int, derivEvalR_int]
  have hdouble : ∀ (d : ℤ) (u : ℕ → ℤ), (∀ x : ℤ, evalPoly n a x = (x - d) ^ 2 * evalPoly (n - 2) u x)
      → (evalPoly n a d = 0 ∧ derivEval n a d = 0) := by
    intro d u hu
    constructor
    · rw [hu d]; ring
    · rcases n with _ | n
      · rw [derivEval, show (0:ℕ) - 1 = 0 from rfl, evalPoly, Finset.sum_range_one]
        simp [polyDeriv]
      · obtain ⟨q, hq, _⟩ := division_with_remainder (n + 1) a d
        have hq' : ∀ x : ℤ, evalPoly (n + 1) a x = (x - d) * evalPoly n q x := by
          intro x
          have h1 : evalPoly (n + 1) a x = (x - d) ^ 2 * evalPoly (n - 1) u x := by
            rw [hu x, show n + 1 - 2 = n - 1 from by omega]
          have h2 : evalPoly (n + 1) a x = (x - d) * evalPoly n q x + evalPoly (n + 1) a d := by
            rw [hq x, show n + 1 - 1 = n from by omega]
          have h3 : evalPoly (n + 1) a d = 0 := by
            have h1d : evalPoly (n + 1) a d = (d - d) ^ 2 * evalPoly (n - 1) u d := by
              rw [hu d, show n + 1 - 2 = n - 1 from by omega]
            rw [h1d]
            ring
          rw [h3, add_zero] at h2
          exact h2
        have hqc : evalPoly n q d = 0 := by
          have hqru : ∀ x, x ≠ d → evalPoly n q x = (x - d) * evalPoly (n - 1) u x := by
            intro x hx
            have h1 : (x - d) ^ 2 * evalPoly (n - 1) u x = (x - d) * evalPoly n q x := by
              have h3 := hu x
              rw [show n + 1 - 2 = n - 1 from by omega] at h3
              rw [← h3]
              exact hq' x
            have h2 : (x - d) ≠ 0 := sub_ne_zero.mpr hx
            rw [pow_two, mul_assoc] at h1
            exact (mul_left_cancel₀ h2 h1).symm
          have hdiff : ∀ w, w ≠ d → Polynomial.eval w (polyOf n q - (Polynomial.X - Polynomial.C d) * polyOf (n - 1) u) = 0 := by
            intro w hw
            rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]
            rw [eval_polyOf, eval_polyOf]
            rw [hqru w hw]
            ring
          have hinf : {w : ℤ | (polyOf n q - (Polynomial.X - Polynomial.C d) * polyOf (n - 1) u).IsRoot w}.Infinite := by
            apply Set.Infinite.mono _ (Set.infinite_univ.diff (Set.finite_singleton d))
            intro w hw
            simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hw
            exact hdiff w hw
          have hpoly : polyOf n q - (Polynomial.X - Polynomial.C d) * polyOf (n - 1) u = 0 :=
            Polynomial.eq_zero_of_infinite_isRoot _ hinf
          have hq'eq : polyOf n q = (Polynomial.X - Polynomial.C d) * polyOf (n - 1) u := sub_eq_zero.mp hpoly
          have hev : evalPoly n q d = 0 := by
            rw [← eval_polyOf n q d, hq'eq, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul]
          exact hev
        have hdc : derivEval (n + 1) a d = evalPoly ((n + 1) - 1) q d := deriv_factor_theorem (n + 1) a q d hq'
        rw [show (n + 1) - 1 = n from by omega] at hdc
        rw [hdc]
        exact hqc
  refine ⟨⟨?_, ?_⟩, hdouble⟩
  · rintro ⟨hf, hd⟩
    obtain ⟨q, hq, _⟩ := division_with_remainder n a c
    have hq' : ∀ x : ℤ, evalPoly n a x = (x - c) * evalPoly (n - 1) q x := by
      intro x
      rw [hq x, hf, add_zero]
    have hdc : derivEval n a c = evalPoly (n - 1) q c := deriv_factor_theorem n a q c hq'
    have hqc : evalPoly (n - 1) q c = 0 := by rw [← hdc]; exact hd
    obtain ⟨q2, hq2raw, -⟩ := division_with_remainder (n - 1) q c
    have hq2 : ∀ x : ℤ, evalPoly (n - 1) q x = (x - c) * evalPoly (n - 1 - 1) q2 x :=
      fun x => by rw [hq2raw x, hqc, add_zero]
    refine ⟨q2, fun x => ?_⟩
    rw [hq' x, hq2 x, show n - 1 - 1 = n - 2 from by omega]
    ring
  · rintro ⟨s, hs⟩
    exact hdouble c s hs

private lemma card_filter_lt {n : ℕ} :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  rw [← Nat.choose_two_right]
  have hpow : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = n.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  apply Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n)))
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_pair (Fin.ne_of_lt hp.2)]⟩
  · intro p hp q hq hpq
    rw [Finset.mem_filter] at hp hq
    obtain ⟨-, hplt⟩ := hp
    obtain ⟨-, hqlt⟩ := hq
    have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := hpq ▸ by simp
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := hpq ▸ by simp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
    · rw [h1, h2] at hplt
      exact absurd hplt (lt_irrefl _)
    · exact Prod.ext h1 h2
    · exfalso
      rw [h1, h2] at hplt
      exact absurd hqlt (not_lt.mpr (le_of_lt hplt))
    · rw [h1, h2] at hplt
      exact absurd hplt (lt_irrefl _)
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨-, hc⟩ := hs
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨(i, j), by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩, rfl⟩
    · exact ⟨(j, i), by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩,
        by rw [Finset.pair_comm]⟩

/-- The product over unordered pairs, summed over both orders. -/
private lemma prod_offDiag_sq {n : ℕ} (x : Fin n → ℤ) :
    (∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (x p.1 - x p.2))
      = (-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2 := by
  classical
  have hsum : (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
    rw [show (∑ i : Fin n, (Finset.Ioi i).card) = ∑ i : Fin n, (n - 1 - i : ℕ) from by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.card_Ioi]]
    rw [Finset.sum_fin_eq_sum_range]
    have hrw : ∀ x ∈ Finset.range n,
        (if h : x < n then n - 1 - x else 0) = (n - 1 - x) := by
      intro x hx
      rw [dif_pos (Finset.mem_range.mp hx)]
    rw [Finset.sum_congr rfl hrw]
    rw [Finset.sum_range_reflect (fun x => x) n, Finset.sum_range_id]
  have hfil : (Finset.univ : Finset (Fin n)).offDiag
      = ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2))
        ∪ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)) := by
    ext p
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_offDiag]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
    · rintro (h | h)
      · exact h.ne
      · exact h.ne'
  have hdisj : Disjoint ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2))
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    exact absurd hp1.2 (not_lt.mpr (le_of_lt hp2.2))
  have hlt : (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
        (x p.1 - x p.2))
      = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
    rw [Finset.prod_finset_product' (r := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2))
      (s := Finset.univ) (t := fun i => Finset.Ioi i) (f := fun i j => (x i - x j))
      (h := fun p => by
        rw [Finset.mem_filter, Finset.mem_Ioi]
        simp only [Finset.mem_univ, true_and])]
  have hright : (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1),
        (x p.1 - x p.2))
      = (-1) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
    rw [Finset.prod_finset_product_right' (r := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1))
      (s := Finset.univ) (t := fun j => Finset.Ioi j) (f := fun i j => (x i - x j))
      (h := fun p => by
        rw [Finset.mem_filter, Finset.mem_Ioi]
        simp only [Finset.mem_univ, true_and])]
    rw [show (∏ j : Fin n, ∏ i ∈ Finset.Ioi j, (x i - x j))
        = ∏ j : Fin n, ∏ i ∈ Finset.Ioi j, (-(x j - x i)) from by
      apply Finset.prod_congr rfl
      intro j _
      apply Finset.prod_congr rfl
      intro i _
      ring]
    rw [show (∏ j : Fin n, ∏ i ∈ Finset.Ioi j, (-(x j - x i)))
        = ∏ j : Fin n, ((-1 : ℤ) ^ (Finset.Ioi j).card * ∏ i ∈ Finset.Ioi j, (x j - x i)) from by
      apply Finset.prod_congr rfl
      intro j _
      rw [show (∏ i ∈ Finset.Ioi j, (-(x j - x i)))
          = ∏ i ∈ Finset.Ioi j, -(fun i => (x j - x i)) i from rfl]
      rw [Finset.prod_neg]]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have hPV : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j))
      = (-1) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
    rw [show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j))
        = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-(x j - x i)) from by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      ring]
    rw [show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (-(x j - x i)))
        = ∏ i : Fin n, ((-1 : ℤ) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (x j - x i)) from by
      apply Finset.prod_congr rfl
      intro i _
      rw [show (∏ j ∈ Finset.Ioi i, (-(x j - x i)))
          = ∏ j ∈ Finset.Ioi i, -(fun j => (x j - x i)) j from rfl]
      rw [Finset.prod_neg]]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have hsq : (-1 : ℤ) ^ (n * (n - 1) / 2) * (-1) ^ (n * (n - 1) / 2) = 1 := by
    rw [← pow_add, show n * (n - 1) / 2 + n * (n - 1) / 2 = 2 * (n * (n - 1) / 2) by ring,
      pow_mul]
    norm_num
  rw [hfil, Finset.prod_union hdisj, hlt, hright, hPV]
  have key : ((-1 : ℤ) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
        ((-1) ^ (n * (n - 1) / 2) * ((-1) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)))
      = (-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2
        * ((-1) ^ (n * (n - 1) / 2) * (-1) ^ (n * (n - 1) / 2)) := by ring
  rw [key, hsq, mul_one]


/-- A `(2n-1)`-square matrix with row `0` equal to `(1,0,…,0,n,0,…,0)` and, for
`i ≠ 0`, the entries `a_{i-j}` for `j ≤ n-2` and `(1-(i-j)) a_{i-j+n-1}` for
`j ≥ n-1` (indices from `0`), read off the coefficients of `f`. -/
def Tmat (n : ℕ) (a : ℕ → ℤ) : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℤ :=
  fun i j =>
    if (i : ℕ) = 0 then
      (if (j : ℕ) = 0 then 1 else if (j : ℕ) = n - 1 then (n : ℤ) else 0)
    else if (j : ℕ) ≤ n - 2 then coeffOf a n ((i : ℤ) - (j : ℤ))
    else (1 - (((i : ℕ) : ℤ) - (j : ℕ))) * coeffOf a n ((i : ℤ) - (j : ℤ) + n - 1)

/-- Rational form of the discriminant (item 36): `0` for the zero polynomial,
`c^{-2}` for a nonzero constant `c`, and `(-1)^{n(n-1)/2} det(T(f;n))` otherwise,
where `T(f;n)` is the `(2n-1)`-square matrix `Tmat`. As `ℤ` has no inverses, the
constant case is valued in `ℚ` (the book works with numbers). -/
noncomputable def discriminantQ (n : ℕ) (a : ℕ → ℤ) : ℚ :=
  if n = 0 then
    (if a 0 = 0 then 0 else ((a 0 : ℚ))⁻¹ ^ 2)
  else ((-1) ^ (n * (n - 1) / 2) * (Tmat n a).det : ℤ)

/-- 36. Definition: the discriminant `(-1)^{n(n-1)/2} det(T(f;n))` over `ℤ`. For `n = 0`,
`Tmat 0` is the `0 × 0` matrix with determinant `1`, so `discriminant 0 a = 1`;
`discriminantQ` above carries the book's `0` / `c^{-2}` convention for `n = 0`. -/
noncomputable def discriminant (n : ℕ) (a : ℕ → ℤ) : ℤ :=
  (-1) ^ (n * (n - 1) / 2) * (Tmat n a).det

private lemma coeffOf_polyDeriv (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ) (K : ℤ) :
    coeffOf (polyDeriv n a) (n - 1) K = ((n : ℤ) - K) * coeffOf a n K := by
  rw [coeffOf, coeffOf]
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  by_cases h : 0 ≤ K ∧ K ≤ (n : ℤ)
  · rw [if_pos h]
    have hc : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg h.1
    by_cases hK : K.toNat < n
    · have h2 : 0 ≤ K ∧ K ≤ ((n - 1 : ℕ) : ℤ) := by
        refine ⟨h.1, ?_⟩
        rw [hcast]
        have : (K.toNat : ℤ) < (n : ℤ) := by exact_mod_cast hK
        omega
      rw [if_pos h2]
      show polyDeriv n a K.toNat = _
      rw [polyDeriv, if_pos hK, hc]
    · have hkn : K.toNat = n := by
        have hle : K.toNat ≤ n := by exact_mod_cast (by rw [hc]; exact h.2 : ((K.toNat : ℕ) : ℤ) ≤ (n : ℤ))
        omega
      have hK' : K = (n : ℤ) := by rw [← hc, hkn]
      have h2 : ¬ (0 ≤ K ∧ K ≤ ((n - 1 : ℕ) : ℤ)) := by
        rw [hK', hcast]
        intro hh
        omega
      rw [if_neg h2]
      have hco : coeffOf a n K = a K.toNat := by
        rw [coeffOf, if_pos h]
      rw [hK']
      ring
  · rw [if_neg h]
    have h2 : ¬ (0 ≤ K ∧ K ≤ ((n - 1 : ℕ) : ℤ)) := by
      intro hh
      exact h ⟨hh.1, by rw [hcast] at hh; omega⟩
    rw [if_neg h2]
    ring

/-- Rows `i ≠ 0` of `S(a, a'; n, n-1)` and `Tmat` agree. -/
private lemma sylvester_deriv_row_ne (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ)
    (i : Fin (n - 1 + n)) (hi : (i : ℕ) ≠ 0) (j : Fin (n - 1 + n)) :
    sylvester n (n - 1) a (polyDeriv n a) i j
      = Tmat n a (finCongr (by omega) i) (finCongr (by omega) j) := by
  rw [sylvester, Tmat]
  simp only [finCongr_apply_coe]
  by_cases hj : (j : ℕ) < n - 1
  · rw [if_pos hj, if_neg (by simpa using hi), if_pos (by omega : (j : ℕ) ≤ n - 2)]
  · rw [if_neg hj, if_neg (by simpa using hi), if_neg (by omega : ¬ (j : ℕ) ≤ n - 2)]
    rw [coeffOf_polyDeriv n hn]
    have hsub : (i : ℤ) - ((j : ℤ) - (n - 1 : ℕ)) = (i : ℤ) - (j : ℤ) + n - 1 := by
      have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hcast]
      ring
    rw [hsub]
    ring

/-- Row 0 of the Sylvester matrix `S(a, a'; n, n-1)`. -/
private lemma sylvester_deriv_row_zero (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ) (j : Fin (n - 1 + n)) :
    sylvester n (n - 1) a (polyDeriv n a) ⟨0, by omega⟩ j
      = a 0 * Tmat n a ⟨0, by omega⟩ (finCongr (by omega) j) := by
  rw [sylvester, Tmat]
  simp only [Fin.val_mk, Fin.val_zero, finCongr_apply_coe, zero_sub, if_true]
  push_cast
  have hjm : (j : ℕ) < n - 1 + n := j.isLt
  by_cases hk : (j : ℕ) < n - 1
  · rw [if_pos hk]
    have h4 : coeffOf a n (-(j : ℤ)) = if (j : ℕ) = 0 then a 0 else 0 := by
      by_cases hj0 : (j : ℕ) = 0
      · rw [if_pos hj0]
        have h5 : (0:ℤ) ≤ -(j:ℤ) ∧ -(j:ℤ) ≤ (n:ℤ) := by
          rw [hj0]; simp
        rw [coeffOf, if_pos h5]
        congr 1
        simp [hj0]
      · rw [if_neg hj0]
        apply coeffOf_neg
        omega
    rw [show (0 : ℤ) - (j : ℤ) = -(j : ℤ) by ring, h4]
    by_cases hj0 : (j : ℕ) = 0
    · rw [if_pos hj0, if_pos hj0]
      ring
    · rw [if_neg hj0, if_neg hj0]
      rw [if_neg (by omega : ¬ (j : ℕ) = n - 1)]
      ring
  · rw [if_neg hk]
    have hjge : n - 1 ≤ (j : ℕ) := by omega
    by_cases hje : (j : ℕ) = n - 1
    · rw [if_pos hje]
      have hK : ((n - 1 : ℕ) : ℤ) - (j : ℤ) = 0 := by
        have hjc : ((n - 1 : ℕ) : ℤ) = (j : ℤ) := by rw [hje]
        omega
      rw [show (↑0 : ℤ) - ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) = ((n - 1 : ℕ) : ℤ) - (j : ℤ) by ring, hK]
      rw [coeffOf_nat_zero]
      have hp0 : polyDeriv n a 0 = (n : ℤ) * a 0 := by
        rw [polyDeriv, if_pos (by omega : 0 < n)]
        norm_num
      rw [hp0]
      by_cases hj0 : (j : ℕ) = 0
      · have hn1 : n = 1 := by omega
        rw [if_pos hj0]
        subst hn1
        simp
      · rw [if_neg hj0]
        ring
    · have hjgt : n - 1 < (j : ℕ) := by omega
      rw [if_neg hje, if_neg (by omega : ¬ (j : ℕ) = 0)]
      have hneg' : -((j : ℤ) - ((n - 1 : ℕ) : ℤ)) < 0 := by
        have : ((n - 1 : ℕ) : ℤ) < (j : ℤ) := by exact_mod_cast hjgt
        omega
      rw [show (0:ℤ) - (↑↑j - ↑(n - 1)) = -(↑↑j - ↑(n - 1)) by ring]
      rw [coeffOf_neg _ (n - 1) hneg']
      ring

/-- The Sylvester matrix of `(a, a')` is `Tmat` with row 0 scaled by `a 0`. -/
private lemma sylvester_deriv_eq_updateRow (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ) :
    sylvester n (n - 1) a (polyDeriv n a)
      = (updateRow (Tmat n a) ⟨0, by omega⟩ (fun j => a 0 * Tmat n a ⟨0, by omega⟩ j)).submatrix
          (finCongr (by omega : n - 1 + n = 2 * n - 1)) (finCongr (by omega : n - 1 + n = 2 * n - 1)) := by
  ext i j
  rw [submatrix_apply]
  by_cases hi : (i : ℕ) = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by simpa using hi)
    have hz : finCongr (by omega : n - 1 + n = 2 * n - 1) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext
      simp
    rw [hi0, hz, updateRow_self]
    exact sylvester_deriv_row_zero n hn a j
  · have hine : finCongr (by omega : n - 1 + n = 2 * n - 1) i ≠ ⟨0, by omega⟩ := by
      intro h
      apply hi
      have hval : (finCongr (by omega : n - 1 + n = 2 * n - 1) i : ℕ) = (i : ℕ) := finCongr_apply_coe _ _
      rw [h] at hval
      simpa using hval.symm
    rw [updateRow_ne hine]
    exact sylvester_deriv_row_ne n hn a i hi j

private lemma resultant_deriv_eq (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ) :
    resultant n (n - 1) a (polyDeriv n a) = a 0 * (Tmat n a).det := by
  rw [resultant, sylvester_deriv_eq_updateRow n hn a]
  rw [det_submatrix_equiv_self]
  rw [show (fun j => a 0 * Tmat n a ⟨0, by omega⟩ j) = a 0 • (Tmat n a ⟨0, by omega⟩) from by
    funext j; rw [Pi.smul_apply, smul_eq_mul]]
  rw [det_updateRow_smul, updateRow_eq_self]

private lemma prod_erase_eq_offDiag {n : ℕ} (x : Fin n → ℤ) :
    (∏ i : Fin n, ∏ j ∈ (Finset.univ.erase i), (x i - x j))
      = ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (x p.1 - x p.2) := by
  classical
  have hmid : (∏ i : Fin n, ∏ j ∈ (Finset.univ.erase i), (x i - x j))
      = ∏ i : Fin n, ∏ j : Fin n, (if j ≠ i then (x i - x j) else 1) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [show (∏ j ∈ (Finset.univ.erase i), (x i - x j))
        = ∏ j : Fin n, (if j ≠ i then (x i - x j) else 1) from by
      rw [← Finset.prod_filter]
      rw [Finset.filter_ne']]
  rw [hmid]
  rw [show (∏ i : Fin n, ∏ j : Fin n, (if j ≠ i then (x i - x j) else 1))
      = ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (if p.1 ≠ p.2 then (x p.1 - x p.2) else 1) from by
    rw [← Finset.univ_product_univ]
    rw [Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j = i
    · subst h
      simp
    · rw [if_pos h, if_pos (Ne.symm h)]]
  rw [show (Finset.univ : Finset (Fin n)).offDiag
      = (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) from rfl]
  rw [Finset.prod_filter]

/-- 37. Theorem: for `f(x) = a₀∏(x - x_i)` with `a₀ ≠ 0` and `n ≥ 1`:
(1) `discriminant = a₀^{2n-2} ∏_{i<k}(x_k - x_i)²`; (2) `discriminant = 0` iff two of the
roots `x i` coincide (a multiple root); (3) `det S(f,Df;n,n-1) = (-1)^{n(n-1)/2} a₀ discriminant`;
(4) the discriminant is nonnegative (`0 ≤ discriminant n a`, book part (3)). -/
theorem discriminant_properties (n : ℕ) (a : ℕ → ℤ) (x : Fin n → ℤ) (a0 : ℤ)
    (hf : ∀ z, evalPoly n a z = a0 * ∏ i : Fin n, (z - x i)) (ha0 : a0 ≠ 0) (hn : 1 ≤ n) :
    discriminant n a = a0 ^ (2 * n - 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2 ∧
    (discriminant n a = 0 ↔ ∃ i j : Fin n, i ≠ j ∧ x i = x j) ∧
    resultant n (n - 1) a (polyDeriv n a)
        = (-1) ^ (n * (n - 1) / 2) * a0 * discriminant n a ∧
    0 ≤ discriminant n a := by
  classical
  have ha0' : a 0 = a0 := by
    have h0 : a 0 = (-1) ^ 0 * a0 * ∑ t ∈ (Finset.univ : Finset (Finset (Fin n))),
        if t.card = 0 then ∏ i ∈ t, x i else 0 := (resultant_coefficients n a x a0 hf).1 0 (by omega)
    rw [h0]
    have hsum : (∑ t ∈ (Finset.univ : Finset (Finset (Fin n))), if t.card = 0 then ∏ i ∈ t, x i else 0) = 1 := by
      rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      simp
      · intro b _ hb
        rw [if_neg]
        intro hc
        exact hb (Finset.card_eq_zero.mp hc)
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum]
    ring
  have hf' : ∀ z, evalPoly n a z = a 0 * ∏ i : Fin n, (z - x i) := by
    intro z
    rw [ha0']
    exact hf z
  have hderiv := (deriv_lagrange n a x a0 hf).2
  have hfac := (resultant_factorized n (n - 1) a (polyDeriv n a) x (fun _ => 0)).1 hf'
  have hprodD : (∏ i : Fin n, derivEval n a (x i))
      = a0 ^ n * ∏ i : Fin n, ∏ j ∈ (Finset.univ.erase i), (x i - x j) := by
    rw [show (∏ i : Fin n, derivEval n a (x i))
        = ∏ i : Fin n, a0 * ∏ j ∈ (Finset.univ.erase i), (x i - x j) from
      Finset.prod_congr rfl (fun i _ => hderiv i)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hres2 : resultant n (n - 1) a (polyDeriv n a)
      = a 0 ^ (n - 1) * (a0 ^ n * ∏ i : Fin n, ∏ j ∈ (Finset.univ.erase i), (x i - x j)) := by
    rw [hfac]
    rw [show (∏ i : Fin n, evalPoly (n - 1) (polyDeriv n a) (x i))
        = ∏ i : Fin n, derivEval n a (x i) from by
      apply Finset.prod_congr rfl
      intro i _
      rw [derivEval]]
    rw [hprodD]
  have hsign : (∏ i : Fin n, ∏ j ∈ (Finset.univ.erase i), (x i - x j))
      = (-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2 := by
    rw [prod_erase_eq_offDiag, prod_offDiag_sq]
  have hmat := resultant_deriv_eq n hn a
  have hk : (Tmat n a).det
      = a0 ^ (2 * n - 2) * (-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2 := by
    have h2 : a0 * (Tmat n a).det
        = a0 * (a0 ^ (2 * n - 2) * (-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2) := by
      rw [show a0 * (Tmat n a).det = a 0 * (Tmat n a).det by rw [ha0']]
      rw [← hmat, hres2, hsign, ha0']
      have hpow : a0 ^ (n - 1) * a0 ^ n = a0 * a0 ^ (2 * n - 2) := by
        rw [← pow_add, show (n - 1) + n = (2 * n - 2) + 1 by omega, pow_succ]
        ring
      calc a0 ^ (n - 1) * (a0 ^ n * ((-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2))
          = (a0 ^ (n - 1) * a0 ^ n) * ((-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2) := by ring
        _ = (a0 * a0 ^ (2 * n - 2)) * ((-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2) := by rw [hpow]
        _ = a0 * (a0 ^ (2 * n - 2) * (-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2) := by ring
    exact mul_left_cancel₀ ha0 h2
  have hsq : (-1 : ℤ) ^ (n * (n - 1) / 2) * (-1) ^ (n * (n - 1) / 2) = 1 := by
    rw [← pow_add, show n * (n - 1) / 2 + n * (n - 1) / 2 = 2 * (n * (n - 1) / 2) by ring, pow_mul]
    norm_num
  have hdisc : discriminant n a
      = a0 ^ (2 * n - 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2 := by
    rw [discriminant, hk]
    rw [show (-1 : ℤ) ^ (n * (n - 1) / 2) * (a0 ^ (2 * n - 2) * (-1) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2)
        = a0 ^ (2 * n - 2) * ((-1) ^ (n * (n - 1) / 2) * (-1) ^ (n * (n - 1) / 2)) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2 from by ring]
    rw [hsq, mul_one]
  refine ⟨hdisc, ?_, ?_, ?_⟩
  · rw [hdisc]
    constructor
    · intro h
      have hVz : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h with h1 | h1
        · exact absurd h1 (pow_ne_zero _ ha0)
        · exact h1
      have hV0 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) = 0 :=
        pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hVz
      rw [Finset.prod_eq_zero_iff] at hV0
      obtain ⟨i, hi, h2⟩ := hV0
      rw [Finset.prod_eq_zero_iff] at h2
      obtain ⟨j, hj, h3⟩ := h2
      rw [Finset.mem_Ioi] at hj
      exact ⟨j, i, hj.ne', by omega⟩
    · rintro ⟨i, j, hij, hx⟩
      have hVz : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) = 0 := by
        rcases lt_or_gt_of_ne hij with h | h
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by rw [hx]; ring))
        · exact Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by rw [hx]; ring))
      rw [hVz]
      ring
  · rw [hmat, ha0', hk, hdisc]
    ring
  · rw [hdisc]
    have hpow : a0 ^ (2 * n - 2) = (a0 ^ (n - 1)) ^ 2 := by
      rw [← pow_mul, show (n - 1) * 2 = 2 * n - 2 by omega]
    rw [hpow]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Nonnegativity part of item 37, as a standalone statement. -/
theorem discriminant_nonneg (n : ℕ) (a : ℕ → ℤ) (x : Fin n → ℤ) (a0 : ℤ)
    (hf : ∀ z, evalPoly n a z = a0 * ∏ i : Fin n, (z - x i)) (ha0 : a0 ≠ 0) (hn : 1 ≤ n) :
    0 ≤ discriminant n a :=
  (discriminant_properties n a x a0 hf ha0 hn).2.2.2

private def cv (n : ℕ) (a0 a1 an : ℤ) (K : ℤ) : ℤ :=
  if K = 0 then a0 else if K = (n : ℤ) - 1 then a1 else if K = (n : ℤ) then an else 0

private theorem cv_zero (n : ℕ) (a0 a1 an : ℤ) : cv n a0 a1 an 0 = a0 := by simp [cv]

private theorem cv_nm1 (n : ℕ) (hn : 2 ≤ n) (a0 a1 an : ℤ) :
    cv n a0 a1 an ((n : ℤ) - 1) = a1 := by
  have h1 : (n : ℤ) - 1 ≠ 0 := by omega
  have h2 : (n : ℤ) - 1 ≠ (n : ℤ) := by omega
  simp [cv, h1, h2]

private theorem cv_n (n : ℕ) (hn : 2 ≤ n) (a0 a1 an : ℤ) :
    cv n a0 a1 an (n : ℤ) = an := by
  have h1n : n ≠ 0 := by omega
  have h1 : (n : ℤ) ≠ 0 := by omega
  have h2 : (n : ℤ) ≠ (n : ℤ) - 1 := by omega
  simp [cv, h1, h2, h1n]

private theorem cv_none (n : ℕ) (a0 a1 an : ℤ) (K : ℤ)
    (h0 : K ≠ 0) (h1 : K ≠ (n : ℤ) - 1) (h2 : K ≠ (n : ℤ)) :
    cv n a0 a1 an K = 0 := by
  simp only [cv, if_neg h0, if_neg h1, if_neg h2]

private theorem coeffOf_trinomial (n : ℕ) (hn : 2 ≤ n) (a0 a1 an : ℤ) (a : ℕ → ℤ)
    (ha0 : a 0 = a0) (ha1 : a (n - 1) = a1) (haN : a n = an)
    (hk : ∀ k, k ≠ 0 → k ≠ n - 1 → k ≠ n → a k = 0) (K : ℤ) :
    coeffOf a n K = cv n a0 a1 an K := by
  simp only [cv, coeffOf]
  by_cases hK : 0 ≤ K ∧ K ≤ (n : ℤ)
  · rw [if_pos hK]
    by_cases h1 : K = 0
    · rw [if_pos h1, show K.toNat = 0 by omega, ha0]
    · rw [if_neg h1]
      by_cases h2 : K = (n : ℤ) - 1
      · rw [if_pos h2, show K.toNat = n - 1 by omega, ha1]
      · rw [if_neg h2]
        by_cases h3 : K = (n : ℤ)
        · rw [if_pos h3, show K.toNat = n by omega, haN]
        · rw [if_neg h3]
          exact hk K.toNat (by omega) (by omega) (by omega)
  · rw [if_neg hK, if_neg (by omega : ¬K = 0), if_neg (by omega : ¬K = (n:ℤ)-1),
      if_neg (by omega : ¬K = (n:ℤ))]

private def tval (n : ℕ) (a0 a1 an : ℤ) (r s : ℕ) : ℤ :=
  if r = 0 then (if s = 0 then 1 else if s = n - 1 then (n : ℤ) else 0)
  else if s ≤ n - 2 then cv n a0 a1 an ((r : ℤ) - (s : ℤ))
  else (1 - ((r : ℤ) - (s : ℤ))) * cv n a0 a1 an ((r : ℤ) - (s : ℤ) + (n : ℤ) - 1)

private theorem tmat_apply_nat (n : ℕ) (a : ℕ → ℤ) (i j : Fin (2 * n - 1)) (r s : ℕ)
    (hr : (i : ℕ) = r) (hs : (j : ℕ) = s) :
    Tmat n a i j =
      if r = 0 then (if s = 0 then 1 else if s = n - 1 then (n : ℤ) else 0)
      else if s ≤ n - 2 then coeffOf a n ((r : ℤ) - (s : ℤ))
      else (1 - ((r : ℤ) - (s : ℤ))) * coeffOf a n ((r : ℤ) - (s : ℤ) + n - 1) := by
  simp only [Tmat]
  rw [hr, hs]

private theorem tmat_eq_tval (n : ℕ) (hn : 2 ≤ n) (a0 a1 an : ℤ) (a : ℕ → ℤ)
    (ha0 : a 0 = a0) (ha1 : a (n - 1) = a1) (haN : a n = an)
    (hk : ∀ k, k ≠ 0 → k ≠ n - 1 → k ≠ n → a k = 0)
    (i j : Fin (2 * n - 1)) :
    Tmat n a i j = tval n a0 a1 an (i : ℕ) (j : ℕ) := by
  rw [tmat_apply_nat n a i j (i : ℕ) (j : ℕ) rfl rfl, tval]
  simp only [coeffOf_trinomial n hn a0 a1 an a ha0 ha1 haN hk]

private theorem det_fin_mul_two_of_blockTriangular (m : ℕ)
    (M : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℤ)
    (A B C D : Fin m → ℤ)
    (hBT : ∀ i j : Fin m × Fin 2, (j.1 : ℕ) < (i.1 : ℕ) → M i j = 0)
    (h00 : ∀ k : Fin m, M (k, 0) (k, 0) = A k)
    (h01 : ∀ k : Fin m, M (k, 0) (k, 1) = B k)
    (h10 : ∀ k : Fin m, M (k, 1) (k, 0) = C k)
    (h11 : ∀ k : Fin m, M (k, 1) (k, 1) = D k) :
    M.det = ∏ k : Fin m, (A k * D k - B k * C k) := by
  have hbt : M.BlockTriangular (Prod.fst : Fin m × Fin 2 → Fin m) :=
    fun i j hij => hBT i j hij
  rw [hbt.det_fintype]
  apply Finset.prod_congr rfl
  intro k _
  let e : Fin 2 ≃ {x : Fin m × Fin 2 // (Prod.fst x : Fin m) = k} :=
    { toFun := fun s => ⟨(k, s), rfl⟩
      invFun := fun x => x.1.2
      left_inv := fun s => rfl
      right_inv := by
        rintro ⟨x, hx⟩
        cases x with
        | mk x1 x2 =>
          simp only at hx
          subst hx
          rfl }
  have he := Matrix.det_submatrix_equiv_self e (M.toSquareBlock Prod.fst k)
  rw [Matrix.det_fin_two] at he
  rw [← he]
  have e00 : e 0 = (⟨(k, 0), rfl⟩ : {x : Fin m × Fin 2 // (Prod.fst x : Fin m) = k}) := rfl
  have e01 : e 1 = (⟨(k, 1), rfl⟩ : {x : Fin m × Fin 2 // (Prod.fst x : Fin m) = k}) := rfl
  simp only [Matrix.submatrix_apply, e00, e01]
  show M (k, 0) (k, 0) * M (k, 1) (k, 1) - M (k, 0) (k, 1) * M (k, 1) (k, 0)
      = A k * D k - B k * C k
  rw [h00, h01, h10, h11]

private theorem succAbove_val {n m : ℕ} (hm : m < n + 1) (u : Fin n) :
    ((⟨m, hm⟩ : Fin (n + 1)).succAbove u).val = if (u : ℕ) < m then (u : ℕ) else (u : ℕ) + 1 := by
  by_cases hu : (u : ℕ) < m
  · rw [Fin.succAbove, if_pos]
    · rw [if_pos hu]
      simp
    · simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_mk]
      exact hu
  · rw [Fin.succAbove, if_neg]
    · rw [if_neg hu]
      simp
    · simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_mk]
      omega

private def pairIdx (m : ℕ) (ks : Fin m × Fin 2) : Fin (2 * m) :=
  ⟨if ks.2 = 0 then (ks.1 : ℕ) else m + (ks.1 : ℕ), by
    have hk := ks.1.isLt
    split_ifs <;> omega⟩

private theorem pairIdx_val (m : ℕ) (ks : Fin m × Fin 2) :
    ((pairIdx m ks : Fin (2 * m)) : ℕ) =
      if ks.2 = 0 then (ks.1 : ℕ) else m + (ks.1 : ℕ) := rfl

private def pairInv (m : ℕ) (u : Fin (2 * m)) : Fin m × Fin 2 :=
  if h : (u : ℕ) < m then (⟨(u : ℕ), h⟩, 0)
  else (⟨(u : ℕ) - m, by have := u.isLt; omega⟩, 1)

private theorem pairInv_pairIdx (m : ℕ) (x : Fin m × Fin 2) :
    pairInv m (pairIdx m x) = x := by
  rcases x with ⟨k, s⟩
  have hk := k.isLt
  fin_cases s <;> simp [pairInv, pairIdx_val, show ¬ (m + (k : ℕ)) < m by omega]

private theorem pairIdx_pairInv (m : ℕ) (u : Fin (2 * m)) :
    pairIdx m (pairInv m u) = u := by
  apply Fin.ext
  by_cases hu : (u : ℕ) < m
  · simp [pairInv, pairIdx_val, hu]
  · simp [pairInv, pairIdx_val, hu]
    omega

private def pairEquiv (m : ℕ) : (Fin m × Fin 2) ≃ Fin (2 * m) :=
  ⟨pairIdx m, pairInv m, pairInv_pairIdx m, pairIdx_pairInv m⟩

private theorem pairEquiv_val (m : ℕ) (ks : Fin m × Fin 2) :
    ((pairEquiv m ks : Fin (2 * m)) : ℕ) =
      if ks.2 = 0 then (ks.1 : ℕ) else m + (ks.1 : ℕ) := rfl

private theorem prod_X (l : ℕ) (a0 : ℤ) :
    (∏ k : Fin (l + 1), (if k = 0 then (1 : ℤ) else a0)) = a0 ^ l := by
  rw [Fin.prod_univ_succ]
  simp

private theorem minor1_det (l : ℕ) (a0 a1 an : ℤ)
    (M : Matrix (Fin (2 * (l + 1))) (Fin (2 * (l + 1))) ℤ)
    (hM : ∀ u v : Fin (2 * (l + 1)),
      M u v = tval (l + 2) a0 a1 an
        (if (u : ℕ) < l + 1 then (u : ℕ) else (u : ℕ) + 1) (v : ℕ)) :
    M.det = (- (((l + 2 : ℕ) : ℤ) * an)) ^ (l + 1) * a0 ^ l := by
  have hn2 : 2 ≤ l + 2 := by omega
  let g : Fin (l + 1) × Fin 2 ≃ Fin (2 * (l + 1)) := pairEquiv (l + 1)
  have hg_det : (M.submatrix g g).det = M.det := Matrix.det_submatrix_equiv_self g M
  have hgv (ks : Fin (l + 1) × Fin 2) : ((g ks : Fin (2 * (l + 1))) : ℕ) =
      if ks.2 = 0 then (ks.1 : ℕ) else (l + 1) + (ks.1 : ℕ) := pairEquiv_val (l + 1) ks
  have hentry (x y : Fin (l + 1) × Fin 2) : (M.submatrix g g) x y =
      tval (l + 2) a0 a1 an
        (if x.2 = 0 then (x.1 : ℕ) else (l + 1) + (x.1 : ℕ) + 1)
        (if y.2 = 0 then (y.1 : ℕ) else (l + 1) + (y.1 : ℕ)) := by
    rw [Matrix.submatrix_apply, hM, hgv y]
    have hrow : (if ((g x : Fin (2 * (l + 1))) : ℕ) < l + 1 then ((g x : Fin (2 * (l + 1))) : ℕ)
        else ((g x : Fin (2 * (l + 1))) : ℕ) + 1) =
        (if x.2 = 0 then (x.1 : ℕ) else (l + 1) + (x.1 : ℕ) + 1) := by
      have h1 := hgv x
      by_cases hs : x.2 = 0
      · rw [if_pos hs] at h1
        rw [if_pos hs, h1, if_pos (by have := x.1.isLt; omega : (x.1 : ℕ) < l + 1)]
      · rw [if_neg hs] at h1
        rw [if_neg hs, h1, if_neg (by omega : ¬((l + 1) + (x.1 : ℕ)) < l + 1)]
    rw [hrow]
  let X : Fin (l + 1) → ℤ := fun k => if k = 0 then 1 else a0
  have hblock : (M.submatrix g g).det
      = ∏ k : Fin (l + 1), (X k * 0 - (((l + 2 : ℕ) : ℤ) * X k) * an) := by
    apply det_fin_mul_two_of_blockTriangular
    · rintro ⟨k1, s1⟩ ⟨k2, s2⟩ hij
      rw [hentry]
      dsimp only
      have hk1 := k1.isLt
      have hk2 := k2.isLt
      have hij' : (k2 : ℕ) < (k1 : ℕ) := hij
      by_cases hs1 : s1 = 0
      · rw [if_pos hs1]
        by_cases hs2 : s2 = 0
        · rw [if_pos hs2, tval, if_neg (by omega : ¬ (k1 : ℕ) = 0),
            if_pos (by omega : (k2 : ℕ) ≤ l + 2 - 2),
            cv_none _ _ _ _ _ (by omega) (by omega) (by omega)]
        · rw [if_neg hs2, tval, if_neg (by omega : ¬ (k1 : ℕ) = 0),
            if_neg (by omega : ¬ ((l + 1) + (k2 : ℕ)) ≤ l + 2 - 2),
            cv_none _ _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
      · rw [if_neg hs1]
        by_cases hs2 : s2 = 0
        · rw [if_pos hs2, tval, if_neg (by omega : ¬ ((l + 1) + (k1 : ℕ) + 1) = 0),
            if_pos (by omega : (k2 : ℕ) ≤ l + 2 - 2),
            cv_none _ _ _ _ _ (by omega) (by omega) (by omega)]
        · rw [if_neg hs2, tval, if_neg (by omega : ¬ ((l + 1) + (k1 : ℕ) + 1) = 0),
            if_neg (by omega : ¬ ((l + 1) + (k2 : ℕ)) ≤ l + 2 - 2),
            cv_none _ _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
    · intro k
      rw [hentry]
      simp
      have hk := k.isLt
      by_cases hk0 : k = 0
      · have hkv : (k : ℕ) = 0 := congrArg Fin.val hk0
        rw [tval, if_pos hkv]
        rw [if_pos hkv]
        simp [X, hk0]
      · have hkv : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        rw [tval, if_neg hkv, if_pos (by omega : (k : ℕ) ≤ l + 2 - 2)]
        rw [sub_self, cv_zero]
        simp [X, hk0]
    · intro k
      rw [hentry]
      simp
      have hk := k.isLt
      by_cases hk0 : k = 0
      · have hkv : (k : ℕ) = 0 := congrArg Fin.val hk0
        rw [tval, if_pos hkv]
        rw [if_neg (by omega : ¬ ((l + 1) + (k : ℕ)) = 0),
          if_pos (by omega : ((l + 1) + (k : ℕ)) = l + 2 - 1)]
        simp [X, hk0]
      · have hkv : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        rw [tval, if_neg hkv, if_neg (by omega : ¬ ((l + 1) + (k : ℕ)) ≤ l + 2 - 2)]
        rw [show ((k : ℤ)) - (((l + 1) + (k : ℕ) : ℕ) : ℤ) + ((l + 2 : ℕ) : ℤ) - 1 = 0 by
          push_cast; ring, cv_zero]
        rw [show (1 - ((k : ℤ) - (((l + 1) + (k : ℕ) : ℕ) : ℤ))) = ((l + 2 : ℕ) : ℤ) by
          push_cast; ring]
        simp [X, hk0]
    · intro k
      rw [hentry]
      simp
      have hk := k.isLt
      rw [tval, if_neg (by omega : ¬ ((l + 1) + (k : ℕ) + 1) = 0),
        if_pos (by omega : (k : ℕ) ≤ l + 2 - 2)]
      rw [show (((l + 1) + (k : ℕ) + 1 : ℕ) : ℤ) - ((k : ℕ) : ℤ) = ((l + 2 : ℕ) : ℤ) by
        push_cast; ring, cv_n _ hn2]
    · intro k
      rw [hentry]
      simp
      have hk := k.isLt
      rw [tval, if_neg (by omega : ¬ ((l + 1) + (k : ℕ) + 1) = 0),
        if_neg (by omega : ¬ ((l + 1) + (k : ℕ)) ≤ l + 2 - 2)]
      rw [show (((l + 1) + (k : ℕ) + 1 : ℕ) : ℤ) - (((l + 1) + (k : ℕ) : ℕ) : ℤ) + ((l + 2 : ℕ) : ℤ) - 1
          = ((l + 2 : ℕ) : ℤ) by push_cast; ring, cv_n _ hn2]
      rw [show (((l + 1) + (k : ℕ) + 1 : ℕ) : ℤ) - (((l + 1) + (k : ℕ) : ℕ) : ℤ) = 1 by
        push_cast; ring]
      ring
  rw [← hg_det, hblock]
  have hXprod : (∏ k : Fin (l + 1), X k) = a0 ^ l := prod_X l a0
  rw [show (∏ k : Fin (l + 1), (X k * 0 - (((l + 2 : ℕ) : ℤ) * X k) * an))
      = ∏ k : Fin (l + 1), ((- (((l + 2 : ℕ) : ℤ) * an)) * X k) from
    Finset.prod_congr rfl (fun k _ => by ring)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hXprod]

private theorem minor2_det (l : ℕ) (a0 a1 an : ℤ)
    (M : Matrix (Fin (2 * (l + 1))) (Fin (2 * (l + 1))) ℤ)
    (hM : ∀ u v : Fin (2 * (l + 1)),
      M u v = tval (l + 2) a0 a1 an (u : ℕ) (v : ℕ)) :
    M.det = ((1 - ((l + 2 : ℕ) : ℤ)) * a1) ^ (l + 1) * a0 ^ l := by
  have hn : 2 ≤ l + 2 := by omega
  rw [← Matrix.det_transpose M]
  let g : Fin (l + 1) × Fin 2 ≃ Fin (2 * (l + 1)) := pairEquiv (l + 1)
  have hg_det : (Mᵀ.submatrix g g).det = Mᵀ.det := Matrix.det_submatrix_equiv_self g Mᵀ
  have hgv (ks : Fin (l + 1) × Fin 2) : ((g ks : Fin (2 * (l + 1))) : ℕ) =
      if ks.2 = 0 then (ks.1 : ℕ) else (l + 1) + (ks.1 : ℕ) := pairEquiv_val (l + 1) ks
  have hentry (x y : Fin (l + 1) × Fin 2) : (Mᵀ.submatrix g g) x y =
      tval (l + 2) a0 a1 an
        (if y.2 = 0 then (y.1 : ℕ) else (l + 1) + (y.1 : ℕ))
        (if x.2 = 0 then (x.1 : ℕ) else (l + 1) + (x.1 : ℕ)) := by
    rw [Matrix.submatrix_apply]
    show M (g y) (g x) = _
    rw [hM, hgv y, hgv x]
  let X : Fin (l + 1) → ℤ := fun k => if k = 0 then 1 else a0
  have hblock : (Mᵀ.submatrix g g).det
      = ∏ k : Fin (l + 1), (X k * a1 - a1 * (((l + 2 : ℕ) : ℤ) * X k)) := by
    apply det_fin_mul_two_of_blockTriangular
    · rintro ⟨k1, s1⟩ ⟨k2, s2⟩ hij
      rw [hentry]
      dsimp only
      have hk1 := k1.isLt
      have hk2 := k2.isLt
      have hij' : (k2 : ℕ) < (k1 : ℕ) := hij
      by_cases hs1 : s1 = 0
      · rw [if_pos hs1]
        by_cases hs2 : s2 = 0
        · rw [if_pos hs2, tval]
          by_cases hk20 : (k2 : ℕ) = 0
          · rw [if_pos hk20, if_neg (by omega : ¬ (k1 : ℕ) = 0),
              if_neg (by omega : ¬ (k1 : ℕ) = l + 2 - 1)]
          · rw [if_neg hk20, if_pos (by omega : (k1 : ℕ) ≤ l + 2 - 2),
              cv_none _ _ _ _ _ (by omega) (by omega) (by omega)]
        · rw [if_neg hs2, tval, if_neg (by omega : ¬ ((l + 1) + (k2 : ℕ)) = 0),
            if_pos (by omega : (k1 : ℕ) ≤ l + 2 - 2),
            cv_none _ _ _ _ _ (by omega) (by omega) (by omega)]
      · rw [if_neg hs1]
        by_cases hs2 : s2 = 0
        · rw [if_pos hs2, tval]
          by_cases hk20 : (k2 : ℕ) = 0
          · rw [if_pos hk20, if_neg (by omega : ¬ ((l + 1) + (k1 : ℕ)) = 0),
              if_neg (by omega : ¬ ((l + 1) + (k1 : ℕ)) = l + 2 - 1)]
          · rw [if_neg hk20, if_neg (by omega : ¬ ((l + 1) + (k1 : ℕ)) ≤ l + 2 - 2),
              cv_none _ _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
        · rw [if_neg hs2, tval, if_neg (by omega : ¬ ((l + 1) + (k2 : ℕ)) = 0),
            if_neg (by omega : ¬ ((l + 1) + (k1 : ℕ)) ≤ l + 2 - 2),
            cv_none _ _ _ _ _ (by omega) (by omega) (by omega), mul_zero]
    · intro k
      rw [hentry]
      simp
      have hk := k.isLt
      by_cases hk0 : k = 0
      · have hkv : (k : ℕ) = 0 := congrArg Fin.val hk0
        rw [tval, if_pos hkv]
        rw [if_pos hkv]
        simp [X, hk0]
      · have hkv : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        rw [tval, if_neg hkv, if_pos (by omega : (k : ℕ) ≤ l + 2 - 2)]
        rw [sub_self, cv_zero]
        simp [X, hk0]
    · intro k
      rw [hentry]
      simp
      have hk := k.isLt
      rw [tval, if_neg (by omega : ¬ ((l + 1) + (k : ℕ)) = 0),
        if_pos (by omega : (k : ℕ) ≤ l + 2 - 2)]
      rw [show (((l + 1) + (k : ℕ) : ℕ) : ℤ) - ((k : ℕ) : ℤ) = ((l + 2 : ℕ) : ℤ) - 1 by
        push_cast; ring, cv_nm1 _ hn]
    · intro k
      rw [hentry]
      simp
      have hk := k.isLt
      by_cases hk0 : k = 0
      · have hkv : (k : ℕ) = 0 := congrArg Fin.val hk0
        rw [tval, if_pos hkv]
        rw [if_neg (by omega : ¬ ((l + 1) + (k : ℕ)) = 0),
          if_pos (by omega : ((l + 1) + (k : ℕ)) = l + 2 - 1)]
        simp [X, hk0]
      · have hkv : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        rw [tval, if_neg hkv, if_neg (by omega : ¬ ((l + 1) + (k : ℕ)) ≤ l + 2 - 2)]
        rw [show ((k : ℤ)) - (((l + 1) + (k : ℕ) : ℕ) : ℤ) + ((l + 2 : ℕ) : ℤ) - 1 = 0 by
          push_cast; ring, cv_zero]
        rw [show (1 - ((k : ℤ) - (((l + 1) + (k : ℕ) : ℕ) : ℤ))) = ((l + 2 : ℕ) : ℤ) by
          push_cast; ring]
        simp [X, hk0]
    · intro k
      rw [hentry]
      simp
      have hk := k.isLt
      rw [tval, if_neg (by omega : ¬ ((l + 1) + (k : ℕ)) = 0),
        if_neg (by omega : ¬ ((l + 1) + (k : ℕ)) ≤ l + 2 - 2)]
      rw [show (((l + 1) + (k : ℕ) : ℕ) : ℤ) - (((l + 1) + (k : ℕ) : ℕ) : ℤ) + ((l + 2 : ℕ) : ℤ) - 1
          = ((l + 2 : ℕ) : ℤ) - 1 by push_cast; ring, cv_nm1 _ hn]
      rw [show (((l + 1) + (k : ℕ) : ℕ) : ℤ) - (((l + 1) + (k : ℕ) : ℕ) : ℤ) = 0 by
        push_cast; ring]
      ring
  rw [← hg_det, hblock]
  have hXprod : (∏ k : Fin (l + 1), X k) = a0 ^ l := prod_X l a0
  rw [show (∏ k : Fin (l + 1), (X k * a1 - a1 * (((l + 2 : ℕ) : ℤ) * X k)))
      = ∏ k : Fin (l + 1), (((1 - ((l + 2 : ℕ) : ℤ)) * a1) * X k) from
    Finset.prod_congr rfl (fun k _ => by ring)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hXprod]

private theorem tmat_det_trinomial (n : ℕ) (hn : 2 ≤ n) (a0 a1 an : ℤ) (a : ℕ → ℤ)
    (ha0 : a 0 = a0) (ha1 : a (n - 1) = a1) (haN : a n = an)
    (hk : ∀ k, k ≠ 0 → k ≠ n - 1 → k ≠ n → a k = 0) :
    (Tmat n a).det
      = a0 ^ (n - 2) * ((n : ℤ) ^ n * a0 * an ^ (n - 1)
        + (1 - (n : ℤ)) ^ (n - 1) * a1 ^ n) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  have ha1'' : a (l + 1) = a1 := ha1
  have haN' : a (l + 2) = an := haN
  have hk'' : ∀ k, k ≠ 0 → k ≠ l + 1 → k ≠ l + 2 → a k = 0 := hk
  have hN : 2 * (l + 1) + 1 = 2 * (l + 2) - 1 := by omega
  let e0 : Fin (2 * (l + 1) + 1) ≃ Fin (2 * (l + 2) - 1) := finCongr hN
  let T' : Matrix (Fin (2 * (l + 1) + 1)) (Fin (2 * (l + 1) + 1)) ℤ := (Tmat (l + 2) a).submatrix e0 e0
  have hdetT : T'.det = (Tmat (l + 2) a).det := Matrix.det_submatrix_equiv_self e0 (Tmat (l + 2) a)
  let jLast : Fin (2 * (l + 1) + 1) := Fin.last (2 * (l + 1))
  let i1 : Fin (2 * (l + 1) + 1) := ⟨l + 1, by omega⟩
  have he0_val (z : Fin (2 * (l + 1) + 1)) : ((e0 z : Fin (2 * (l + 2) - 1)) : ℕ) = (z : ℕ) := rfl
  have hjLast_val : (jLast : ℕ) = 2 * (l + 1) := rfl
  have hi1_val : (i1 : ℕ) = l + 1 := rfl
  have hjLast_sa : jLast.succAbove = Fin.castSucc := Fin.succAbove_last
  have hcol_entry (i : Fin (2 * (l + 1) + 1)) : T' i jLast =
      tval (l + 2) a0 a1 an (i : ℕ) (2 * (l + 1)) := by
    show Tmat (l + 2) a (e0 i) (e0 jLast) = _
    rw [tmat_eq_tval (l + 2) (by omega) a0 a1 an a ha0 ha1'' haN' hk'']
    rw [he0_val i]
    have hc : ((e0 jLast : Fin (2 * (l + 2) - 1)) : ℕ) = 2 * (l + 1) := by
      rw [he0_val]
      exact hjLast_val
    rw [hc]
  have hi1_ne_jLast : i1 ≠ jLast := by
    intro h
    have h' : (i1 : ℕ) = (jLast : ℕ) := congrArg Fin.val h
    omega
  rw [← hdetT, Matrix.det_succ_column T' jLast]
  have hvanish : ∀ i ∈ (Finset.univ : Finset (Fin (2 * (l + 1) + 1))),
      i ∉ ({i1, jLast} : Finset (Fin (2 * (l + 1) + 1))) →
      (-1) ^ ((i : ℕ) + (jLast : ℕ)) * T' i jLast *
        (T'.submatrix i.succAbove jLast.succAbove).det = 0 := by
    intro i _ hni
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
    have h1 : (i : ℕ) ≠ l + 1 := by
      intro h
      apply hni.1
      apply Fin.ext
      omega
    have h2 : (i : ℕ) ≠ 2 * (l + 1) := by
      intro h
      apply hni.2
      apply Fin.ext
      omega
    have hentry0 : T' i jLast = 0 := by
      rw [hcol_entry]
      have hi_lt := i.isLt
      simp [tval, cv]
      split_ifs <;> omega
    rw [hentry0, mul_zero, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({i1, jLast} : Finset (Fin (2 * (l + 1) + 1))))
    hvanish, Finset.sum_pair hi1_ne_jLast]
  have hM1 : (T'.submatrix i1.succAbove jLast.succAbove).det
      = (- (((l + 2 : ℕ) : ℤ) * an)) ^ (l + 1) * a0 ^ l := by
    apply minor1_det
    intro u v
    show Tmat (l + 2) a (e0 (i1.succAbove u)) (e0 (jLast.succAbove v)) = _
    rw [tmat_eq_tval (l + 2) (by omega) a0 a1 an a ha0 ha1'' haN' hk'']
    have hr : ((e0 (i1.succAbove u) : Fin (2 * (l + 2) - 1)) : ℕ) =
        (if (u : ℕ) < l + 1 then (u : ℕ) else (u : ℕ) + 1) := by
      rw [he0_val]
      exact succAbove_val (by omega : l + 1 < 2 * (l + 1) + 1) u
    have hc : ((e0 (jLast.succAbove v) : Fin (2 * (l + 2) - 1)) : ℕ) = (v : ℕ) := by
      rw [he0_val]
      show (jLast.succAbove v : ℕ) = (v : ℕ)
      rw [hjLast_sa]
      rfl
    rw [hr, hc]
  have hM2 : (T'.submatrix jLast.succAbove jLast.succAbove).det
      = ((1 - ((l + 2 : ℕ) : ℤ)) * a1) ^ (l + 1) * a0 ^ l := by
    apply minor2_det
    intro u v
    show Tmat (l + 2) a (e0 (jLast.succAbove u)) (e0 (jLast.succAbove v)) = _
    rw [tmat_eq_tval (l + 2) (by omega) a0 a1 an a ha0 ha1'' haN' hk'']
    have hr : ((e0 (jLast.succAbove u) : Fin (2 * (l + 2) - 1)) : ℕ) = (u : ℕ) := by
      rw [he0_val]
      show (jLast.succAbove u : ℕ) = (u : ℕ)
      rw [hjLast_sa]
      rfl
    have hc : ((e0 (jLast.succAbove v) : Fin (2 * (l + 2) - 1)) : ℕ) = (v : ℕ) := by
      rw [he0_val]
      show (jLast.succAbove v : ℕ) = (v : ℕ)
      rw [hjLast_sa]
      rfl
    rw [hr, hc]
  have hT1 : T' i1 jLast = ((l + 2 : ℕ) : ℤ) * a0 := by
    rw [hcol_entry]
    have hiv : (i1 : ℕ) = l + 1 := hi1_val
    rw [hiv]
    simp [tval, cv]
    split_ifs <;> first | omega | ring1
  have hT2 : T' jLast jLast = a1 := by
    rw [hcol_entry]
    rw [hjLast_val]
    simp [tval, cv]
    split_ifs <;> omega
  rw [show ((i1 : ℕ) + (jLast : ℕ)) = 3 * (l + 1) by omega,
    show ((jLast : ℕ) + (jLast : ℕ)) = 2 * (2 * (l + 1)) by omega]
  rw [hM1, hM2, hT1, hT2]
  have hs1 : (-1 : ℤ) ^ (3 * (l + 1)) = (-1 : ℤ) ^ (l + 1) := by
    rw [show 3 * (l + 1) = 2 * (l + 1) + (l + 1) by ring, pow_add, pow_mul]
    norm_num
  have hs2 : (-1 : ℤ) ^ (2 * (2 * (l + 1))) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hs1, hs2]
  have hsq : (-1 : ℤ) ^ (l + 1) * (-1 : ℤ) ^ (l + 1) = 1 := by
    rw [← pow_add, show (l + 1) + (l + 1) = 2 * (l + 1) by ring, pow_mul]
    norm_num
  have hpow_n : ((l + 2 : ℕ) : ℤ) ^ (l + 2) = ((l + 2 : ℕ) : ℤ) ^ (l + 1) * ((l + 2 : ℕ) : ℤ) := by
    rw [pow_succ]
  have hpow_a1 : a1 ^ (l + 2) = a1 ^ (l + 1) * a1 := pow_succ a1 (l + 1)
  rw [show (-(((l + 2 : ℕ) : ℤ) * an)) ^ (l + 1)
      = (-1 : ℤ) ^ (l + 1) * (((l + 2 : ℕ) : ℤ) * an) ^ (l + 1) from neg_pow _ _,
    mul_pow (((l + 2 : ℕ) : ℤ)) an (l + 1),
    mul_pow (1 - ((l + 2 : ℕ) : ℤ)) a1 (l + 1),
    hpow_n, hpow_a1]
  rw [show (l + 2) - 1 = l + 1 from rfl, show (l + 2) - 2 = l from rfl]
  set nZ : ℤ := ((l + 2 : ℕ) : ℤ) with hnZ
  set q : ℤ := (-1 : ℤ) ^ (l + 1) with hq
  have hsq' : q * q = 1 := hsq
  linear_combination (nZ * a0 * (nZ ^ (l + 1) * an ^ (l + 1)) * a0 ^ l) * hsq'

/-- 38. Example: for a quadratic `f(x) = a x² + b x + c` with `a ≠ 0` (the formula itself
holds for all integers `a, b, c`), `T(f; 2)` is `!![1, 2, 0; b, b, 2a; c, 0, b]` and
`discriminant 2 a = (-1)^{2(2-1)/2} det T(f;2) = b² - 4ac`. -/
theorem discriminant_quadratic (a b c : ℤ) :
    discriminant 2 (fun k => if k = 0 then a else if k = 1 then b else c) = b ^ 2 - 4 * a * c := by
  rw [discriminant, Matrix.det_fin_three]
  simp [Tmat, coeffOf]
  ring

/-- Item 38 in the rational discriminant `discriminantQ` as well. -/
theorem discriminantQ_quadratic (a b c : ℤ) :
    discriminantQ 2 (fun k => if k = 0 then a else if k = 1 then b else c)
      = (b : ℚ) ^ 2 - 4 * (a : ℚ) * (c : ℚ) := by
  rw [discriminantQ, if_neg (by norm_num)]
  have h' : (-1 : ℤ) ^ (2 * (2 - 1) / 2) * (Tmat 2 (fun k => if k = 0 then a else if k = 1 then b else c)).det
      = b ^ 2 - 4 * a * c := by
    rw [← discriminant_quadratic a b c]
    rfl
  rw [h']
  push_cast
  ring

/-- 39. Example: for `f(x) = a₀ x^n + a_{n-1}x + a_n` (`n ≥ 2`, `a₀ ≠ 0`), the
discriminant is `(-1)^{n(n-1)/2} a₀^{n-2}(n^n a₀ a_n^{n-1} + (1-n)^{n-1}a_{n-1}^n)`.
Equivalently, `(-1)^{n(n-1)/2} discriminant n a` is that closed formula. -/
theorem discriminant_binomial (n : ℕ) (hn : 2 ≤ n) (a0 a1 an : ℤ) (a : ℕ → ℤ)
    (ha0 : a 0 = a0) (ha1 : a (n - 1) = a1) (haN : a n = an)
    (hk : ∀ k, k ≠ 0 → k ≠ n - 1 → k ≠ n → a k = 0) (ha0' : a0 ≠ 0) :
    (-1) ^ (n * (n - 1) / 2) * discriminant n a
      = a0 ^ (n - 2) * ((n : ℤ) ^ n * a0 * an ^ (n - 1) + (1 - (n : ℤ)) ^ (n - 1) * a1 ^ n) := by
  have _ := ha0'
  rw [discriminant]
  have hsq : (-1 : ℤ) ^ (n * (n - 1) / 2) * (-1 : ℤ) ^ (n * (n - 1) / 2) = 1 := by
    rw [← pow_add, show n * (n - 1) / 2 + n * (n - 1) / 2 = 2 * (n * (n - 1) / 2) by ring, pow_mul]
    norm_num
  rw [show (-1 : ℤ) ^ (n * (n - 1) / 2) * ((-1) ^ (n * (n - 1) / 2) * (Tmat n a).det)
      = ((-1 : ℤ) ^ (n * (n - 1) / 2) * (-1 : ℤ) ^ (n * (n - 1) / 2)) * (Tmat n a).det by ring,
    hsq, one_mul]
  exact tmat_det_trinomial n hn a0 a1 an a ha0 ha1 haN hk

/-! ### Resultants of transformed polynomials (items 40–43) -/

private lemma evalPoly_rat_factorization (m : ℕ) (b : ℕ → ℤ) (y : Fin m → ℤ)
    (hg : ∀ t : ℤ, evalPoly m b t = b 0 * ∏ j : Fin m, (t - y j)) :
    ∀ w : ℚ, (∑ k ∈ Finset.range (m + 1), (b k : ℚ) * w ^ (m - k))
      = (b 0 : ℚ) * ∏ j : Fin m, (w - (y j : ℚ)) := by
  intro w
  set P : Polynomial ℤ := ∑ k ∈ Finset.range (m + 1), Polynomial.C (b k) * Polynomial.X ^ (m - k) with hP
  set G : Polynomial ℤ := Polynomial.C (b 0) * ∏ j : Fin m, (Polynomial.X - Polynomial.C (y j)) with hG
  have hPeval : ∀ t : ℤ, P.eval t = evalPoly m b t := by
    intro t
    rw [hP, evalPoly, Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hGeval : ∀ t : ℤ, G.eval t = b 0 * ∏ j : Fin m, (t - y j) := by
    intro t
    rw [hG, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hPG : P = G := by
    apply Polynomial.funext
    intro t
    rw [hPeval, hGeval]
    exact hg t
  have hw := congrArg (fun p : Polynomial ℤ => p.eval₂ (Int.castRingHom ℚ) w) hPG
  have hcast : ∀ n : ℤ, (Int.castRingHom ℚ) n = (n : ℚ) := fun n => rfl
  rw [hP, hG] at hw
  simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_finset_prod, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_sub, hcast] at hw
  exact hw

private lemma rev_sum_rat (m : ℕ) (b : ℕ → ℚ) (z t : ℚ) (ht : t ≠ 0) :
    (∑ k ∈ Finset.range (m + 1), b (m - k) * z ^ k * t ^ (m - k))
      = t ^ m * (∑ k ∈ Finset.range (m + 1), b k * (z / t) ^ (m - k)) := by
  rw [Finset.mul_sum]
  calc (∑ k ∈ Finset.range (m + 1), b (m - k) * z ^ k * t ^ (m - k))
      = ∑ j ∈ Finset.range (m + 1), (fun k => b (m - k) * z ^ k * t ^ (m - k)) (m - j) :=
        (by simpa using (Finset.sum_range_reflect (fun k => b (m - k) * z ^ k * t ^ (m - k)) (m + 1)).symm)
    _ = ∑ j ∈ Finset.range (m + 1), b j * z ^ (m - j) * t ^ j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j ≤ m := by rw [Finset.mem_range] at hj; omega
        dsimp only
        rw [Nat.sub_sub_self hjm]
    _ = ∑ x ∈ Finset.range (m + 1), t ^ m * (b x * (z / t) ^ (m - x)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j ≤ m := by rw [Finset.mem_range] at hj; omega
        rw [div_pow]
        have hpow : t ^ m = t ^ (m - j) * t ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjm]
        rw [hpow]
        field_simp
        ring

private lemma evalPoly_zero_int (n : ℕ) (a : ℕ → ℤ) : evalPoly n a 0 = a n := by
  rw [evalPoly]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hjn
    rw [Finset.mem_range] at hj
    rw [zero_pow (by omega : n - j ≠ 0), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- 40. Theorem: for `f = a₀∏(x - x_i)`, `g = b₀∏(x - y_j)` with `n, m ≥ 1`, `a₀ ≠ 0`, `b₀ ≠ 0`
and parameter `z` (and `r` a number):
(1) if `c` represents `h(x;z,r) = g(z - r x)` (`hc`), then
`det S(f,h;n,m) = a₀^m b₀^n ∏_{i,j} (z - (y_j + r x_i))` over `ℤ`;
(2) if `d` represents `p(x;z) = x^m g(z/x)` (`d k = b (m-k) z^k`, so `d_ℓ = b_{m-ℓ} z^ℓ`), then
`det S(f,p;n,m) = a₀^m b₀^n ∏_{i,j} (z - x_i y_j)` over `ℤ`;
(3) if `e` represents `q(x;z) = g(z x)` (`e k = b_k z^{m-k}`), then when `x_i ≠ 0` for all `i`,
the book's rational formula `det S(f,q;n,m) = (-1)^{mn} a_n^m b₀^n ∏_{i,j} (z - y_j/x_i)` holds over `ℚ`. -/
theorem resultant_transformations (n m : ℕ) (a b : ℕ → ℤ) (x : Fin n → ℤ) (y : Fin m → ℤ)
    (z r : ℤ) (hn : 1 ≤ n) (hm : 1 ≤ m) (ha0 : a 0 ≠ 0) (hb0 : b 0 ≠ 0)
    (hf : ∀ t : ℤ, evalPoly n a t = a 0 * ∏ i : Fin n, (t - x i))
    (hg : ∀ t : ℤ, evalPoly m b t = b 0 * ∏ j : Fin m, (t - y j))
    (c d e : ℕ → ℤ)
    (hc : ∀ t : ℤ, evalPoly m c t = evalPoly m b (z - r * t))
    (hd : ∀ k : ℕ, d k = b (m - k) * z ^ k)
    (he : ∀ k : ℕ, e k = b k * z ^ (m - k)) :
    resultant n m a c = a 0 ^ m * b 0 ^ n * ∏ i : Fin n, ∏ j : Fin m, (z - (y j + r * x i)) ∧
    resultant n m a d = a 0 ^ m * b 0 ^ n * ∏ i : Fin n, ∏ j : Fin m, (z - x i * y j) ∧
    ((∀ i : Fin n, x i ≠ 0) →
      ((resultant n m a e : ℤ) : ℚ) =
        (-1) ^ (m * n) * (a n : ℚ) ^ m * (b 0 : ℚ) ^ n *
          ∏ i : Fin n, ∏ j : Fin m, ((z : ℚ) - (y j : ℚ) / (x i : ℚ))) := by
  have _ : 1 ≤ n ∧ 1 ≤ m ∧ a 0 ≠ 0 ∧ b 0 ≠ 0 := ⟨hn, hm, ha0, hb0⟩
  have hgQ := evalPoly_rat_factorization m b y hg
  have h1 := (resultant_factorized n m a c x y).1 hf
  have h2 := (resultant_factorized n m a d x y).1 hf
  have h3 := (resultant_factorized n m a e x y).1 hf
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    rw [show (∏ i : Fin n, evalPoly m c (x i))
        = ∏ i : Fin n, (b 0 * ∏ j : Fin m, (z - (y j + r * x i))) from by
      apply Finset.prod_congr rfl
      intro i _
      rw [hc, hg]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  · rw [h2]
    have hdval : ∀ t : ℤ, evalPoly m d t = b 0 * ∏ j : Fin m, (z - t * y j) := by
      intro t
      by_cases ht0 : t = 0
      · subst ht0
        rw [evalPoly_zero_int, hd]
        simp
      · have htQ : (t : ℚ) ≠ 0 := by exact_mod_cast ht0
        have hq : (∑ k ∈ Finset.range (m + 1), (d k : ℚ) * (t : ℚ) ^ (m - k))
            = (b 0 : ℚ) * ∏ j : Fin m, ((z : ℚ) - (t : ℚ) * (y j : ℚ)) := by
          rw [show (∑ k ∈ Finset.range (m + 1), (d k : ℚ) * (t : ℚ) ^ (m - k))
              = ∑ k ∈ Finset.range (m + 1), (b (m - k) : ℚ) * (z : ℚ) ^ k * (t : ℚ) ^ (m - k) from by
            apply Finset.sum_congr rfl
            intro k _
            rw [hd]
            push_cast
            ring]
          refine (rev_sum_rat m (fun k => (b k : ℚ)) (z : ℚ) (t : ℚ) htQ).trans ?_
          rw [hgQ ((z : ℚ) / (t : ℚ))]
          have hpowprod : (t : ℚ) ^ m * (∏ j : Fin m, ((z : ℚ) / (t : ℚ) - (y j : ℚ)))
              = ∏ j : Fin m, (t : ℚ) * ((z : ℚ) / (t : ℚ) - (y j : ℚ)) := by
            rw [show (t : ℚ) ^ m = ∏ _j : Fin m, (t : ℚ) from by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
              ← Finset.prod_mul_distrib]
          calc (t : ℚ) ^ m * ((b 0 : ℚ) * ∏ j : Fin m, ((z : ℚ) / (t : ℚ) - (y j : ℚ)))
              = (b 0 : ℚ) * ((t : ℚ) ^ m * ∏ j : Fin m, ((z : ℚ) / (t : ℚ) - (y j : ℚ))) := by ring
            _ = (b 0 : ℚ) * ∏ j : Fin m, ((z : ℚ) - (t : ℚ) * (y j : ℚ)) := by
              rw [hpowprod]
              congr 1
              apply Finset.prod_congr rfl
              intro j _
              field_simp
        have hQ : (∑ k ∈ Finset.range (m + 1), (d k : ℚ) * (t : ℚ) ^ (m - k)) = ((evalPoly m d t : ℤ) : ℚ) := by
          rw [evalPoly]
          push_cast
          rfl
        rw [hQ] at hq
        exact_mod_cast hq
    rw [show (∏ i : Fin n, evalPoly m d (x i))
        = ∏ i : Fin n, (b 0 * ∏ j : Fin m, (z - x i * y j)) from
      Finset.prod_congr rfl (fun i _ => hdval (x i))]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  · intro hx
    have heval : ∀ t : ℤ, evalPoly m e t = evalPoly m b (z * t) := by
      intro t
      rw [evalPoly, evalPoly]
      apply Finset.sum_congr rfl
      intro k _
      rw [he, mul_pow]
      ring
    have h3int : resultant n m a e
        = a 0 ^ m * b 0 ^ n * ∏ i : Fin n, ∏ j : Fin m, (z * x i - y j) := by
      rw [h3]
      rw [show (∏ i : Fin n, evalPoly m e (x i))
          = ∏ i : Fin n, (b 0 * ∏ j : Fin m, (z * x i - y j)) from by
        apply Finset.prod_congr rfl
        intro i _
        rw [heval, hg]]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
    have han : (a n : ℚ) = (a 0 : ℚ) * (-1 : ℚ) ^ n * ∏ i : Fin n, (x i : ℚ) := by
      have h0 := hf 0
      rw [evalPoly_zero_int] at h0
      have h0q := congrArg (Int.cast : ℤ → ℚ) h0
      push_cast at h0q
      rw [h0q]
      have hsign : (∏ i : Fin n, (0 - (x i : ℚ))) = (-1 : ℚ) ^ n * ∏ i : Fin n, (x i : ℚ) := by
        rw [show (∏ i : Fin n, (0 - (x i : ℚ))) = ∏ i : Fin n, ((-1 : ℚ) * (x i : ℚ)) from by
          apply Finset.prod_congr rfl; intro i _; ring,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hsign]
      ring
    have h3q := congrArg (Int.cast : ℤ → ℚ) h3int
    push_cast at h3q
    rw [h3q]
    have hinner : (∏ i : Fin n, ∏ j : Fin m, ((z : ℚ) * (x i : ℚ) - (y j : ℚ)))
        = (∏ i : Fin n, (x i : ℚ)) ^ m *
          (∏ i : Fin n, ∏ j : Fin m, ((z : ℚ) - (y j : ℚ) / (x i : ℚ))) := by
      have hrow : ∀ i : Fin n, (∏ j : Fin m, ((z : ℚ) * (x i : ℚ) - (y j : ℚ)))
          = (x i : ℚ) ^ m * ∏ j : Fin m, ((z : ℚ) - (y j : ℚ) / (x i : ℚ)) := by
        intro i
        rw [show ((x i : ℚ) ^ m) = ∏ _j : Fin m, (x i : ℚ) from by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        have hxi : (x i : ℚ) ≠ 0 := by exact_mod_cast hx i
        field_simp
      calc (∏ i : Fin n, ∏ j : Fin m, ((z : ℚ) * (x i : ℚ) - (y j : ℚ)))
          = ∏ i : Fin n, ((x i : ℚ) ^ m * ∏ j : Fin m, ((z : ℚ) - (y j : ℚ) / (x i : ℚ))) :=
            Finset.prod_congr rfl (fun i _ => hrow i)
        _ = (∏ i : Fin n, (x i : ℚ) ^ m) *
              (∏ i : Fin n, ∏ j : Fin m, ((z : ℚ) - (y j : ℚ) / (x i : ℚ))) :=
            Finset.prod_mul_distrib
        _ = _ := by rw [Finset.prod_pow]
    rw [hinner, han]
    have hmul : ((a 0 : ℚ) * (-1 : ℚ) ^ n * ∏ i : Fin n, (x i : ℚ)) ^ m
        = (a 0 : ℚ) ^ m * (-1 : ℚ) ^ (n * m) * (∏ i : Fin n, (x i : ℚ)) ^ m := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have hcancel : (-1 : ℚ) ^ (m * n) * (-1 : ℚ) ^ (n * m) = 1 := by
      rw [← pow_add, show m * n + n * m = 2 * (m * n) from by ring, pow_mul]
      norm_num
    rw [hmul]
    symm
    calc (-1 : ℚ) ^ (m * n) *
            ((a 0 : ℚ) ^ m * (-1 : ℚ) ^ (n * m) * (∏ i : Fin n, (x i : ℚ)) ^ m) *
            (b 0 : ℚ) ^ n * (∏ i : Fin n, ∏ j : Fin m, ((z : ℚ) - (y j : ℚ) / (x i : ℚ)))
        = ((-1 : ℚ) ^ (m * n) * (-1 : ℚ) ^ (n * m)) *
            ((a 0 : ℚ) ^ m * (b 0 : ℚ) ^ n * (∏ i : Fin n, (x i : ℚ)) ^ m *
              ∏ i : Fin n, ∏ j : Fin m, ((z : ℚ) - (y j : ℚ) / (x i : ℚ))) := by ring
      _ = _ := by rw [hcancel, one_mul]; ring

private lemma det_four_explicit (A B C D E F G H I J K L M N O P : ℤ) :
    (!![A, B, C, D; E, F, G, H; I, J, K, L; M, N, O, P] : Matrix (Fin 4) (Fin 4) ℤ).det =
      A * (F * (K * P - L * O) - G * (J * P - L * N) + H * (J * O - K * N)) -
      B * (E * (K * P - L * O) - G * (I * P - L * M) + H * (I * O - K * M)) +
      C * (E * (J * P - L * N) - F * (I * P - L * M) + H * (I * N - J * M)) -
      D * (E * (J * O - K * N) - F * (I * O - K * M) + G * (I * N - J * M)) := by
  have e0 : ((!![A, B, C, D; E, F, G, H; I, J, K, L; M, N, O, P] : Matrix (Fin 4) (Fin 4) ℤ).submatrix
      Fin.succ (0 : Fin 4).succAbove) = !![F, G, H; J, K, L; N, O, P] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix_apply]
  have e1 : ((!![A, B, C, D; E, F, G, H; I, J, K, L; M, N, O, P] : Matrix (Fin 4) (Fin 4) ℤ).submatrix
      Fin.succ (1 : Fin 4).succAbove) = !![E, G, H; I, K, L; M, O, P] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix_apply, Fin.succAbove]
  have e2 : ((!![A, B, C, D; E, F, G, H; I, J, K, L; M, N, O, P] : Matrix (Fin 4) (Fin 4) ℤ).submatrix
      Fin.succ (2 : Fin 4).succAbove) = !![E, F, H; I, J, L; M, N, P] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix_apply, Fin.succAbove]
  have e3 : ((!![A, B, C, D; E, F, G, H; I, J, K, L; M, N, O, P] : Matrix (Fin 4) (Fin 4) ℤ).submatrix
      Fin.succ (3 : Fin 4).succAbove) = !![E, F, G; I, J, K; M, N, O] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix_apply, Fin.succAbove]
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, e0, e1, e2, e3, Matrix.det_fin_three]
  simp
  rw [show (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) = -1 from by decide]
  ring

/-- 41. Example: for `f(x) = x² - x - 1` and `g(x) = x² + x + 1`, with
`h(x; z, -1) = g(z + x) = x² + (2z+1)x + (z²+z+1)` and `p(x; z) = x² g(z/x) = x² + z x + z²`,
`det S(f,h;2,2) = z⁴ + 4z³ + 5z² + 2z + 4` and `det S(f,p;2,2) = z⁴ + z³ + 2z² - z + 1`. -/
theorem resultant_example_transform (z : ℤ) :
    resultant 2 2 (fun k => if k = 0 then 1 else if k = 1 then -1 else -1)
        (fun k => if k = 0 then 1 else if k = 1 then 2 * z + 1 else z ^ 2 + z + 1)
        = z ^ 4 + 4 * z ^ 3 + 5 * z ^ 2 + 2 * z + 4 ∧
    resultant 2 2 (fun k => if k = 0 then 1 else if k = 1 then -1 else -1)
        (fun k => if k = 0 then 1 else if k = 1 then z else z ^ 2)
        = z ^ 4 + z ^ 3 + 2 * z ^ 2 - z + 1 := by
  have hS1 : sylvester 2 2 (fun k => if k = 0 then 1 else if k = 1 then -1 else -1)
      (fun k => if k = 0 then 1 else if k = 1 then 2 * z + 1 else z ^ 2 + z + 1) =
      !![1, 0, 1, 0; -1, 1, 2*z+1, 1; -1, -1, z^2+z+1, 2*z+1; 0, -1, 0, z^2+z+1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sylvester, coeffOf]
  have hS2 : sylvester 2 2 (fun k => if k = 0 then 1 else if k = 1 then -1 else -1)
      (fun k => if k = 0 then 1 else if k = 1 then z else z ^ 2) =
      !![1, 0, 1, 0; -1, 1, z, 1; -1, -1, z^2, z; 0, -1, 0, z^2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sylvester, coeffOf]
  constructor
  · rw [resultant, hS1, det_four_explicit]
    ring
  · rw [resultant, hS2, det_four_explicit]
    ring

/-- 42. Theorem: for `f = a₀∏(x - x_i)` (`n ≥ 1`, `a₀ ≠ 0`) and `r(x;z) = u(x) z - v(x)`
represented by `b k = u k * z - v k` of formal degree `m`:
`det S(f,r;n,m) = a₀^m ∏_{i=1}^n (u(x_i) z - v(x_i))` over `ℤ`, and when
`u(x_i) ≠ 0` for all `i`, over `ℚ` it equals
`a₀^m (∏_i u(x_i)) ∏_{i=1}^n (z - v(x_i)/u(x_i))` (whose roots are `v(x_i)/u(x_i)`). -/
theorem resultant_linear_in_z (n m : ℕ) (a u v : ℕ → ℤ) (x : Fin n → ℤ) (z : ℤ)
    (hn : 1 ≤ n) (ha0 : a 0 ≠ 0)
    (hf : ∀ t : ℤ, evalPoly n a t = a 0 * ∏ i : Fin n, (t - x i)) :
    resultant n m a (fun k => u k * z - v k)
        = a 0 ^ m * ∏ i : Fin n, (evalPoly m u (x i) * z - evalPoly m v (x i)) ∧
    ((∀ i : Fin n, evalPoly m u (x i) ≠ 0) →
      ((resultant n m a (fun k => u k * z - v k) : ℤ) : ℚ) =
        (a 0 : ℚ) ^ m * (∏ i : Fin n, (evalPoly m u (x i) : ℚ)) *
          ∏ i : Fin n, ((z : ℚ) - (evalPoly m v (x i) : ℚ) / (evalPoly m u (x i) : ℚ))) := by
  have _ : 1 ≤ n ∧ a 0 ≠ 0 := ⟨hn, ha0⟩
  have h1 := (resultant_factorized n m a (fun k => u k * z - v k) x (fun _ => 0)).1 hf
  have hint : resultant n m a (fun k => u k * z - v k)
      = a 0 ^ m * ∏ i : Fin n, (evalPoly m u (x i) * z - evalPoly m v (x i)) := by
    rw [h1]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [evalPoly, evalPoly, evalPoly, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨hint, ?_⟩
  intro hu
  have hq := congrArg (Int.cast : ℤ → ℚ) hint
  push_cast at hq
  rw [hq]
  have hprod : (∏ i : Fin n, ((evalPoly m u (x i) : ℚ) * (z : ℚ) - (evalPoly m v (x i) : ℚ)))
      = (∏ i : Fin n, (evalPoly m u (x i) : ℚ)) *
        ∏ i : Fin n, ((z : ℚ) - (evalPoly m v (x i) : ℚ) / (evalPoly m u (x i) : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hui : (evalPoly m u (x i) : ℚ) ≠ 0 := by exact_mod_cast hu i
    field_simp
    ring
  rw [hprod, mul_assoc]

/-- 43. Example: for `r(x;z) = z x - 1` (`u(x) = x`, `v(x) = 1`, `m = 1`) and
`f = a₀∏(x - x_i)` (`n ≥ 1`, `a₀ ≠ 0`), for `z ≠ 0` the resultant
`det S(f, z x - 1; n, 1)` (cast to `ℚ`) equals
`(-1)^n z^n f(1/z) = (-1)^n z^n ∑_{k=0}^{n} a_k (1/z)^{n-k}` (equivalently
`a₀ ∏_i (z x_i - 1)`; only `z ≠ 0` is needed). -/
theorem resultant_example_u_x (n : ℕ) (a : ℕ → ℤ) (x : Fin n → ℤ) (z : ℤ)
    (hn : 1 ≤ n) (ha0 : a 0 ≠ 0) (hz : z ≠ 0)
    (hf : ∀ t : ℤ, evalPoly n a t = a 0 * ∏ i : Fin n, (t - x i)) :
    ((resultant n 1 a (fun k => if k = 0 then z else if k = 1 then -1 else 0) : ℤ) : ℚ)
      = (-1 : ℚ) ^ n * (z : ℚ) ^ n *
          ∑ k ∈ Finset.range (n + 1), (a k : ℚ) * ((1 : ℚ) / z) ^ (n - k) := by
  have _ : 1 ≤ n ∧ a 0 ≠ 0 := ⟨hn, ha0⟩
  have hbval : ∀ t : ℤ,
      evalPoly 1 (fun k => if k = 0 then z else if k = 1 then -1 else 0) t = z * t - 1 := by
    intro t
    rw [evalPoly]
    simp [Finset.sum_range_succ]
    ring
  have h1 := (resultant_factorized n 1 a
    (fun k => if k = 0 then z else if k = 1 then -1 else 0) x (fun _ => 0)).1 hf
  have hint : resultant n 1 a (fun k => if k = 0 then z else if k = 1 then -1 else 0)
      = a 0 * ∏ i : Fin n, (z * x i - 1) := by
    rw [h1]
    simp only [pow_one, hbval]
  have hfQ := evalPoly_rat_factorization n a x hf ((1 : ℚ) / z)
  have hq := congrArg (Int.cast : ℤ → ℚ) hint
  push_cast at hq
  rw [hq, hfQ]
  have hzQ : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  have hprod : (∏ i : Fin n, ((z : ℚ) * (x i : ℚ) - 1))
      = (-(z : ℚ)) ^ n * ∏ i : Fin n, ((1 : ℚ) / (z : ℚ) - (x i : ℚ)) := by
    rw [show (-(z : ℚ)) ^ n = ∏ _i : Fin n, (-(z : ℚ)) from by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    field_simp
    ring
  rw [hprod]
  have hneg : (-1 : ℚ) ^ n * (z : ℚ) ^ n = (-(z : ℚ)) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hneg]
  ring

end Det
