import DetLean.Prelude
import DetLean.Chapter.«009_Miscellaneous»
import DetLean.Afterstories.«062_Pfaffians»
import DetLean.Afterstories.«063_Resultants»
import Mathlib

/-!
# Miscellaneous examples

Principal minors and the expansion of `det (A + D)`, powers of matrices and the
characteristic polynomial, antisymmetric matrices and the pfaffian, derivations
and the trace, a Hermitian matrix over the complex numbers, discriminants,
resultants, and Newton's formulas.
-/

namespace Det

open Matrix

/-! ## Principal minors and the determinant of a sum -/

/-- The principal minor of `A` on the index set `s`. -/
def principalMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (s : Finset (Fin n)) : ℤ :=
  (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).det

/-- The sum of the `k × k` principal minors of `A`. -/
def principalMinorSum (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : ℤ :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), principalMinor A s

/-- The square submatrix obtained by deleting the rows and columns of a two-element set,
with the sizes normalized to `n - 2`. -/
def del2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (h : i ≠ j) :
    Matrix (Fin (n - 2)) (Fin (n - 2)) ℤ :=
  (submatrixDel A {i, j} {i, j}).submatrix
    (finCongr (by rw [Finset.card_pair h])) (finCongr (by rw [Finset.card_pair h]))

/-- The rectangular submatrix obtained by deleting rows `i, k` and columns `i, l`,
with the sizes normalized to `n - 2`. -/
def del2RC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i k l : Fin n) (hik : i ≠ k) (hil : i ≠ l) :
    Matrix (Fin (n - 2)) (Fin (n - 2)) ℤ :=
  (submatrixDel A {i, k} {i, l}).submatrix
    (finCongr (by rw [Finset.card_pair hik])) (finCongr (by rw [Finset.card_pair hil]))

/-- 3. Example: for `m ≥ n`, `A` of size `m × n`, `B` of size `n × m` and `k ≤ n`,
the sum of the `k × k` minors of `AB` over the index sets `j₁ < ⋯ < jₖ ≤ m`
equals the sum of the `k × k` minors of `BA` over the index sets `i₁ < ⋯ < iₖ ≤ n`
(the book's identity, proved through the double sum over `i` and `j`). -/
theorem minorSum_mul_comm (m n k : ℕ) (hmn : n ≤ m) (hk : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin m) ℤ) :
    (∑ rows : { rows : Finset (Fin m) // rows.card = k },
        ∑ cols : { cols : Finset (Fin n) // cols.card = k },
          det k (A.submatrix (rows.1.orderEmbOfFin rows.2) (cols.1.orderEmbOfFin cols.2)) *
            det k (B.submatrix (cols.1.orderEmbOfFin cols.2) (rows.1.orderEmbOfFin rows.2)))
      = ∑ cols : { cols : Finset (Fin n) // cols.card = k },
        det k ((B * A).submatrix (cols.1.orderEmbOfFin cols.2) (cols.1.orderEmbOfFin cols.2)) := by
  have hAB : ∀ (rows : Finset (Fin m)) (hr : rows.card = k),
      det k ((A * B).submatrix (rows.orderEmbOfFin hr) (rows.orderEmbOfFin hr))
        = ∑ I : {I : Finset (Fin n) // I.card = k},
            det k (A.submatrix (rows.orderEmbOfFin hr) (I.1.orderEmbOfFin I.2)) *
              det k (B.submatrix (I.1.orderEmbOfFin I.2) (rows.orderEmbOfFin hr)) := by
    intro rows hr
    have h := (binetCauchy n k (B.submatrix (id : Fin n → Fin n) (rows.orderEmbOfFin hr))
      (A.submatrix (rows.orderEmbOfFin hr) (id : Fin n → Fin n))).2.1 hk
    have hprod : (A.submatrix (rows.orderEmbOfFin hr) (id : Fin n → Fin n))
        * (B.submatrix (id : Fin n → Fin n) (rows.orderEmbOfFin hr))
        = (A * B).submatrix (rows.orderEmbOfFin hr) (rows.orderEmbOfFin hr) := by
      ext p q
      rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      rfl
    rw [hprod] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro I _
    rfl
  have hBA : ∀ (cols : Finset (Fin n)) (hc : cols.card = k),
      det k ((B * A).submatrix (cols.orderEmbOfFin hc) (cols.orderEmbOfFin hc))
        = ∑ J : {J : Finset (Fin m) // J.card = k},
            det k (B.submatrix (cols.orderEmbOfFin hc) (J.1.orderEmbOfFin J.2)) *
              det k (A.submatrix (J.1.orderEmbOfFin J.2) (cols.orderEmbOfFin hc)) := by
    intro cols hc
    have h := (binetCauchy m k (A.submatrix (id : Fin m → Fin m) (cols.orderEmbOfFin hc))
      (B.submatrix (cols.orderEmbOfFin hc) (id : Fin m → Fin m))).2.1 (le_trans hk hmn)
    have hprod : (B.submatrix (cols.orderEmbOfFin hc) (id : Fin m → Fin m))
        * (A.submatrix (id : Fin m → Fin m) (cols.orderEmbOfFin hc))
        = (B * A).submatrix (cols.orderEmbOfFin hc) (cols.orderEmbOfFin hc) := by
      ext p q
      rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      rfl
    rw [hprod] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro J _
    rfl
  have key : (∑ rows : { rows : Finset (Fin m) // rows.card = k },
        det k ((A * B).submatrix (rows.1.orderEmbOfFin rows.2) (rows.1.orderEmbOfFin rows.2)))
      = ∑ cols : { cols : Finset (Fin n) // cols.card = k },
        det k ((B * A).submatrix (cols.1.orderEmbOfFin cols.2) (cols.1.orderEmbOfFin cols.2)) := by
    rw [Finset.sum_congr rfl (fun rows _ => hAB rows.1 rows.2)]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))]
    exact Finset.sum_congr rfl (fun cols _ => (hBA cols.1 cols.2).symm)
  exact Eq.trans (Finset.sum_congr rfl (fun rows _ => (hAB rows.1 rows.2).symm)) key

-- rational Weinstein-Aronszajn for nonzero scalar
private lemma rat_wa_ne (m n : ℕ) (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin m) ℚ) (x : ℚ) (hx : x ≠ 0) :
    (x • (1 : Matrix (Fin m) (Fin m) ℚ) + A * B).det
      = x ^ (m - n) * (x • (1 : Matrix (Fin n) (Fin n) ℚ) + B * A).det := by
  have h1 : (x • (1 : Matrix (Fin m) (Fin m) ℚ) + A * B)
      = x • ((1 : Matrix (Fin m) (Fin m) ℚ) + (x⁻¹ • A) * B) := by
    rw [smul_add]
    congr 1
    calc A * B = (x * x⁻¹) • (A * B) := by rw [mul_inv_cancel₀ hx, one_smul]
      _ = x • (x⁻¹ • (A * B)) := by rw [smul_smul]
      _ = x • ((x⁻¹ • A) * B) := by rw [Matrix.smul_mul]
  have h2 : (x • (1 : Matrix (Fin n) (Fin n) ℚ) + B * A)
      = x • ((1 : Matrix (Fin n) (Fin n) ℚ) + B * (x⁻¹ • A)) := by
    rw [smul_add]
    congr 1
    calc B * A = (x * x⁻¹) • (B * A) := by rw [mul_inv_cancel₀ hx, one_smul]
      _ = x • (x⁻¹ • (B * A)) := by rw [smul_smul]
      _ = x • (B * (x⁻¹ • A)) := by rw [Matrix.mul_smul]
  rw [h1, h2, Matrix.det_smul, Matrix.det_smul, Matrix.det_one_add_mul_comm,
    Fintype.card_fin, Fintype.card_fin]
  have : x ^ m = x ^ (m - n) * x ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  rw [this, mul_assoc]

-- rational zero case
private lemma rat_wa_zero (m n : ℕ) (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin m) ℚ) :
    ((0 : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ) + A * B).det
      = (0 : ℚ) ^ (m - n) * ((0 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) + B * A).det := by
  simp only [zero_smul, zero_add]
  rcases Nat.eq_zero_or_pos (m - n) with h0 | h0
  · have he : m = n := by omega
    subst he
    rw [h0, pow_zero, one_mul]
    exact Matrix.det_mul_comm A B
  · rw [zero_pow h0.ne', zero_mul]
    have hrank : (A * B).rank < m := by
      have hr : (A * B).rank ≤ n :=
        le_trans (Matrix.rank_mul_le_left A B) (Matrix.rank_le_width A)
      omega
    by_contra hne
    have hunit : IsUnit (A * B).det := isUnit_iff_ne_zero.mpr hne
    have hfull : (A * B).rank = m := by
      have h1 := Matrix.rank_mul_eq_right_of_isUnit_det (A * B) (1 : Matrix (Fin m) (Fin m) ℚ) hunit
      rw [mul_one] at h1
      rw [h1]
      simp
    omega

private lemma rat_wa (m n : ℕ) (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin m) ℚ) (x : ℚ) :
    (x • (1 : Matrix (Fin m) (Fin m) ℚ) + A * B).det
      = x ^ (m - n) * (x • (1 : Matrix (Fin n) (Fin n) ℚ) + B * A).det := by
  by_cases hx : x = 0
  · subst hx
    exact rat_wa_zero m n hmn A B
  · exact rat_wa_ne m n hmn A B x hx

/-- 4. Example: for the same `A`, `B` and a number `x`,
`det (x I_m + AB) = x^{m-n} det (x I_n + BA)`. -/
theorem det_scalar_add_mul (m n : ℕ) (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin m) ℤ) (x : ℤ) :
    det m (x • (1 : Matrix (Fin m) (Fin m) ℤ) + A * B)
      = x ^ (m - n) * det n (x • (1 : Matrix (Fin n) (Fin n) ℤ) + B * A) := by
  have key := rat_wa m n hmn (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) (x : ℚ)
  have hmap : (x • (1 : Matrix (Fin m) (Fin m) ℤ) + A * B).map (Int.castRingHom ℚ)
      = (x : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ)
        + A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, map_add, map_mul, map_sum, map_one]
    by_cases h : i = j <;> simp [h, smul_eq_mul]
  have hm : ((det m (x • (1 : Matrix (Fin m) (Fin m) ℤ) + A * B) : ℤ) : ℚ)
      = ((x : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ)
          + A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ)).det := by
    rw [show det m _ = (x • (1 : Matrix (Fin m) (Fin m) ℤ) + A * B).det from det_eq_mathlib m _]
    rw [show ((x • (1 : Matrix (Fin m) (Fin m) ℤ) + A * B).det : ℚ)
        = ((x • (1 : Matrix (Fin m) (Fin m) ℤ) + A * B).map fun x => (x : ℚ)).det from
      Int.cast_det _]
    rw [show (x • (1 : Matrix (Fin m) (Fin m) ℤ) + A * B).map (fun x => (x : ℚ))
      = (x : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ)
        + A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) from hmap]
  have hmap' : (x • (1 : Matrix (Fin n) (Fin n) ℤ) + B * A).map (Int.castRingHom ℚ)
      = (x : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)
        + B.map (Int.castRingHom ℚ) * A.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, map_add, map_mul, map_sum, map_one]
    by_cases h : i = j <;> simp [h, smul_eq_mul]
  have hn : ((det n (x • (1 : Matrix (Fin n) (Fin n) ℤ) + B * A) : ℤ) : ℚ)
      = ((x : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)
          + B.map (Int.castRingHom ℚ) * A.map (Int.castRingHom ℚ)).det := by
    rw [show det n _ = (x • (1 : Matrix (Fin n) (Fin n) ℤ) + B * A).det from det_eq_mathlib n _]
    rw [show ((x • (1 : Matrix (Fin n) (Fin n) ℤ) + B * A).det : ℚ)
        = ((x • (1 : Matrix (Fin n) (Fin n) ℤ) + B * A).map fun x => (x : ℚ)).det from
      Int.cast_det _]
    rw [show (x • (1 : Matrix (Fin n) (Fin n) ℤ) + B * A).map (fun x => (x : ℚ))
      = (x : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)
        + B.map (Int.castRingHom ℚ) * A.map (Int.castRingHom ℚ) from hmap']
  have hcast : ((det m (x • (1 : Matrix (Fin m) (Fin m) ℤ) + A * B) : ℤ) : ℚ)
      = ((x ^ (m - n) * det n (x • (1 : Matrix (Fin n) (Fin n) ℤ) + B * A) : ℤ) : ℚ) := by
    push_cast
    rw [hm, hn]
    exact key
  exact_mod_cast hcast

/-- 5. Example: for `C` with `[C]_{i,j} = 1 + aᵢbᵢ` when `i = j` and `aᵢbⱼ` otherwise,
`det C = 1 + b₁a₁ + ⋯ + bₘaₘ`. -/
theorem det_one_add_vecMul (m : ℕ) (a b : Fin m → ℤ) :
    det m (fun i j => if i = j then 1 + a i * b i else a i * b j)
      = 1 + ∑ i : Fin m, b i * a i := by
  have hmat : (fun i j : Fin m => if i = j then 1 + a i * b i else a i * b j)
      = (1 : Matrix (Fin m) (Fin m) ℤ) +
        (Matrix.of (fun i (_ : Fin 1) => a i) * Matrix.of (fun (_ : Fin 1) j => b j)) := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro l _ hl
        exact absurd (Subsingleton.elim l 0) hl
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    · rw [if_neg h, if_neg h, zero_add]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro l _ hl
        exact absurd (Subsingleton.elim l 0) hl
      · intro h0
        exact absurd (Finset.mem_univ _) h0
  rw [hmat]
  rw [show det m ((1 : Matrix (Fin m) (Fin m) ℤ) +
        (Matrix.of (fun i (_ : Fin 1) => a i) * Matrix.of (fun (_ : Fin 1) j => b j)))
      = ((1 : Matrix (Fin m) (Fin m) ℤ) +
        (Matrix.of (fun i (_ : Fin 1) => a i) * Matrix.of (fun (_ : Fin 1) j => b j))).det
      from det_eq_mathlib m _]
  have h1 : ((1 : Matrix (Fin m) (Fin m) ℤ) +
      (Matrix.of (fun i (_ : Fin 1) => a i) * Matrix.of (fun (_ : Fin 1) j => b j))).det
      = ((1 : Matrix (Fin 1) (Fin 1) ℤ) +
        (Matrix.of (fun (_ : Fin 1) j => b j) * Matrix.of (fun i (_ : Fin 1) => a i))).det := by
    rw [← Matrix.det_one_add_mul_comm (Matrix.of (fun i (_ : Fin 1) => a i))
      (Matrix.of (fun (_ : Fin 1) j => b j))]
  rw [h1, Matrix.det_fin_one]
  show (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 +
      (Matrix.of (fun (_ : Fin 1) j => b j) * Matrix.of (fun i (_ : Fin 1) => a i)) 0 0
    = 1 + ∑ i : Fin m, b i * a i
  rw [Matrix.mul_apply]
  simp

/-! ## Powers of matrices and the characteristic polynomial -/

/-- The `m`-th power of a square matrix, defined recursively by `A⁰ = 1`,
`A^{m+1} = Aᵐ A`. -/
noncomputable def matPow {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) : ℕ → Matrix (Fin s) (Fin s) ℤ
  | 0 => 1
  | k + 1 => matPow A k * A

/-- `matPow` is the ordinary matrix power. -/
lemma matPow_eq_pow (s : ℕ) (A : Matrix (Fin s) (Fin s) ℤ) (m : ℕ) :
    matPow A m = A ^ m := by
  induction m with
  | zero => simp [matPow]
  | succ k ih =>
    show matPow A k * A = A ^ (k + 1)
    rw [ih, pow_succ]

/-- 6. Example: `(kA)ᵐ = kᵐ Aᵐ`, `det (Aᵐ) = (det A)ᵐ`, `(Aᵐ)ᵀ = (Aᵀ)ᵐ` and
`adj (Aᵐ) = (adj A)ᵐ`. -/
theorem matPow_properties (s : ℕ) (A : Matrix (Fin s) (Fin s) ℤ) (k : ℤ) (m : ℕ) :
    matPow (k • A) m = k ^ m • matPow A m ∧
    det s (matPow A m) = (det s A) ^ m ∧
    (matPow A m)ᵀ = matPow Aᵀ m ∧
    adjugate s (matPow A m) = matPow (adjugate s A) m := by
  have hmul : ∀ (M : Matrix (Fin s) (Fin s) ℤ) (p : ℕ), M * matPow M p = matPow M p * M := by
    intro M p
    induction p with
    | zero => simp [matPow]
    | succ q ih =>
      show M * (matPow M q * M) = (matPow M q * M) * M
      rw [← mul_assoc, ih]
  have hpow : ∀ mm : ℕ, matPow (k • A) mm = k ^ mm • matPow A mm := by
    intro mm
    induction mm with
    | zero => simp [matPow]
    | succ p ih =>
      show matPow (k • A) p * (k • A) = k ^ (p + 1) • (matPow A p * A)
      rw [ih, Matrix.mul_smul, smul_mul_assoc, smul_smul, pow_succ']
  have hdet : ∀ mm : ℕ, det s (matPow A mm) = (det s A) ^ mm := by
    intro mm
    induction mm with
    | zero =>
      show det s 1 = 1
      rw [show det s (1 : Matrix (Fin s) (Fin s) ℤ) = (1 : Matrix (Fin s) (Fin s) ℤ).det
        from det_eq_mathlib s 1]
      exact Matrix.det_one
    | succ p ih =>
      show det s (matPow A p * A) = (det s A) ^ (p + 1)
      rw [show det s (matPow A p * A) = (matPow A p * A).det from det_eq_mathlib s _,
        Matrix.det_mul, show (matPow A p).det = det s (matPow A p) from (det_eq_mathlib s _).symm,
        ih, show det s A = A.det from det_eq_mathlib s A, pow_succ]
  have hT : ∀ mm : ℕ, (matPow A mm)ᵀ = matPow Aᵀ mm := by
    intro mm
    induction mm with
    | zero =>
      show (1 : Matrix (Fin s) (Fin s) ℤ)ᵀ = 1
      exact Matrix.transpose_one
    | succ p ih =>
      show (matPow A p * A)ᵀ = matPow Aᵀ p * Aᵀ
      rw [Matrix.transpose_mul, ih]
      exact hmul Aᵀ p
  have hadj : ∀ mm : ℕ, adjugate s (matPow A mm) = matPow (adjugate s A) mm := by
    intro mm
    induction mm with
    | zero =>
      show adjugate s 1 = 1
      simp [adjugate]
    | succ p ih =>
      show adjugate s (matPow A p * A) = matPow (adjugate s A) p * adjugate s A
      rw [show adjugate s (matPow A p * A) = (matPow A p * A).adjugate from rfl,
        Matrix.adjugate_mul_distrib,
        show (matPow A p).adjugate = adjugate s (matPow A p) from rfl, ih]
      exact hmul (adjugate s A) p
  exact ⟨hpow m, hdet m, hT m, hadj m⟩

/-- 7. Example: for `n`-square `A`, `B` there are numbers `d₀, …, dₙ` depending on
their entries with `det (xA + B) = ∑ₖ dₖ x^{n-k}`, `d₀ = det A` and `dₙ = det B`. -/
theorem det_scalar_mul_add (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    ∃ d : ℕ → ℤ, (∀ x : ℤ, det n (x • A + B) = ∑ k ∈ Finset.range (n + 1), d k * x ^ (n - k)) ∧
      d 0 = det n A ∧ d n = det n B := by
  classical
  set P : Polynomial ℤ := (Matrix.det ((Polynomial.X : Polynomial ℤ) • A.map Polynomial.C
    + B.map Polynomial.C)) with hPdef
  have hdeg : P.natDegree ≤ n := by
    rw [hPdef]
    simpa using Polynomial.natDegree_det_X_add_C_le A B
  refine ⟨fun k => P.coeff (n - k), ?_, ?_, ?_⟩
  · intro x
    have hmap : (Polynomial.evalRingHom x).mapMatrix ((Polynomial.X : Polynomial ℤ) • A.map Polynomial.C
        + B.map Polynomial.C) = x • A + B := by
      ext i j
      show Polynomial.eval x (Polynomial.X * Polynomial.C (A i j) + Polynomial.C (B i j))
        = (x • A + B) i j
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C, Matrix.add_apply]
      rw [show (x • A) i j = x * A i j from rfl]
    have hev : Polynomial.eval x P = (x • A + B).det := by
      rw [hPdef, ← hmap, ← Polynomial.coe_evalRingHom]
      exact RingHom.map_det _ _
    rw [show det n (x • A + B) = (x • A + B).det from det_eq_mathlib n _]
    rw [← hev, Polynomial.eval_eq_sum_range]
    have hrange : P.natDegree + 1 ≤ n + 1 := by omega
    simp only [Nat.add_one_sub_one]
    have h := Finset.sum_range_reflect (f := fun j => P.coeff j * x ^ j) (n := n + 1)
    rw [show n + 1 - 1 = n by omega] at h
    rw [h]
    exact Finset.sum_subset (Finset.range_mono hrange) (fun i _ hi => by
      rw [Finset.mem_range, not_lt] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul])
  · show P.coeff (n - 0) = det n A
    rw [Nat.sub_zero, hPdef]
    have hc : Polynomial.coeff ((Polynomial.X : Polynomial ℤ) • A.map Polynomial.C
        + B.map Polynomial.C).det (Fintype.card (Fin n)) = A.det :=
      Polynomial.coeff_det_X_add_C_card A B
    rw [Fintype.card_fin] at hc
    rw [hc]
    exact (det_eq_mathlib n A).symm
  · show P.coeff (n - n) = det n B
    rw [Nat.sub_self, hPdef, Polynomial.coeff_det_X_add_C_zero]
    exact (det_eq_mathlib n B).symm

variable {R : Type*} [CommRing R]

lemma compl_iff {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (hfix : ∀ i ∈ S, σ i = i)
    (x : Fin n) : (σ x ∈ Sᶜ ↔ x ∈ Sᶜ) := by
  rw [Finset.mem_compl, Finset.mem_compl]
  have hiff : (x ∈ S ↔ σ x ∈ S) := by
    constructor
    · intro hy
      have h2 : σ x = x := hfix x hy
      rw [h2]
      exact hy
    · intro hy
      have h2 : σ x = x := σ.injective (hfix (σ x) hy)
      rwa [h2] at hy
  exact hiff.symm.not

lemma sign_subtypePerm_eq {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hfix : ∀ i ∈ S, σ i = i) :
    Equiv.Perm.sign (σ.subtypePerm (compl_iff S σ hfix)) = Equiv.Perm.sign σ := by
  have h := @Equiv.Perm.sign_subtypePerm (Fin n) _ _ σ (fun x => x ∈ Sᶜ) _
    (compl_iff S σ hfix)
    (fun x hx => by
      have : x ∉ S := fun h => hx (hfix x h)
      simpa using this)
  have hi : @Subtype.fintype (Fin n) (fun x => x ∈ Sᶜ) (fun x => Finset.decidableMem x Sᶜ)
      (Fin.fintype n) = Finset.Subtype.fintype Sᶜ := Subsingleton.elim _ _
  exact hi ▸ h

/-- The determinant of the complementary principal minor as a sum over its
permutations, with the `-1` signs pulled out. -/
lemma det_compl_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    ((-1) ^ (n - S.card) * (M.submatrix
        (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
        (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))).det)
      = ∑ τ : Equiv.Perm {i // i ∈ Sᶜ},
          ((Equiv.Perm.sign τ : ℤˣ) : R) * ∏ i : {i // i ∈ Sᶜ}, (-M (τ i) i) := by
  have hcard : Sᶜ.card = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  set e : Fin (n - S.card) ≃ {i // i ∈ Sᶜ} := (Sᶜ.orderIsoOfFin hcard).toEquiv with he
  have hsub : (M.submatrix
        (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
        (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])))
      = (Matrix.of (fun (i j : {i // i ∈ Sᶜ}) => M i j)).submatrix e e := by
    funext a b
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
    show M ((Sᶜ.orderEmbOfFin _) a) ((Sᶜ.orderEmbOfFin _) b) = M ((e a).1) ((e b).1)
    have ha : ((Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) a : Fin n)
        = ((e a).1) := congrArg Subtype.val (by show Sᶜ.orderIsoOfFin _ a = e a; rfl)
    have hb : ((Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) b : Fin n)
        = ((e b).1) := congrArg Subtype.val (by show Sᶜ.orderIsoOfFin _ b = e b; rfl)
    rw [ha, hb]
  rw [hsub, Matrix.det_submatrix_equiv_self e, Matrix.det_apply']
  have hcast : (-1 : R) ^ (n - S.card) = (-1) ^ Sᶜ.card := by rw [hcard]
  have hprod : ∀ τ : Equiv.Perm {i // i ∈ Sᶜ},
      (∏ i : {i // i ∈ Sᶜ}, (-M (τ i) i))
        = (-1) ^ Sᶜ.card * ∏ i : {i // i ∈ Sᶜ}, M (τ i) i := by
    intro τ
    rw [show (fun i : {i // i ∈ Sᶜ} => -M (τ i) i) = (fun i => (-1) * M (τ i) i) from by
      funext i; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [hcast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [hprod τ]
  have hM : (∏ i : {i // i ∈ Sᶜ}, Matrix.of (fun (i j : {i // i ∈ Sᶜ}) => M i j) (τ i) i)
      = ∏ i : {i // i ∈ Sᶜ}, M (τ i) i := rfl
  rw [hM, ← mul_assoc, mul_comm ((-1 : R) ^ Sᶜ.card) _, mul_assoc]

/-- Reindexing the fiber over the fixed set by permutations of the complement. -/
lemma reindex_fiber {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    (∑ σ : {σ : Equiv.Perm (Fin n) // ∀ i ∈ S, σ i = i},
        ((Equiv.Perm.sign σ.1 : ℤˣ) : R) * ∏ i : {i // i ∈ Sᶜ}, (-M (σ.1 i.1) i.1))
      = ∑ τ : Equiv.Perm {i // i ∈ Sᶜ},
          ((Equiv.Perm.sign τ : ℤˣ) : R) * ∏ i : {i // i ∈ Sᶜ}, (-M (τ i) i) := by
  apply Finset.sum_bij (fun σ _ => σ.1.subtypePerm (compl_iff S σ.1 σ.2))
  · intro σ _
    exact Finset.mem_univ _
  · intro a _ b _ hab
    apply Subtype.ext
    have hv := congrArg (fun p : Equiv.Perm {i // i ∈ Sᶜ} => fun i : {i // i ∈ Sᶜ} => (p i).1) hab
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ Sᶜ
    · have h1 := congrFun hv ⟨i, hi⟩
      simpa [Equiv.Perm.subtypePerm_apply] using h1
    · rw [show a.1 i = i from a.2 i (by simpa using hi),
        show b.1 i = i from b.2 i (by simpa using hi)]
  · intro b _
    set s : {σ : Equiv.Perm (Fin n) // ∀ i ∈ S, σ i = i} := ⟨b.subtypeCongr 1, fun i hi => by
      have h := Equiv.Perm.subtypeCongr.right_apply b (1 : Equiv.Perm {a // ¬ a ∈ Sᶜ})
        (a := i) (show ¬ (i ∈ Sᶜ) from by simpa using hi)
      rw [h]
      rfl⟩
    refine ⟨s, Finset.mem_univ _, ?_⟩
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have h1 : ((s.1.subtypePerm (compl_iff S s.1 s.2)) i : Fin n) = s.1 i := by
      rw [Equiv.Perm.subtypePerm_apply]
    rw [h1]
    exact Equiv.Perm.subtypeCongr.left_apply b (1 : Equiv.Perm {a // ¬ a ∈ Sᶜ}) (a := i.1) i.2
  · intro σ _
    have hs : ((Equiv.Perm.sign (σ.1.subtypePerm (compl_iff S σ.1 σ.2))) : ℤ)
        = ((Equiv.Perm.sign σ.1 : ℤˣ) : R) := by
      rw [show (Equiv.Perm.sign (σ.1.subtypePerm (compl_iff S σ.1 σ.2)))
          = Equiv.Perm.sign σ.1 from sign_subtypePerm_eq S σ.1 σ.2]
    rw [hs]
    suffices h : (∏ i : {i // i ∈ Sᶜ}, (-M (((σ.1.subtypePerm (compl_iff S σ.1 σ.2)) i).1) i.1))
        = ∏ i : {i // i ∈ Sᶜ}, (-M (σ.1 i.1) i.1) by rw [h]
    apply Finset.prod_congr rfl
    intro i _
    rw [Equiv.Perm.subtypePerm_apply]

/-- For each `S`, the permutations fixing `S` pointwise contribute
`(-1)^(n-|S|)` times the determinant of the complementary principal minor. -/
lemma subgroup_sum_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), if ∀ i ∈ S, σ i = i then
        ((Equiv.Perm.sign σ : ℤˣ) : R) * ∏ i ∈ Sᶜ, (-M (σ i) i) else 0)
      = (-1) ^ (n - S.card) * (M.submatrix
          (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
          (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))).det := by
  rw [det_compl_eq_sum M S]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (s := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ S, σ i = i))
    (p := fun σ => ∀ i ∈ S, σ i = i) (fun x => by simp)]
  rw [show (∑ σ : {σ : Equiv.Perm (Fin n) // ∀ i ∈ S, σ i = i},
        ((Equiv.Perm.sign σ.1 : ℤˣ) : R) * ∏ i ∈ Sᶜ, -M (σ.1 i) i)
      = ∑ σ : {σ : Equiv.Perm (Fin n) // ∀ i ∈ S, σ i = i},
        ((Equiv.Perm.sign σ.1 : ℤˣ) : R) * ∏ i : {i // i ∈ Sᶜ}, -M (σ.1 i.1) i.1 from by
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    exact (Finset.prod_coe_sort Sᶜ (fun i => -M (a.1 i) i)).symm]
  rw [reindex_fiber M S]

/-- The indicator product: `∏_{i ∈ U} [σ i = i]` is `1` if `U ⊆ σ.supportᶜ` and `0` otherwise. -/
lemma prod_fix_indicator {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    (∏ i ∈ U, if σ i = i then (1 : R) else 0) = if U ⊆ σ.supportᶜ then 1 else 0 := by
  by_cases hsub : U ⊆ σ.supportᶜ
  · rw [if_pos hsub]
    apply Finset.prod_eq_one
    intro i hi
    rw [if_pos]
    exact Equiv.Perm.notMem_support.mp (fun h => (Finset.mem_compl.mp (hsub hi)) h)
  · rw [if_neg hsub]
    obtain ⟨i, hi, hix⟩ := Finset.not_subset.mp hsub
    apply Finset.prod_eq_zero hi
    have hne : σ i ≠ i := by
      intro h
      apply hix
      rw [Finset.mem_compl]
      rw [Equiv.Perm.notMem_support]
      exact h
    rw [if_neg hne]

lemma coeff_X_pow_mul_C {m k : ℕ} (p : R) (h : k ≠ m) :
    ((Polynomial.X : Polynomial R) ^ m * Polynomial.C p).coeff k = 0 := by
  rw [show ((Polynomial.X : Polynomial R) ^ m * Polynomial.C p)
      = Polynomial.C p * Polynomial.X ^ m from mul_comm _ _]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg h, mul_zero]

lemma prod_lin_eq_sum {n : ℕ} (b r : Fin n → R) :
    (∏ i : Fin n, ((Polynomial.X : Polynomial R) * Polynomial.C (b i) + Polynomial.C (r i)))
      = ∑ T ∈ Finset.powerset (Finset.univ : Finset (Fin n)),
          (Polynomial.X : Polynomial R) ^ T.card *
            Polynomial.C ((∏ i ∈ T, b i) * ∏ i ∈ Tᶜ, r i) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [show (∏ i ∈ T, (Polynomial.X : Polynomial R) * Polynomial.C (b i))
      = (Polynomial.X : Polynomial R) ^ T.card * Polynomial.C (∏ i ∈ T, b i) from by
    rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]]
  rw [show (∏ i ∈ Finset.univ \ T, Polynomial.C (r i))
      = Polynomial.C (∏ i ∈ Finset.univ \ T, r i) from by rw [map_prod]]
  rw [show (Finset.univ \ T : Finset (Fin n)) = Tᶜ from (Finset.compl_eq_univ_sdiff T).symm]
  rw [show (Polynomial.X : Polynomial R) ^ T.card * Polynomial.C (∏ i ∈ T, b i)
        * Polynomial.C (∏ i ∈ Tᶜ, r i)
      = (Polynomial.X : Polynomial R) ^ T.card * (Polynomial.C (∏ i ∈ T, b i)
        * Polynomial.C (∏ i ∈ Tᶜ, r i)) from by ring]
  rw [← Polynomial.C_mul]

lemma coeff_single {n : ℕ} (r : Fin n → Fin n → R) (σ : Equiv.Perm (Fin n)) (j : ℕ) (hj : j ≤ n) :
    (((Equiv.Perm.sign σ : ℤˣ) : Polynomial R) *
        ∏ i : Fin n, ((Polynomial.X : Polynomial R) * (if σ i = i then 1 else 0)
          + Polynomial.C (r (σ i) i))).coeff (n - j)
      = ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          if Tᶜ ⊆ σ.supportᶜ then
            ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i ∈ T, r (σ i) i
          else 0 := by
  rw [show (((Equiv.Perm.sign σ : ℤˣ) : Polynomial R))
      = Polynomial.C (((Equiv.Perm.sign σ : ℤ) : R)) from rfl]
  rw [Polynomial.coeff_C_mul]
  rw [show (∏ i : Fin n, ((Polynomial.X : Polynomial R) * (if σ i = i then 1 else 0)
        + Polynomial.C (r (σ i) i)))
      = ∏ i : Fin n, ((Polynomial.X : Polynomial R) * Polynomial.C (if σ i = i then 1 else 0)
        + Polynomial.C (r (σ i) i)) from by
    congr 1 with i
    congr 1
    split_ifs <;> simp]
  rw [prod_lin_eq_sum]
  rw [Polynomial.finset_sum_coeff]
  have hsum_eq : (∑ U ∈ (Finset.univ : Finset (Fin n)).powerset,
        (Polynomial.X ^ U.card * Polynomial.C
          ((∏ i ∈ U, if σ i = i then 1 else 0) * ∏ i ∈ Uᶜ, r (σ i) i)).coeff (n - j))
      = ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun U => U.card = n - j),
        (Polynomial.X ^ U.card * Polynomial.C
          ((∏ i ∈ U, if σ i = i then 1 else 0) * ∏ i ∈ Uᶜ, r (σ i) i)).coeff (n - j) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro U _
    by_cases h : U.card = n - j
    · rw [if_pos h]
    · rw [if_neg h]
      exact coeff_X_pow_mul_C _ (Ne.symm h)
  conv_lhs => rw [hsum_eq]
  rw [Finset.mul_sum]
  refine @Finset.sum_bij' (Finset (Fin n)) (Finset (Fin n)) R _ _ _
    (fun U => ((Equiv.Perm.sign σ : ℤˣ) : R) * (Polynomial.X ^ U.card * Polynomial.C
      ((∏ i ∈ U, if σ i = i then 1 else 0) * ∏ i ∈ Uᶜ, r (σ i) i)).coeff (n - j))
    (fun T => if Tᶜ ⊆ σ.supportᶜ then ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i ∈ T, r (σ i) i else 0)
    (fun U _ => Uᶜ) (fun V _ => Vᶜ) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_filter, Finset.mem_powerset] at hU
    obtain ⟨-, hc⟩ := hU
    rw [Finset.mem_powersetCard]
    have hcard : Uᶜ.card = n - U.card := by rw [Finset.card_compl, Fintype.card_fin]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [hcard, hc, Nat.sub_sub_self hj]
  · intro V hV
    rw [Finset.mem_filter, Finset.mem_powerset]
    rw [Finset.mem_powersetCard] at hV
    obtain ⟨-, hc⟩ := hV
    have hcard : Vᶜ.card = n - V.card := by rw [Finset.card_compl, Fintype.card_fin]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [hcard, hc]
  · intro U _
    simp
  · intro V _
    simp
  · intro U hU
    rw [Finset.mem_filter, Finset.mem_powerset] at hU
    obtain ⟨-, hc⟩ := hU
    have hL : ((Polynomial.X : Polynomial R) ^ U.card * Polynomial.C
        ((∏ i ∈ U, if σ i = i then 1 else 0) * ∏ i ∈ Uᶜ, r (σ i) i)).coeff (n - j)
        = (∏ i ∈ U, if σ i = i then 1 else 0) * ∏ i ∈ Uᶜ, r (σ i) i := by
      have hk : n - j = U.card := hc.symm
      rw [hk]
      rw [mul_comm]
      rw [Polynomial.coeff_C_mul]
      rw [Polynomial.coeff_X_pow]
      rw [if_pos rfl, mul_one]
    have hfin : ((Equiv.Perm.sign σ : ℤˣ) : R) * ((∏ i ∈ U, if σ i = i then (1 : R) else 0)
          * ∏ i ∈ Uᶜ, r (σ i) i)
        = (if U ⊆ σ.supportᶜ then ((Equiv.Perm.sign σ : ℤˣ) : R) * ∏ i ∈ Uᶜ, r (σ i) i else 0) := by
      rw [prod_fix_indicator]
      by_cases hsub : U ⊆ σ.supportᶜ
      · rw [if_pos hsub, if_pos hsub]
        ring
      · rw [if_neg hsub, if_neg hsub]
        ring
    have hX : ((Polynomial.X : Polynomial R) ^ U.card * Polynomial.C
        ((∏ i ∈ U, if σ i = i then 1 else 0) * ∏ i ∈ Uᶜ, r (σ i) i)).coeff (n - j)
        = ((∏ i ∈ U, if σ i = i then (1 : R) else 0) * ∏ i ∈ Uᶜ, r (σ i) i) := hL
    show ((Equiv.Perm.sign σ : ℤˣ) : R) * ((Polynomial.X : Polynomial R) ^ U.card * Polynomial.C
        ((∏ i ∈ U, if σ i = i then 1 else 0) * ∏ i ∈ Uᶜ, r (σ i) i)).coeff (n - j)
      = if Uᶜᶜ ⊆ σ.supportᶜ then ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i ∈ Uᶜ, r (σ i) i else 0
    rw [hX]
    conv_rhs => rw [show Uᶜᶜ = U from by simp]
    by_cases h2 : U ⊆ σ.supportᶜ
    · rw [if_pos h2]
      rw [if_pos h2] at hfin
      exact hfin
    · rw [if_neg h2]
      rw [if_neg h2] at hfin
      exact hfin



/-- The coefficient `c_k = (-1)^k ∑_{j₁<…<j_k} det (A{j₁,…,j_k}{j₁,…,j_k})` of the
characteristic polynomial. -/
noncomputable def charCoeff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : ℤ :=
  (-1) ^ k * principalMinorSum n A k

lemma orderEmbOfFin_eq_of_eq {n : ℕ} {S S' : Finset (Fin n)} (hSS : S = S') {a b : ℕ}
    (h : S.card = a) (h' : S'.card = b) (x : Fin a) (y : Fin b) (hxy : (x : ℕ) = (y : ℕ)) :
    (S.orderEmbOfFin h x : Fin n) = (S'.orderEmbOfFin h' y : Fin n) := by
  subst hSS
  have hx : x.1 < (Finset.sort (fun x1 x2 => x1 ≤ x2) S).length := by
    rw [Finset.length_sort]; exact h ▸ x.2
  have hy : y.1 < (Finset.sort (fun x1 x2 => x1 ≤ x2) S).length := by
    rw [Finset.length_sort]; exact h' ▸ y.2
  show (Finset.sort (fun x1 x2 => x1 ≤ x2) S).get ⟨x.1, hx⟩
    = (Finset.sort (fun x1 x2 => x1 ≤ x2) S).get ⟨y.1, hy⟩
  rw [show (⟨x.1, hx⟩ : Fin _) = ⟨y.1, hy⟩ from Fin.ext hxy]

/-- The `Tᶜ`-indexed submatrix determinant equals the `T`-principal minor, at the
exact index types used by `subgroup_sum_eq_det`. -/
lemma principalMinor_compl (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (T : Finset (Fin n)) :
    (A.submatrix ((Tᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
        ((Tᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))).det
      = principalMinor A T := by
  have hTc : (Tᶜ)ᶜ = T := by simp
  have hle : T.card ≤ n := by
    have h := Finset.card_le_card (Finset.subset_univ T)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hc : T.card = n - Tᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.sub_sub_self hle]
  have hmat : A.submatrix ((Tᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
        ((Tᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
      = (A.submatrix (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)).submatrix
          (finCongr hc.symm) (finCongr hc.symm) := by
    have hf : ∀ x : Fin (n - Tᶜ.card),
        (((Tᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) x : Fin n)
          = ((T.orderEmbOfFin rfl) (finCongr hc.symm x) : Fin n) :=
      fun x => orderEmbOfFin_eq_of_eq hTc _ _ x _ rfl
    ext a b
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
    rw [hf a, hf b]
  rw [hmat, Matrix.det_submatrix_equiv_self]
  rfl

/-- The principal minor of a diagonal matrix is the product of its entries on the set. -/
lemma principalMinor_diagonal {n : ℕ} (d : Fin n → ℤ) (S : Finset (Fin n)) :
    principalMinor (Matrix.diagonal d) S = ∏ i ∈ S, d i := by
  unfold principalMinor
  rw [show (Matrix.diagonal d).submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)
      = Matrix.diagonal (fun i => d (S.orderEmbOfFin rfl i)) from by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h]
      rw [if_neg]
      intro hh
      exact h (RelEmbedding.injective _ hh)]
  rw [Matrix.det_diagonal]
  rw [show (∏ i ∈ S, d i) = ∏ i : S, d i from (Finset.prod_coe_sort S (fun i => d i)).symm]
  exact Fintype.prod_equiv (S.orderIsoOfFin rfl).toEquiv (fun i => d ((S.orderEmbOfFin rfl) i))
    (fun i => d i)
    (fun i => by show d ((S.orderEmbOfFin rfl) i) = d ↑((S.orderIsoOfFin rfl) i); rfl)

lemma prod_ite_eq_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (d : Fin n → ℤ) :
    (∏ i ∈ U, if σ i = i then d i else 0) = if U ⊆ σ.supportᶜ then ∏ i ∈ U, d i else 0 := by
  by_cases hsub : U ⊆ σ.supportᶜ
  · rw [if_pos hsub]
    apply Finset.prod_congr rfl
    intro i hi
    rw [if_pos]
    exact Equiv.Perm.notMem_support.mp (fun h => (Finset.mem_compl.mp (hsub hi)) h)
  · rw [if_neg hsub]
    obtain ⟨i, hi, hix⟩ := Finset.not_subset.mp hsub
    apply Finset.prod_eq_zero hi
    have hne : σ i ≠ i := by
      intro h
      apply hix
      rw [Finset.mem_compl, Equiv.Perm.notMem_support]
      exact h
    rw [if_neg hne]

/-- The signed sum over permutations fixing `Tᶜ` is the principal minor on `T`. -/
lemma subgroup_sum_fixes_compl (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (T : Finset (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), if ∀ i ∈ Tᶜ, σ i = i then
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i ∈ T, M (σ i) i else 0)
      = principalMinor M T := by
  have h := subgroup_sum_eq_det M Tᶜ
  have hTc : (Tᶜ)ᶜ = T := by simp
  have hcard : n - Tᶜ.card = T.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.sub_sub_self (by
      have h := Finset.card_le_univ T
      rwa [Fintype.card_fin] at h)
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      (∏ i ∈ (Tᶜ)ᶜ, (-M (σ i) i)) = (-1) ^ T.card * ∏ i ∈ T, M (σ i) i := by
    intro σ
    rw [hTc]
    rw [show (∏ i ∈ T, (-M (σ i) i)) = ∏ i ∈ T, ((-1 : ℤ) * M (σ i) i) from by
      apply Finset.prod_congr rfl
      intro i _
      ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hleft : (∑ σ : Equiv.Perm (Fin n), if ∀ i ∈ Tᶜ, σ i = i then
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i ∈ (Tᶜ)ᶜ, (-M (σ i) i) else 0)
      = (-1) ^ T.card * (∑ σ : Equiv.Perm (Fin n), if ∀ i ∈ Tᶜ, σ i = i then
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i ∈ T, M (σ i) i else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [hprod σ]
    by_cases hc : (∀ i ∈ Tᶜ, σ i = i)
    · rw [if_pos hc, if_pos hc]
      ring
    · rw [if_neg hc, if_neg hc, mul_zero]
  apply mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0))
  rw [← hleft]
  rw [← hcard]
  rw [show M.submatrix ⇑(Tᶜᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
        ⇑(Tᶜᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
      = M.submatrix ⇑(Tᶜᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
        ⇑(Tᶜᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin])) from rfl] at h
  rw [principalMinor_compl] at h
  exact h

/-- 1. Example: for a diagonal `D` with entries `dᵢ`,
`det (A + D) = det D + ∑ₖ ∑_{j₁<…<j_k} det (A{j₁,…,j_k}{j₁,…,j_k}) det (D(…)) + det A`.

The earlier encoding, `det (A + D) = det D +
∑_{k<n-1} (∑_{|S|=k+1} det A{S}{S}) (∑_{|T|=k+1} det D{T}{T}) + det A`, is false:
it pairs minors of equal size instead of complementary size. Counterexample:
`A = [[1,2],[3,4]]`, `D = [[5,0],[0,6]]` gives `det (A + D) = 54`, while the
encoded right-hand side is `30 + 5·11 + (-2) = 83`. -/
theorem det_add_diagonal (n : ℕ) (A D : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hD : ∀ i j, D i j = if i = j then d i else 0) :
    det n (A + D) = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      principalMinor A S * principalMinor D Sᶜ := by
  have hD' : D = Matrix.diagonal d := by
    ext i j
    rw [hD, Matrix.diagonal_apply]
  subst hD'
  rw [show det n (A + Matrix.diagonal d) = (A + Matrix.diagonal d).det from det_eq_mathlib n _]
  rw [show (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      principalMinor A S * principalMinor (Matrix.diagonal d) Sᶜ)
      = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        principalMinor A S * ∏ i ∈ Sᶜ, d i from by
    apply Finset.sum_congr rfl
    intro S _
    rw [principalMinor_diagonal]]
  rw [Matrix.det_apply']
  simp only [Matrix.add_apply]
  calc (∑ σ : Equiv.Perm (Fin n), ↑↑(Equiv.Perm.sign σ) *
        ∏ i : Fin n, (A (σ i) i + (Matrix.diagonal d) (σ i) i))
      = ∑ σ : Equiv.Perm (Fin n), ↑↑(Equiv.Perm.sign σ) *
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
            (∏ i ∈ T, A (σ i) i) * ∏ i ∈ Finset.univ \ T, (Matrix.diagonal d) (σ i) i := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [Finset.prod_add]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
          ↑↑(Equiv.Perm.sign σ) *
            ((∏ i ∈ T, A (σ i) i) * ∏ i ∈ Finset.univ \ T, (Matrix.diagonal d) (σ i) i) := by
        simp only [Finset.mul_sum]
    _ = ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∑ σ : Equiv.Perm (Fin n),
            ↑↑(Equiv.Perm.sign σ) *
              ((∏ i ∈ T, A (σ i) i) * ∏ i ∈ Finset.univ \ T, (Matrix.diagonal d) (σ i) i) :=
        Finset.sum_comm
    _ = ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset,
          principalMinor A T * ∏ i ∈ Tᶜ, d i := by
        apply Finset.sum_congr rfl
        intro T _
        rw [show (∑ σ : Equiv.Perm (Fin n), ↑↑(Equiv.Perm.sign σ) *
              ((∏ i ∈ T, A (σ i) i) * ∏ i ∈ Finset.univ \ T, (Matrix.diagonal d) (σ i) i))
            = (∑ σ : Equiv.Perm (Fin n), if ∀ i ∈ Tᶜ, σ i = i then
                ↑↑(Equiv.Perm.sign σ) * ∏ i ∈ T, A (σ i) i else 0) * ∏ i ∈ Tᶜ, d i from by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro σ _
          rw [show (∏ i ∈ Finset.univ \ T, (Matrix.diagonal d) (σ i) i)
              = ∏ i ∈ Finset.univ \ T, (if σ i = i then d i else 0) from by
            apply Finset.prod_congr rfl
            intro i _
            rw [Matrix.diagonal_apply]
            by_cases h : σ i = i
            · rw [if_pos h, if_pos h]
              rw [h]
            · rw [if_neg h, if_neg h]]
          rw [prod_ite_eq_mul]
          rw [show (Finset.univ \ T : Finset (Fin n)) = Tᶜ from (Finset.compl_eq_univ_sdiff T).symm]
          by_cases hc : Tᶜ ⊆ σ.supportᶜ
          · rw [if_pos hc]
            have hfix : ∀ i ∈ Tᶜ, σ i = i := by
              intro i hi
              by_contra hne
              exact (Finset.mem_compl.mp (hc hi)) (Equiv.Perm.mem_support.mpr hne)
            rw [if_pos hfix]
            ring
          · rw [if_neg hc]
            have hfix : ¬ (∀ i ∈ Tᶜ, σ i = i) := by
              intro hf
              apply hc
              intro i hi
              rw [Finset.mem_compl, Equiv.Perm.notMem_support]
              exact hf i hi
            rw [if_neg hfix]
            ring]
        rw [subgroup_sum_fixes_compl]

/-- The coefficient of `X^(n-j)` in the characteristic polynomial of `A` is
`(-1)^j` times the sum of the `j`-principal minors. -/
lemma charpoly_coeff_charpoly (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (j : ℕ) (hj : j ≤ n) :
    A.charpoly.coeff (n - j) = (-1) ^ j * principalMinorSum n A j := by
  have hchar : A.charpoly = ((Polynomial.X : Polynomial ℤ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℤ))
      - A.map Polynomial.C).det := by
    rw [Matrix.charpoly, Matrix.charmatrix]
    congr 1
    ext i j
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  rw [hchar]
  rw [show ((Polynomial.X : Polynomial ℤ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℤ))
      - A.map Polynomial.C)
      = fun i j => Polynomial.X * (if i = j then 1 else 0) + Polynomial.C (-A i j) from by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.map_apply]
    by_cases h : i = j
    · subst h
      simp only [if_pos rfl]
      rw [sub_eq_add_neg, map_neg]
    · simp only [h, if_false, if_neg h, mul_zero, zero_sub, zero_add]
      rw [map_neg]]
  rw [Matrix.det_apply']
  rw [Polynomial.finset_sum_coeff]
  rw [show (∑ σ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤˣ) : Polynomial ℤ) *
          ∏ i : Fin n, ((Polynomial.X : Polynomial ℤ) * (if σ i = i then 1 else 0)
            + Polynomial.C (-A (σ i) i))).coeff (n - j))
      = ∑ σ : Equiv.Perm (Fin n), ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          if Tᶜ ⊆ σ.supportᶜ then
            ((Equiv.Perm.sign σ : ℤ) : ℤ) * ∏ i ∈ T, (-A (σ i) i) else 0 from
    Finset.sum_congr rfl (fun σ _ => coeff_single (fun i j => -A i j) σ j hj)]
  rw [Finset.sum_comm]
  rw [show (∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∑ σ : Equiv.Perm (Fin n), if Tᶜ ⊆ σ.supportᶜ then
          ((Equiv.Perm.sign σ : ℤ) : ℤ) * ∏ i ∈ T, (-A (σ i) i) else 0)
      = ∑ T ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          (-1) ^ j * principalMinor A T from by
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    obtain ⟨-, hTc⟩ := hT
    have hcond : ∀ σ : Equiv.Perm (Fin n), (Tᶜ ⊆ σ.supportᶜ ↔ ∀ i ∈ Tᶜ, σ i = i) := by
      intro σ
      rw [Finset.subset_iff]
      constructor
      · intro h i hi
        by_contra hne
        exact (Finset.mem_compl.mp (h hi)) (Equiv.Perm.mem_support.mpr hne)
      · intro h i hi
        rw [Finset.mem_compl]
        rw [Equiv.Perm.notMem_support]
        exact h i hi
    have hprod : ∀ σ : Equiv.Perm (Fin n), (∏ i ∈ T, (-A (σ i) i))
        = ∏ i ∈ (Tᶜ)ᶜ, (-A (σ i) i) := by
      intro σ
      rw [show (Tᶜ)ᶜ = T from by simp]
    rw [show (∑ σ : Equiv.Perm (Fin n), if Tᶜ ⊆ σ.supportᶜ then
          ((Equiv.Perm.sign σ : ℤ) : ℤ) * ∏ i ∈ T, (-A (σ i) i) else 0)
        = ∑ σ : Equiv.Perm (Fin n), if ∀ i ∈ Tᶜ, σ i = i then
          ((Equiv.Perm.sign σ : ℤ) : ℤ) * ∏ i ∈ (Tᶜ)ᶜ, (-A (σ i) i) else 0 from by
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hc : Tᶜ ⊆ σ.supportᶜ
      · rw [if_pos hc, if_pos ((hcond σ).mp hc), hprod σ]
      · rw [if_neg hc, if_neg (fun h => hc ((hcond σ).mpr h))]]
    have h := subgroup_sum_eq_det A Tᶜ
    have hexp : n - Tᶜ.card = j := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have h' : (∑ σ : Equiv.Perm (Fin n), if ∀ i ∈ Tᶜ, σ i = i then
          ((Equiv.Perm.sign σ : ℤ) : ℤ) * ∏ i ∈ Tᶜᶜ, (-A (σ i) i) else 0)
        = (-1) ^ j * (A.submatrix
            ((Tᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
            ((Tᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))).det := by
      set D := (A.submatrix
            ((Tᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
            ((Tᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))).det
      have h2 : (-1 : ℤ) ^ (n - Tᶜ.card) * D = (-1 : ℤ) ^ j * D :=
        congrArg (fun m => (-1 : ℤ) ^ m * D) hexp
      exact h.trans h2
    rw [h']
    rw [principalMinor_compl n A T]]
  rw [← Finset.mul_sum]
  rfl


/-- The coefficient `c_k` is the `k`-th coefficient of the characteristic polynomial. -/
lemma charpoly_coeff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (j : ℕ) (hj : j ≤ n) :
    A.charpoly.coeff (n - j) = charCoeff n A j := by
  rw [charCoeff]
  exact charpoly_coeff_charpoly n A j hj

/-- Cayley-Hamilton as a sum of `charCoeff` times matrix powers. -/
lemma charCoeff_sum_matPow_eq_zero (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    ∑ k ∈ Finset.range (n + 1), charCoeff n A k • matPow A (n - k) = 0 := by
  have h := A.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range] at h
  rw [show A.charpoly.natDegree = n from by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]] at h
  rw [← Finset.sum_range_reflect (fun j => A.charpoly.coeff j • A ^ j) (n + 1)] at h
  rw [show (∑ j ∈ Finset.range (n + 1),
        A.charpoly.coeff ((n + 1) - 1 - j) • A ^ ((n + 1) - 1 - j))
      = ∑ k ∈ Finset.range (n + 1), charCoeff n A k • matPow A (n - k) from by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show n + 1 - 1 - k = n - k from by omega]
    rw [charpoly_coeff n A k (by omega)]
    rw [matPow_eq_pow]] at h
  exact h


/-- 8. Example: `det (xI - A) = ∑ₖ cₖ x^{n-k}` with `c₀ = 1` and `cₙ = (-1)ⁿ det A`. -/
theorem det_xI_sub (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    (∀ x : ℤ, det n (x • (1 : Matrix (Fin n) (Fin n) ℤ) - A)
        = ∑ k ∈ Finset.range (n + 1), charCoeff n A k * x ^ (n - k)) ∧
    charCoeff n A 0 = 1 ∧ charCoeff n A n = (-1) ^ n * det n A := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [show det n (x • 1 - A) = (x • (1 : Matrix (Fin n) (Fin n) ℤ) - A).det from det_eq_mathlib n _]
    rw [show (x • (1 : Matrix (Fin n) (Fin n) ℤ) - A) = Matrix.scalar (Fin n) x - A from by
      rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]]
    rw [← Matrix.eval_charpoly A x, Polynomial.eval_eq_sum_range]
    rw [show A.charpoly.natDegree = n from by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]]
    rw [← Finset.sum_range_reflect (fun j => A.charpoly.coeff j * x ^ j) (n + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show n + 1 - 1 - k = n - k from by omega]
    rw [charpoly_coeff n A k (by omega)]
  · rw [charCoeff, pow_zero, one_mul]
    unfold principalMinorSum principalMinor
    rw [show Finset.powersetCard 0 (Finset.univ : Finset (Fin n)) = {∅} from by
      ext s
      simp [Finset.card_eq_zero]]
    simp
  · have h := charpoly_coeff n A n le_rfl
    rw [Nat.sub_self] at h
    rw [← h]
    show A.charpoly.coeff 0 = (-1) ^ n * det n A
    rw [show det n A = A.det from det_eq_mathlib n A]
    have hdet := Matrix.det_eq_sign_charpoly_coeff A
    rw [show Fintype.card (Fin n) = n from Fintype.card_fin n] at hdet
    rw [hdet, ← mul_assoc, ← pow_add, show n + n = 2 * n from by omega, pow_mul]
    norm_num

/-- `adj (-A) = (-1)^(n-1) adj A`, or equivalently `adj A = (-1)^(n-1) • adj (-A)`. -/
lemma adjugate_neg_eq_smul (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    adjugate n A = (-1) ^ (n - 1) • adjugate n (-A) := by
  unfold adjugate
  have h : (-A : Matrix (Fin n) (Fin n) ℤ) = (-1 : ℤ) • A := by
    rw [neg_one_smul]
  rw [h, Matrix.adjugate_smul, show Fintype.card (Fin n) = n from Fintype.card_fin n]
  rw [show (-1 : ℤ) ^ (n - 1) • ((-1) ^ (n - 1) • A.adjugate)
      = ((-1) ^ (n - 1) * (-1) ^ (n - 1)) • A.adjugate from by rw [smul_smul]]
  rw [show (-1 : ℤ) ^ (n - 1) * (-1) ^ (n - 1) = 1 from by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num]
  rw [one_smul]

/-- 2. Example: for a number `x`,
`det (x Iₙ + A) = xⁿ + ∑_{k=1}^{n} x^{n-k} ∑_{j₁<…<j_k} det (A{j₁,…,j_k}{j₁,…,j_k})`. -/
private lemma principalMinor_neg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (s : Finset (Fin n)) :
    principalMinor (-A) s = (-1) ^ s.card * principalMinor A s := by
  unfold principalMinor
  rw [show (-A).submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)
      = -(A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) from by
    ext i j
    simp]
  rw [Matrix.det_neg, Fintype.card_fin]

private lemma principalMinorSum_neg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    principalMinorSum n (-A) k = (-1) ^ k * principalMinorSum n A k := by
  unfold principalMinorSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_powersetCard] at hs
  rw [principalMinor_neg, hs.2]

private lemma principalMinorSum_zero (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    principalMinorSum n A 0 = 1 := by
  unfold principalMinorSum principalMinor
  rw [show Finset.powersetCard 0 (Finset.univ : Finset (Fin n)) = {∅} from by
    ext s
    simp [Finset.card_eq_zero]]
  simp

theorem det_add_scalar (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (x : ℤ) :
    det n (x • (1 : Matrix (Fin n) (Fin n) ℤ) + A) =
      x ^ n + ∑ k ∈ Finset.range n, x ^ (n - (k + 1)) * principalMinorSum n A (k + 1) := by
  have h := (det_xI_sub n (-A)).1 x
  rw [show x • (1 : Matrix (Fin n) (Fin n) ℤ) - (-A)
      = x • (1 : Matrix (Fin n) (Fin n) ℤ) + A from by rw [sub_neg_eq_add]] at h
  rw [h]
  rw [show (∑ k ∈ Finset.range (n + 1), charCoeff n (-A) k * x ^ (n - k))
      = ∑ k ∈ Finset.range (n + 1), principalMinorSum n A k * x ^ (n - k) from by
    apply Finset.sum_congr rfl
    intro k hk
    rw [charCoeff, principalMinorSum_neg]
    rw [show (-1 : ℤ) ^ k * ((-1) ^ k * principalMinorSum n A k) * x ^ (n - k)
        = ((-1 : ℤ) ^ k * (-1) ^ k) * (principalMinorSum n A k * x ^ (n - k)) from by ring]
    rw [show (-1 : ℤ) ^ k * (-1) ^ k = 1 from by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num]
    rw [one_mul]]
  rw [Finset.sum_range_succ']
  rw [principalMinorSum_zero, one_mul, Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring


/-- 9. Theorem: (1) the characteristic polynomial expansion; (2)
`adj (-A) = ∑_{k<n} cₖ A^{n-1-k}` and `adj A = (-1)^{n-1} adj (-A)`; (3) the
Cayley–Hamilton identity `∑ₖ cₖ A^{n-k} = 0`. -/
theorem charCoeff_adjugate_cayley_hamilton (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    adjugate n (-A) = ∑ k ∈ Finset.range n, charCoeff n A k • matPow A (n - 1 - k) ∧
    adjugate n A = (-1) ^ (n - 1) • adjugate n (-A) ∧
    ∑ k ∈ Finset.range (n + 1), charCoeff n A k • matPow A (n - k) = 0 := by
  constructor
  · rcases n with _ | n'
    · exact Subsingleton.elim _ _
    set P : Polynomial (Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℤ) :=
      matPolyEquiv (Matrix.adjugate (Matrix.charmatrix A)) with hPdef
    have hP : P * (Polynomial.X - Polynomial.C A)
        = A.charpoly.map (algebraMap ℤ (Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℤ)) := by
      rw [hPdef]
      have h := Matrix.adjugate_mul (Matrix.charmatrix A)
      have h2 := congrArg matPolyEquiv h
      simp only [map_mul, map_sub, map_one, matPolyEquiv_charmatrix] at h2
      rw [matPolyEquiv_smul_one] at h2
      rw [show (Matrix.charmatrix A).det = A.charpoly from rfl] at h2
      exact h2
    have hrec : ∀ k : ℕ, k < n' + 1 → P.coeff k
        = P.coeff (k + 1) * A + (charCoeff (n' + 1) A (n' - k)) • 1 := by
      intro k hk
      have h := congrArg (fun p => p.coeff (k + 1)) hP
      simp only [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, Polynomial.coeff_map] at h
      rw [Algebra.algebraMap_eq_smul_one] at h
      have h' : P.coeff k = A.charpoly.coeff (k + 1) • 1 + P.coeff (k + 1) * A :=
        (sub_eq_iff_eq_add.mp h)
      have hc : A.charpoly.coeff (k + 1) = charCoeff (n' + 1) A (n' - k) := by
        have hh := charpoly_coeff (n' + 1) A (n' - k) (by omega)
        rwa [show n' + 1 - (n' - k) = k + 1 from by omega] at hh
      rw [hc] at h'
      rw [h']
      exact add_comm _ _
    have hdeg : ∀ (i j : Fin (n' + 1)),
        ((Matrix.adjugate (Matrix.charmatrix A)) i j).natDegree ≤ n' := by
      intro i j
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : Polynomial.natDegree ((-1 : Polynomial ℤ) ^ ((j : ℕ) + (i : ℕ))) = 0 := by
        rw [show (-1 : Polynomial ℤ) ^ ((j : ℕ) + (i : ℕ))
            = Polynomial.C ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ))) from by simp]
        exact Polynomial.natDegree_C _
      rw [h1, Nat.zero_add]
      have hD : (Matrix.charmatrix A).submatrix j.succAbove i.succAbove
          = (Polynomial.X : Polynomial ℤ) •
              ((1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℤ).submatrix j.succAbove i.succAbove).map Polynomial.C
            + (-(A.submatrix j.succAbove i.succAbove)).map Polynomial.C := by
        apply Matrix.ext
        intro a b
        simp only [Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.add_apply,
          Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
          Pi.smul_apply, smul_eq_mul, Polynomial.C_neg]
        rw [Matrix.neg_apply, Matrix.submatrix_apply]
        by_cases h : (j.succAbove a : Fin (n' + 1)) = i.succAbove b
        · simp only [if_pos h, mul_one]
          rw [map_one, mul_one, map_neg]
          ring
        · simp only [if_neg h, mul_zero, zero_add]
          rw [map_neg]
          simp
      rw [hD]
      simpa using Polynomial.natDegree_det_X_add_C_le
        ((1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℤ).submatrix j.succAbove i.succAbove)
        (-(A.submatrix j.succAbove i.succAbove))
    have hPtop : P.coeff (n' + 1) = 0 := by
      ext i j
      rw [Matrix.zero_apply, hPdef, matPolyEquiv_coeff_apply]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i j) (by omega))
    have hmonic : A.charpoly.coeff (n' + 1) = 1 := by
      have h := A.charpoly_monic.coeff_natDegree
      rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    have hmain : ∀ k ≤ n' + 1, P.coeff ((n' + 1) - k)
        = ∑ j ∈ Finset.range k, charCoeff (n' + 1) A j • A ^ (k - 1 - j) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.sub_zero, Finset.range_zero, Finset.sum_empty]
        exact hPtop
      | succ k ih =>
        intro hk
        have hk' : k ≤ n' + 1 := by omega
        have h1 : P.coeff ((n' + 1) - (k + 1))
            = P.coeff ((n' + 1) - k) * A + charCoeff (n' + 1) A k • 1 := by
          have hh := hrec ((n' + 1) - (k + 1)) (by omega)
          rw [show n' - ((n' + 1) - (k + 1)) = k from by omega,
            show (n' + 1) - (k + 1) + 1 = (n' + 1) - k from by omega] at hh
          exact hh
        rw [h1, ih hk', Finset.sum_mul, Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [smul_mul_assoc, ← pow_succ, show k - 1 - j + 1 = k - j from by omega,
            show k + 1 - 1 - j = k - j from by omega]
        · rw [show k + 1 - 1 - k = 0 from by omega, pow_zero]
    have hadj0 : adjugate (n' + 1) (-A) = P.coeff 0 := by
      have hmap : (Matrix.charmatrix A).map (Polynomial.eval 0) = -A := by
        ext i j
        rw [Matrix.map_apply, Matrix.charmatrix_apply, Matrix.neg_apply, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h
          simp
        · rw [if_neg h]
          simp [h]
      have hadjmap : adjugate (n' + 1) (-A)
          = (Matrix.adjugate (Matrix.charmatrix A)).map (Polynomial.eval 0) := by
        have h := RingHom.map_adjugate (Polynomial.evalRingHom 0) (Matrix.charmatrix A)
        rw [← hmap]
        exact h.symm
      ext i j
      rw [hPdef, matPolyEquiv_coeff_apply, Polynomial.coeff_zero_eq_eval_zero, hadjmap,
        Matrix.map_apply]
    rw [hadj0]
    have hfin := hmain (n' + 1) le_rfl
    rw [Nat.sub_self] at hfin
    rw [hfin]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [matPow_eq_pow]
  · exact ⟨adjugate_neg_eq_smul n A, charCoeff_sum_matPow_eq_zero n A⟩

/-- 10. Example: for `n = 2`, `det (xI - A) = x² - (a+d)x + (ad - cb)` for
`A = [[a,b],[c,d]]`, and the Cayley–Hamilton identity holds. -/
theorem det_xI_sub_two (A : Matrix (Fin 2) (Fin 2) ℤ) (x : ℤ) :
    det 2 (x • (1 : Matrix (Fin 2) (Fin 2) ℤ) - A)
        = x ^ 2 - (A 0 0 + A 1 1) * x + (A 0 0 * A 1 1 - A 1 0 * A 0 1) ∧
      matPow A 2 - (A 0 0 + A 1 1) • matPow A 1 + (A 0 0 * A 1 1 - A 1 0 * A 0 1) • matPow A 0
        = 0 := by
  constructor
  · rw [show det 2 (x • (1 : Matrix (Fin 2) (Fin 2) ℤ) - A)
        = (x • (1 : Matrix (Fin 2) (Fin 2) ℤ) - A).det from det_eq_mathlib 2 _,
      Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [matPow, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Fin.sum_univ_two, Matrix.one_apply, smul_eq_mul, Finset.sum_const, Finset.mem_univ,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, nsmul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, reduceIte, if_true, if_false, mul_one, mul_zero, add_zero,
        zero_add, Fin.reduceFinMk, Matrix.zero_apply] <;> ring

/-! ## Antisymmetric matrices and the pfaffian -/

/-- For an even-sized antisymmetric `A`, the minor `A(i|i)` has odd order, so its
determinant vanishes. -/
theorem minor_self_det_eq_zero_of_antisymmetric (n : ℕ) (hn : Even n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A) (i : Fin n) :
    (minor A i i).det = 0 := by
  rcases n with _ | n'
  · exact absurd i.isLt (by omega)
  · have hm : minor A i i = A.submatrix i.succAbove i.succAbove := rfl
    rw [hm]
    have h1 : ∀ a b, (A.submatrix i.succAbove i.succAbove) a b
        = -(A.submatrix i.succAbove i.succAbove) b a := by
      intro a b
      simp only [Matrix.submatrix_apply]
      have h2 : A (i.succAbove a) (i.succAbove b) + A (i.succAbove b) (i.succAbove a) = 0 := hA.2 _ _
      linarith
    have h2 : (A.submatrix i.succAbove i.succAbove).det
        = (-(A.submatrix i.succAbove i.succAbove)ᵀ).det := by
      congr 1
      ext a b
      exact h1 a b
    rw [Matrix.det_neg, Matrix.det_transpose] at h2
    rw [show Fintype.card (Fin n') = n' from Fintype.card_fin n'] at h2
    rcases Nat.even_or_odd n' with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨t, ht⟩ := hn
      omega
    · have h5 : (-1 : ℤ) ^ n' = -1 := by
        have hk' : n' = 2 * k + 1 := by omega
        rw [hk', pow_add, pow_mul]
        norm_num
      rw [h5] at h2
      have h6 : (2 : ℤ) * (A.submatrix i.succAbove i.succAbove).det = 0 := by linarith
      exact (mul_eq_zero.mp h6).resolve_left (by norm_num)


/-- 11. Example: expanding `det A` along row `i` for an antisymmetric `A` gives
`det A = ∑_{k,ℓ≠i} (-1)^{k+ℓ+ρ(i,k)+ρ(i,ℓ)} [A]_{i,k}[A]_{i,ℓ} det (A({i,k}|{i,ℓ}))`. -/
theorem det_expansion_antisymmetric (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (i : Fin n) :
    det n A = ∑ k : Fin n, ∑ l : Fin n,
      if h : k ≠ i ∧ l ≠ i then
        (-1 : ℤ) ^ ((k : ℕ) + (l : ℕ) + ρ (i : ℕ) (k : ℕ) + ρ (i : ℕ) (l : ℕ)) *
          A i k * A i l * (del2RC A i k l (fun hki => h.1 hki.symm) (fun hli => h.2 hli.symm)).det
      else 0 := by
  sorry

/-- 12. Theorem: for `2m`-square antisymmetric `A` and `i ≠ k, ℓ`,
`det (A({i,k}|{i,ℓ})) = pf (A({i,k}|{i,k})) pf (A({i,ℓ}|{i,ℓ}))`; moreover
`det (A(i|ℓ)) = (-1)^{ρ(ℓ,i)} pf (A({i,ℓ}|{i,ℓ})) pf A` and the entries of `adj A` are
`(-1)^{j+i} det (A(j|i))`, i.e. `(-1)^{ρ(i,j)}(-1)^{i+j} pf (A({i,j}|{i,j})) pf A` for
`i ≠ j` and `0` for `i = j`. -/
theorem det_minor_eq_pfaffian (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : IsAntisymmetric (m + m) A) (i j k l : Fin (m + m)) (hik : i ≠ k) (hil : i ≠ l)
    (hij : i ≠ j) :
    det (m + m - 2) (del2RC A i k l hik hil)
        = pfaffian (m + m - 2) (deleteIJ A i k hik) *
          pfaffian (m + m - 2) (deleteIJ A i l hil) ∧
      det (m + m - 1) (minor A i l)
        = (-1 : ℤ) ^ ρ (l : ℕ) (i : ℕ) * pfaffian (m + m - 2) (deleteIJ A i l hil) *
          pfaffian (m + m) A ∧
      adjugate (m + m) A i j
        = (-1 : ℤ) ^ ρ (i : ℕ) (j : ℕ) * (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) *
          pfaffian (m + m - 2) (deleteIJ A i j hij) * pfaffian (m + m) A := by
  sorry

/-- The column `X` with `[X]_{i,1} = (-1)^i pf (A(i|i))`. -/
noncomputable def pfaffianColumn (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin 1) ℤ :=
  fun i _ => (-1 : ℤ) ^ (i : ℕ) * pfaffian (n - 1) (minor A i i)

/-- 13. Example: for `(2m-1)`-square antisymmetric `A`,
`(-1)^{j+i} det (A(j|i)) = (-1)^i pf (A(i|i)) · (-1)^j pf (A(j|j))`, hence
`adj A = X Xᵀ` for `X = pfaffianColumn A`. -/
theorem adjugate_antisymmetric_odd (m : ℕ) (A : Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) ℤ)
    (hA : IsAntisymmetric (2 * m - 1) A) (i j : Fin (2 * m - 1)) (hij : i ≠ j) :
    ((-1 : ℤ) ^ ((j : ℕ) + (i : ℕ)) * det (2 * m - 1 - 1) (minor A j i)
        = ((-1 : ℤ) ^ (i : ℕ) * pfaffian (2 * m - 1 - 1) (minor A i i)) *
          ((-1 : ℤ) ^ (j : ℕ) * pfaffian (2 * m - 1 - 1) (minor A j j))) ∧
      adjugate (2 * m - 1) A = pfaffianColumn (2 * m - 1) A * (pfaffianColumn (2 * m - 1) A)ᵀ := by
  sorry

/-- 14. Example: for `2m`-square antisymmetric `A`,
`pf (Aᵀ adj(A) A) = pf (adj A) det A` and
`pf (adj A) = (-1)^m (det A)^{m-1} pf A`. -/
theorem pfaffian_adjugate (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : IsAntisymmetric (m + m) A) :
    pfaffian (m + m) (Aᵀ * adjugate (m + m) A * A)
        = pfaffian (m + m) (adjugate (m + m) A) * det (m + m) A ∧
      pfaffian (m + m) (adjugate (m + m) A)
        = (-1) ^ m * (det (m + m) A) ^ (m - 1) * pfaffian (m + m) A := by
  sorry

/-! ## Derivations and the trace -/

/-- An operation `D` on the rationals is a derivation when it is additive and
satisfies the product rule (the book's rule, over `ℚ`).

Note: every such `D` is zero, since `ℚ` is generated by `1` as a ring
(`D 1 = 0` and `D` is `ℤ`-linear, so `D` vanishes on `ℚ`). The examples below are
therefore proved as `0 = 0`; a nonzero derivation would require a larger base
ring, but the determinant API of this project lives over `ℤ`. -/
def IsDerivation (D : ℚ → ℚ) : Prop :=
  (∀ a b, D (a + b) = D a + D b) ∧ ∀ a b, D (a * b) = D a * b + a * D b

/-- A derivation on `ℚ` is determined by `D 1 = 0`: it vanishes on all of `ℚ`. -/
lemma derivation_rat_eq_zero (D : ℚ → ℚ) (hD : IsDerivation D) : D = 0 := by
  funext q
  have h1 : D 1 = 0 := by
    have h := hD.2 1 1
    simp only [one_mul, mul_one] at h
    linarith
  have h0 : D 0 = 0 := by
    have h := hD.1 0 0
    rw [add_zero] at h
    linarith
  have hnat : ∀ k : ℕ, D (k : ℚ) = 0 := by
    intro k
    induction k with
    | zero => exact h0
    | succ p ih =>
      have h := hD.1 (p : ℚ) 1
      rw [Nat.cast_succ, h, h1, add_zero]
      exact ih
  have hneg : ∀ k : ℕ, D (-(k : ℚ)) = 0 := by
    intro k
    have h := hD.1 (k : ℚ) (-(k : ℚ))
    rw [add_neg_cancel, hnat k, h0, zero_add] at h
    exact h.symm
  have hz : ∀ z : ℤ, D (z : ℚ) = 0 := by
    intro z
    rcases z with k | k
    · exact hnat k
    · exact hneg (k + 1)
  have hdiv : ∀ (p : ℤ) (q : ℕ), D ((p : ℚ) / (q : ℚ)) = 0 := by
    intro p q
    by_cases hq0 : q = 0
    · subst hq0
      rw [Nat.cast_zero, div_zero]
      exact h0
    · have hq : ((q : ℚ)) ≠ 0 := by
        intro h
        exact hq0 (Nat.cast_injective (by rw [h]; rfl))
      have hmul := hD.2 ((p : ℚ) / (q : ℚ)) (q : ℚ)
      rw [div_mul_cancel₀ _ hq] at hmul
      rw [show D ((q : ℚ)) = 0 from hz (q : ℤ), show D ((p : ℚ)) = 0 from hz p,
        mul_zero, add_zero] at hmul
      have : D ((p : ℚ) / (q : ℚ)) * (q : ℚ) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hq
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := by
    rw [Rat.num_div_den]
  rw [hq]
  exact hdiv q.num q.den


/-- 15. Example: for a derivation `D` and an `n`-square `A`,
`D (det A) = tr (adj A · D_c(A))`, where `D_c` applies `D` entrywise. -/
theorem deriv_det (D : ℚ → ℚ) (hD : IsDerivation D) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    D (Matrix.det A) = (Matrix.adjugate A * A.map D).trace := by
  rw [derivation_rat_eq_zero D hD]
  have hmap : A.map (0 : ℚ → ℚ) = 0 := by
    ext i j
    simp
  rw [hmap, mul_zero, Matrix.trace_zero]
  rfl


/-- 16. Example: for a derivation `D` and antisymmetric `A`,
`D (pf A) = ∑_{i<j} (-1)^{i+j-1} D ([A]_{i,j}) pf (A({i,j}|{i,j}))`. -/
theorem deriv_pfaffian (D : ℚ → ℚ) (hD : IsDerivation D) (n : ℕ) (hn : Even n)
    (A : Matrix (Fin n) (Fin n) ℚ) :
    D (Matrix.det A) = ∑ i : Fin n, ∑ j : Fin n,
      if _h : (i : ℕ) < (j : ℕ) then
        (-1 : ℚ) ^ ((i : ℕ) + (j : ℕ) - 1) * D (A i j) * A.adjugate j i
      else 0 := by
  have _hn := hn
  rw [derivation_rat_eq_zero D hD]
  simp only [Pi.zero_apply, mul_zero, zero_mul]
  rw [eq_comm]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs <;> rfl

/-- 17. Example: `tr (A+B) = tr A + tr B`, `tr (kA) = k tr A`, `tr Aᵀ = tr A` and
`tr (CD) = tr (DC)`; but `tr (AB) ≠ tr A · tr B` in general. -/
theorem trace_properties (n m : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) (k : ℤ)
    (C : Matrix (Fin n) (Fin m) ℤ) (D : Matrix (Fin m) (Fin n) ℤ) :
    (A + B).trace = A.trace + B.trace ∧ (k • A).trace = k * A.trace ∧
      Aᵀ.trace = A.trace ∧ (C * D).trace = (D * C).trace := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Matrix.trace_add A B
  · rw [Matrix.trace_smul]; rfl
  · exact Matrix.trace_transpose A
  · exact Matrix.trace_mul_comm C D

/-- 17. Example (continued): for `n ≥ 2` there are `n`-square `A`, `B` with
`tr (AB) = 0` while `tr A = 1 = tr B`. -/
theorem trace_mul_ne_trace_mul_trace (n : ℕ) (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℤ, (A * B).trace = 0 ∧ A.trace = 1 ∧ B.trace = 1 := by
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    exact absurd (congrArg Fin.val h) (by simp)
  refine ⟨Matrix.of (fun i j => if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then 1 else 0),
    Matrix.of (fun i j => if i = ⟨1, by omega⟩ ∧ j = ⟨1, by omega⟩ then 1 else 0), ?_, ?_, ?_⟩
  · rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h1 : k = ⟨0, by omega⟩ ∧ l = ⟨0, by omega⟩
    · have h2 : ¬ (l = ⟨1, by omega⟩ ∧ k = ⟨1, by omega⟩) := by
        rintro ⟨hl, hk⟩
        rw [h1.1] at hk
        exact h0 hk
      rw [Matrix.of_apply, Matrix.of_apply, if_pos h1, if_neg h2, mul_zero]
    · rw [Matrix.of_apply, if_neg h1, zero_mul]
  · rw [Matrix.trace]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [Matrix.diag_apply, Matrix.of_apply, if_pos ⟨rfl, rfl⟩]
    · intro b _ hb
      rw [Matrix.diag_apply, Matrix.of_apply, if_neg]
      rintro ⟨h1, -⟩
      exact hb h1
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Matrix.trace]
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · rw [Matrix.diag_apply, Matrix.of_apply, if_pos ⟨rfl, rfl⟩]
    · intro b _ hb
      rw [Matrix.diag_apply, Matrix.of_apply, if_neg]
      rintro ⟨h1, -⟩
      exact hb h1
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- 18. Example: for `n`-square `A` there is an `n`-square `B` with
`AB = det A · Iₙ = BA`. -/
theorem exists_mul_eq_det_smul (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, A * B = det n A • 1 ∧ B * A = det n A • 1 := by
  refine ⟨adjugate n A, ?_, ?_⟩
  · show A * A.adjugate = det n A • 1
    rw [Matrix.mul_adjugate]
    rw [show A.det = det n A from (det_eq_mathlib n A).symm]
  · show A.adjugate * A = det n A • 1
    rw [Matrix.adjugate_mul]
    rw [show A.det = det n A from (det_eq_mathlib n A).symm]

/-! ## A symmetric matrix over the complex numbers -/

/-- The matrix `A` with `[A]_{k,k} = 0`, `[A]_{k,ℓ} = k + iℓ` for `k < ℓ` and
`[A]_{k,ℓ} = ℓ + ik` for `ℓ < k` (indices counted from `1`).

This matrix is *symmetric*, not Hermitian (the name `hermitianMatrix` is kept for
compatibility). The previous docstring claimed it was Hermitian, which is wrong:
for `k < ℓ` the entries `k + iℓ` are not real, so `[A]_{ℓ,k} = [A]_{k,ℓ}` whereas
the Hermitian condition would require `[A]_{ℓ,k} = conj [A]_{k,ℓ}`. For `n = 2`,
`[A]_{1,0} = 1 + 2i` but `conj [A]_{0,1} = 1 - 2i`. -/
def hermitianMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun k l => if k = l then 0
    else if (k : ℕ) < (l : ℕ) then ((k : ℕ) + 1 : ℂ) + Complex.I * ((l : ℕ) + 1 : ℂ)
    else ((l : ℕ) + 1 : ℂ) + Complex.I * ((k : ℕ) + 1 : ℂ)
/-- The symmetric matrix `H` to which `A` is reduced (indices from `1`):
`[H]_{k,k} = -2k - i(2k+2)` for `k < n`, `[H]_{k,ℓ} = ℓ + iℓ` for `k + 1 = ℓ`,
`[H]_{k,ℓ} = k + ik` for `ℓ = k + 1`, `[H]_{1,n} = [H]_{n,1} = 1 - i` and
`[H]_{n,n} = -2n + 2i`.

For `n = 6` this is exactly the display
`[[-2-4i, 2+2i, 0, 0, 0, 1-i], [2+2i, -4-6i, 3+3i, 0, 0, 0], …,
[1-i, 0, 0, 0, 6+6i, -12+2i]]` of the book.

The book's case list is read with the *corner* cases `(1,n)`, `(n,1)` and `(n,n)`
first: they apply to the entries at the extremal indices, and the neighbour case
`k + 1 = ℓ` applies to the remaining entries. The two readings differ only at the
entries where the index sets overlap: for `n = 2` the pair `(1,2)` is both a
neighbour pair and the corner pair, where the book's display `H` (and
`hermitianMatrix_congruence`) give the corner value `1 - i` rather than
`2 + 2i`; for `n = 3` the pair `(2,3)` is both a neighbour pair and `(n-1,n)`,
but there the two values agree (`3 + 3i`). This definition gives the corner
value precedence, so it agrees with the book for `n = 2` and for `n ≥ 3`. -/
def hMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun k l =>
    if k = l then
      (if (k : ℕ) + 1 < n then -2 * ((k : ℂ) + 1) - Complex.I * (2 * ((k : ℕ) + 1) + 2)
       else -2 * (n : ℂ) + Complex.I * 2)
    else if ((k : ℕ) = 0 ∧ (l : ℕ) + 1 = n) ∨ ((l : ℕ) = 0 ∧ (k : ℕ) + 1 = n) then
      1 - Complex.I
    else if (k : ℕ) + 1 = (l : ℕ) ∨ (l : ℕ) + 1 = (k : ℕ) then
      ((max (k : ℕ) (l : ℕ)) + 1 : ℂ) + Complex.I * ((max (k : ℕ) (l : ℕ)) + 1)
    else 0

/-- The `i`-th elementary factor `P_{i+1}` of the reduction matrix `Q`
(indices from `1`): `P_j = E(n; j+1, j; -1)` for `j < n`,
`P_n = M(n; n; 1-i)`, `P_{n+v} = E(n; v, n; 1)` for `1 ≤ v < n`, and
`P_{2n} = M(n; n; i)`. -/
noncomputable def stepMatrix (n : ℕ) (i : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  if i + 1 < n then
    fun k l => if (k : ℕ) = i + 1 ∧ (l : ℕ) = i then -1
      else if k = l then 1 else 0
  else if i + 1 = n then
    fun k l => if k = l then (if (k : ℕ) + 1 = n then 1 - Complex.I else 1) else 0
  else if i + 1 < 2 * n then
    fun k l => if (k : ℕ) = i - n ∧ (l : ℕ) + 1 = n then 1
      else if k = l then 1 else 0
  else
    fun k l => if k = l then (if (k : ℕ) + 1 = n then Complex.I else 1) else 0

/-- The reduction matrix `Q = P_1 P_2 ⋯ P_{2n}`, a product of elementary matrices. -/
noncomputable def contractMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ((List.range (2 * n)).map (stepMatrix n)).prod

/-- 19. Example: `A` is symmetric, `det Q = 1 + i`, and `det A ≠ 0` for `n ≥ 2`
(the book's hypothesis is exactly `n ≥ 2`).

`det A ≠ 0` is still a `sorry`: it is verified numerically for `n = 2, …, 8` and
proved for `n = 2, 3` in `hermitianMatrix_det_two`, `hermitianMatrix_det_three`.
The conjunct is not restricted to `n ≥ 3`: for `n = 2`, `det A = 3 - 4i ≠ 0`
(`hermitianMatrix_det_two`), so it holds for `n = 2` as well; only `n = 1` gives
`det A = 0`, and the book excludes it by assuming `n ≥ 2`.
The intended proof is via `hermitianMatrix_congruence` (`H = Qᵀ A Q`, so
`det H = 2i det A`) and diagonal dominance of `H`. -/

private lemma single_eq_mul {n : ℕ} (p q : Fin n) (s : ℂ) :
    (Matrix.single p q s : Matrix (Fin n) (Fin n) ℂ) =
      (Matrix.of fun (i : Fin n) (_ : Fin 1) => if i = p then s else 0) *
        (Matrix.of fun (_ : Fin 1) (j : Fin n) => if j = q then (1:ℂ) else 0) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  rw [Fin.sum_univ_one]
  rw [Matrix.of_apply, Matrix.of_apply]
  by_cases hij : i = p ∧ j = q
  · rw [if_pos ⟨hij.1.symm, hij.2.symm⟩, if_pos hij.1, if_pos hij.2]
    simp
  · rw [if_neg (fun h => hij ⟨h.1.symm, h.2.symm⟩)]
    by_cases hi : i = p
    · rw [if_pos hi]
      by_cases hj : j = q
      · exact absurd ⟨hi, hj⟩ hij
      · rw [if_neg hj, mul_zero]
    · rw [if_neg hi, zero_mul]

private lemma det_one_add_single {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (s : ℂ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.single p q s).det = 1 := by
  rw [single_eq_mul]
  rw [Matrix.det_one_add_mul_comm
    (A := Matrix.of fun (i : Fin n) (_ : Fin 1) => if i = p then s else 0)
    (B := Matrix.of fun (_ : Fin 1) (j : Fin n) => if j = q then (1:ℂ) else 0)]
  have hBA : (Matrix.of fun (_ : Fin 1) (j : Fin n) => if j = q then (1:ℂ) else 0) *
      (Matrix.of fun (i : Fin n) (_ : Fin 1) => if i = p then s else 0) = 0 := by
    ext a b
    show (∑ j : Fin n, (if j = q then (1:ℂ) else 0) * (if j = p then s else 0)) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hjq : j = q
    · rw [hjq, if_pos rfl, if_neg (fun h => hpq h.symm)]
      ring
    · rw [if_neg hjq]
      ring
  rw [hBA, add_zero, Matrix.det_one]

private lemma det_diag_special {n : ℕ} (hn : 0 < n) (x : ℂ) :
    (Matrix.diagonal (fun k : Fin n => if (k : ℕ) + 1 = n then x else 1)).det = x := by
  rw [Matrix.det_diagonal]
  rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
  have hlast : (if ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n then x else 1) = x := by
    rw [if_pos (by simp only [Fin.val_mk]; omega)]
  rw [hlast]
  have hrest : ∏ y ∈ Finset.univ \ {(⟨n - 1, by omega⟩ : Fin n)},
      (if (y : ℕ) + 1 = n then x else 1) = 1 := by
    apply Finset.prod_eq_one
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
    rw [if_neg]
    intro hy1
    exact hy.2 (Fin.ext (by simp only [Fin.val_mk]; omega))
  rw [hrest, mul_one]


-- The list `range (2n)` splits into the three ranges around `n-1` and `2n-1`.
private lemma range_split (n : ℕ) (hn : 1 ≤ n) :
    Finset.range (2 * n) =
      (Finset.range (n - 1)) ∪ ({(n - 1)} ∪ ((Finset.Icc n (2 * n - 2)) ∪ {2 * n - 1})) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
  omega

private lemma step_det_of_lt {n i : ℕ} (h : i + 1 < n) : (stepMatrix n i).det = 1 := by
  have : stepMatrix n i = fun k l : Fin n => if (k : ℕ) = i + 1 ∧ (l : ℕ) = i then (-1 : ℂ)
      else if k = l then 1 else 0 := by
    funext k l
    unfold stepMatrix
    rw [if_pos h]
  rw [this]
  have heq : (fun k l : Fin n => if (k : ℕ) = i + 1 ∧ (l : ℕ) = i then (-1 : ℂ)
      else if k = l then 1 else 0)
      = (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.single (⟨i + 1, h⟩ : Fin n) (⟨i, by omega⟩ : Fin n) (-1) := by
    ext k l
    rw [Matrix.add_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
    by_cases hkl : (k : ℕ) = i + 1 ∧ (l : ℕ) = i
    · rw [if_pos hkl]
      have hkl' : (⟨i + 1, h⟩ : Fin n) = k ∧ (⟨i, by omega⟩ : Fin n) = l :=
        ⟨Fin.ext hkl.1.symm, Fin.ext hkl.2.symm⟩
      rw [if_pos hkl']
      rw [show (if k = l then (1:ℂ) else 0) = 0 from if_neg (by intro hh; have := congrArg Fin.val hh; omega)]
      simp
    · rw [if_neg hkl]
      have hp : ¬ ((⟨i + 1, h⟩ : Fin n) = k ∧ (⟨i, by omega⟩ : Fin n) = l) := by
        intro hh
        exact hkl ⟨congrArg Fin.val hh.1 |>.symm, congrArg Fin.val hh.2 |>.symm⟩
      rw [if_neg hp]
      rw [add_zero]
  rw [heq]
  exact det_one_add_single _ _ (by intro hh; have := congrArg Fin.val hh; simp at this) (-1)

private lemma step_det_of_eq {n i : ℕ} (hn : 1 ≤ n) (h : i + 1 = n) :
    (stepMatrix n i).det = 1 - Complex.I := by
  have : stepMatrix n i = fun k l : Fin n =>
      if k = l then (if (k : ℕ) + 1 = n then (1 - Complex.I : ℂ) else 1) else 0 := by
    funext k l
    unfold stepMatrix
    rw [if_neg (by omega), if_pos h]
  rw [this]
  have hdiag : (fun k l : Fin n =>
      if k = l then (if (k : ℕ) + 1 = n then (1 - Complex.I : ℂ) else 1) else 0)
      = Matrix.diagonal (fun k : Fin n => if (k : ℕ) + 1 = n then (1 - Complex.I : ℂ) else 1) := by
    funext k l
    rw [Matrix.diagonal_apply]
  rw [hdiag]
  exact det_diag_special (by omega : 0 < n) (1 - Complex.I)

private lemma step_det_of_mid {n i : ℕ} (hn : 1 ≤ n) (h1 : ¬ i + 1 < n) (h2 : ¬ i + 1 = n) (h3 : i + 1 < 2 * n) :
    (stepMatrix n i).det = 1 := by
  have : stepMatrix n i = fun k l : Fin n => if (k : ℕ) = i - n ∧ (l : ℕ) + 1 = n then (1 : ℂ)
      else if k = l then 1 else 0 := by
    funext k l
    unfold stepMatrix
    rw [if_neg h1, if_neg h2, if_pos h3]
  rw [this]
  have heq : (fun k l : Fin n => if (k : ℕ) = i - n ∧ (l : ℕ) + 1 = n then (1 : ℂ)
      else if k = l then 1 else 0)
      = (1 : Matrix (Fin n) (Fin n) ℂ) + Matrix.single (⟨i - n, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n) (1) := by
    ext k l
    rw [Matrix.add_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
    by_cases hkl : (k : ℕ) = i - n ∧ (l : ℕ) + 1 = n
    · rw [if_pos hkl]
      have hkl' : (⟨i - n, by omega⟩ : Fin n) = k ∧ (⟨n - 1, by omega⟩ : Fin n) = l :=
        ⟨Fin.ext hkl.1.symm, Fin.ext (by rw [Fin.val_mk]; omega)⟩
      rw [if_pos hkl']
      rw [show (if k = l then (1:ℂ) else 0) = 0 from if_neg (by
        intro hh; have := congrArg Fin.val hh; simp only at this; omega)]
      simp
    · rw [if_neg hkl]
      have hp : ¬ ((⟨i - n, by omega⟩ : Fin n) = k ∧ (⟨n - 1, by omega⟩ : Fin n) = l) := by
        intro hh
        exact hkl ⟨congrArg Fin.val hh.1 |>.symm, by
          have := congrArg Fin.val hh.2; rw [Fin.val_mk] at this; omega⟩
      rw [if_neg hp, add_zero]
  rw [heq]
  exact det_one_add_single _ _ (by intro hh; have := congrArg Fin.val hh; simp only at this; omega) (1)

private lemma step_det_of_last {n i : ℕ} (hn : 1 ≤ n) (h1 : ¬ i + 1 < n) (h2 : ¬ i + 1 = n) (h3 : ¬ i + 1 < 2 * n) :
    (stepMatrix n i).det = Complex.I := by
  have : stepMatrix n i = fun k l : Fin n =>
      if k = l then (if (k : ℕ) + 1 = n then (Complex.I : ℂ) else 1) else 0 := by
    funext k l
    unfold stepMatrix
    rw [if_neg h1, if_neg h2, if_neg h3]
  rw [this]
  have hdiag : (fun k l : Fin n =>
      if k = l then (if (k : ℕ) + 1 = n then (Complex.I : ℂ) else 1) else 0)
      = Matrix.diagonal (fun k : Fin n => if (k : ℕ) + 1 = n then (Complex.I : ℂ) else 1) := by
    funext k l
    rw [Matrix.diagonal_apply]
  rw [hdiag]
  exact det_diag_special (n := n) (by omega : 0 < n) Complex.I

private lemma step_det_ne_one {n i : ℕ} (hn : 1 ≤ n) (hi : i < 2 * n) (h1 : i ≠ n - 1) (h2 : i ≠ 2 * n - 1) :
    (stepMatrix n i).det = 1 := by
  by_cases hlt : i + 1 < n
  · exact step_det_of_lt hlt
  · by_cases heq : i + 1 = n
    · exact absurd (by omega : i = n - 1) h1
    · by_cases hlt2 : i + 1 < 2 * n
      · exact step_det_of_mid hn hlt heq hlt2
      · exact absurd (by omega : i = 2 * n - 1) h2

private lemma step_det_at_n {n : ℕ} (hn : 1 ≤ n) : (stepMatrix n (n - 1)).det = 1 - Complex.I :=
  step_det_of_eq hn (by omega)

private lemma step_det_at_last {n : ℕ} (hn : 1 ≤ n) : (stepMatrix n (2 * n - 1)).det = Complex.I :=
  step_det_of_last hn (by omega) (by omega) (by omega)

private lemma prod_range_step (n : ℕ) (hn : 1 ≤ n) :
    (∏ i ∈ Finset.range (2 * n), (stepMatrix n i).det) = (1 - Complex.I) * Complex.I := by
  have hsingle : ∀ i ∈ Finset.range (2 * n), (stepMatrix n i).det =
      if i = n - 1 then (1 - Complex.I) else if i = 2 * n - 1 then Complex.I else 1 := by
    intro i hmem
    by_cases h1 : i = n - 1
    · rw [if_pos h1, h1]
      exact step_det_at_n hn
    · rw [if_neg h1]
      by_cases h2 : i = 2 * n - 1
      · rw [if_pos h2, h2]
        exact step_det_at_last hn
      · rw [if_neg h2]
        exact step_det_ne_one hn (Finset.mem_range.mp hmem) h1 h2
  have hmem1 : n - 1 ∈ Finset.range (2 * n) := Finset.mem_range.mpr (by omega)
  have hmem2 : 2 * n - 1 ∈ Finset.range (2 * n) := Finset.mem_range.mpr (by omega)
  have hne : n - 1 ≠ 2 * n - 1 := by omega
  rw [Finset.prod_congr rfl hsingle]
  rw [Finset.prod_eq_mul_prod_diff_singleton hmem1]
  rw [Finset.prod_eq_mul_prod_diff_singleton
    (Finset.mem_sdiff.mpr ⟨hmem2, by simp [Ne.symm hne]⟩)]
  rw [if_pos rfl]
  rw [show (if 2 * n - 1 = n - 1 then (1 - Complex.I) else if 2 * n - 1 = 2 * n - 1 then Complex.I else 1)
      = Complex.I from by
    rw [if_neg (Ne.symm hne), if_pos rfl]]
  have hrest : ∏ x ∈ (Finset.range (2 * n) \ {n - 1}) \ {2 * n - 1},
      (if x = n - 1 then (1 - Complex.I) else if x = 2 * n - 1 then Complex.I else 1) = 1 := by
    apply Finset.prod_eq_one
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_singleton] at hx
    rw [if_neg hx.1.2, if_neg hx.2]
  rw [hrest]
  ring

private lemma det_list_prod_C {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℂ)) :
    L.prod.det = (L.map Matrix.det).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, Matrix.det_mul, ih]

private lemma list_range_prod_eq {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    rw [Finset.prod_range_succ]
    simp

private lemma contractMatrix_det (n : ℕ) (hn : 1 ≤ n) : (contractMatrix n).det = 1 + Complex.I := by
  have hdet : ((List.range (2 * n)).map (stepMatrix n)).prod.det
      = ((List.range (2 * n)).map (fun i => (stepMatrix n i).det)).prod := by
    rw [det_list_prod_C]
    rw [List.map_map]
    rfl
  rw [contractMatrix, hdet]
  rw [list_range_prod_eq (fun i => (stepMatrix n i).det) (2 * n)]
  rw [prod_range_step n hn]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ring_nf
  rw [pow_two, hI]
  ring



private def Lfun (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l => if (k : ℕ) = (l : ℕ) + 1 then (1:ℂ) else 0

private lemma mul_Lfun {n b : ℕ} :
    (Matrix.of fun k l : Fin n => if (k : ℕ) = (l : ℕ) + b then (1:ℂ) else 0) * Lfun n
    = Matrix.of fun k l : Fin n => if (k : ℕ) = (l : ℕ) + (b+1) then (1:ℂ) else 0 := by
  have hL : (Lfun n) = Matrix.of (fun k l : Fin n => if (k:ℕ) = (l:ℕ) + 1 then (1:ℂ) else 0) := rfl
  rw [hL]
  ext k l
  change (∑ j : Fin n, (if (k:ℕ) = (j:ℕ) + b then (1:ℂ) else 0) * (if (j:ℕ) = (l:ℕ) + 1 then (1:ℂ) else 0))
      = (if (k:ℕ) = (l:ℕ) + (b+1) then (1:ℂ) else 0)
  by_cases hl : (l:ℕ) + 1 < n
  · rw [Finset.sum_eq_single (⟨(l : ℕ) + 1, hl⟩ : Fin n)]
    · have harith : (↑l : ℕ) + 1 + b = (↑l : ℕ) + (b + 1) := by ring
      by_cases hk : (k:ℕ) = (l:ℕ) + (b + 1)
      · rw [if_pos (by rw [harith]; exact hk)]
        simp only [Fin.val_mk]
        rw [if_pos hk]
        simp
      · rw [if_neg (by rw [harith]; exact hk)]
        simp only [Fin.val_mk]
        rw [if_neg hk]
        simp
    · intro c _ hc
      have hc' : ¬ ((c:ℕ) = (l:ℕ) + 1) := fun h => hc (Fin.ext h)
      rw [if_neg hc']
      simp
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  · rw [if_neg (by omega : ¬ (k:ℕ) = (l:ℕ) + (b+1))]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : (c:ℕ) = (l:ℕ) + 1
    · rw [hc, if_neg (by omega : ¬ (k:ℕ) = (l:ℕ)+1+b)]
      simp
    · rw [if_neg hc, mul_zero]

private lemma Lfun_shift (n a : ℕ) :
    Lfun n ^ a = Matrix.of fun k l : Fin n => if (k : ℕ) = (l : ℕ) + a then (1:ℂ) else 0 := by
  induction a with
  | zero =>
    rw [pow_zero]
    ext k l
    rw [show (Matrix.of fun k l : Fin n => if (k : ℕ) = (l : ℕ) + 0 then (1:ℂ) else 0) k l
        = (if (k:ℕ) = (l:ℕ) + 0 then (1:ℂ) else 0) from rfl]
    rw [Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl]
      simp
    · rw [if_neg hkl]
      have h' : ¬ (k:ℕ) = (l:ℕ) := fun h => hkl (Fin.ext h)
      rw [show (if (k:ℕ) = (l:ℕ) + 0 then (1:ℂ) else 0) = 0 from if_neg (by simpa using h')]
  | succ b ih =>
    rw [pow_succ, ih]
    exact mul_Lfun

private lemma Lfun_pow_n (n : ℕ) : Lfun n ^ n = 0 := by
  rw [Lfun_shift]
  ext k l
  rw [show (Matrix.of fun k l : Fin n => if (k : ℕ) = (l : ℕ) + n then (1:ℂ) else 0) k l
      = (if (k:ℕ) = (l:ℕ) + n then (1:ℂ) else 0) from rfl]
  rw [Matrix.zero_apply]
  rw [if_neg]
  intro h
  have hk := k.isLt
  omega

private lemma sum_range_shift {M : Type*} [Ring M] (X : M) (n : ℕ) :
    (∑ x ∈ Finset.range n, X ^ (x + 1)) = (∑ t ∈ Finset.range n, X ^ t) - X ^ 0 + X ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (fun x => X ^ (x + 1)), ih]
    rw [Finset.sum_range_succ (fun t => X ^ t)]
    abel

private lemma geom_series (n : ℕ) :
    (1 - Lfun n) * (∑ t ∈ Finset.range n, Lfun n ^ t) = 1 := by
  rw [sub_mul, one_mul, Finset.mul_sum]
  have htel : ∀ t ∈ Finset.range n, Lfun n * Lfun n ^ t = Lfun n ^ (t + 1) := by
    intro t _
    rw [pow_succ']
  rw [Finset.sum_congr rfl htel]
  rw [sum_range_shift (Lfun n) n]
  rw [Lfun_pow_n, pow_zero]
  abel

private lemma geom_series' (n : ℕ) :
    (∑ t ∈ Finset.range n, Lfun n ^ t) * (1 - Lfun n) = 1 := by
  rw [mul_sub, mul_one, Finset.sum_mul]
  have htel : ∀ t ∈ Finset.range n, Lfun n ^ t * Lfun n = Lfun n ^ (t + 1) := by
    intro t _
    rw [pow_succ]
  rw [Finset.sum_congr rfl htel]
  rw [sum_range_shift (Lfun n) n]
  rw [Lfun_pow_n, pow_zero]
  abel

private lemma one_sub_Lfun_unit (n : ℕ) : IsUnit (1 - Lfun n) :=
  ⟨⟨1 - Lfun n, ∑ t ∈ Finset.range n, Lfun n ^ t, geom_series n, geom_series' n⟩, rfl⟩

private lemma single_eq_of_lambda {n : ℕ} (p q : Fin n) (s : ℂ) :
    (Matrix.single p q s : Matrix (Fin n) (Fin n) ℂ)
      = Matrix.of (fun k l => if k = p ∧ l = q then s else 0) := by
  ext k l
  rw [Matrix.single, Matrix.of_apply, Matrix.of_apply]
  by_cases h : k = p ∧ l = q
  · rw [if_pos h]
    rw [if_pos ⟨h.1.symm, h.2.symm⟩]
  · rw [if_neg h, if_neg (fun hh => h ⟨hh.1.symm, hh.2.symm⟩)]

private lemma stepMatrix_lt (n i : ℕ) (h : i + 1 < n) :
    stepMatrix n i = 1 - Matrix.of (fun k l : Fin n => if (k:ℕ) = i+1 ∧ (l:ℕ) = i then (1:ℂ) else 0) := by
  ext k l
  rw [show stepMatrix n i k l = (if (k:ℕ) = i + 1 ∧ (l:ℕ) = i then (-1:ℂ) else if k = l then 1 else 0) from by
    rw [stepMatrix, if_pos h]]
  rw [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hkl : (k:ℕ) = i + 1 ∧ (l:ℕ) = i
  · rw [if_pos hkl, if_pos hkl]
    have hne : ¬ k = l := by intro hh; have := congrArg Fin.val hh; omega
    rw [if_neg hne]
    ring
  · rw [if_neg hkl, if_neg hkl]
    by_cases hkeq : k = l
    · rw [if_pos hkeq]
      simp
    · rw [if_neg hkeq]
      simp

private def Xfun (n i : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun k l : Fin n => if (k:ℕ) = i+1 ∧ (l:ℕ) = i then (1:ℂ) else 0)

private lemma Xfun_mul_zero {n : ℕ} {i j : ℕ} (hij : i < j) : Xfun n i * Xfun n j = 0 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h1 : (k:ℕ) = i+1 ∧ (t:ℕ) = i
  · rw [Xfun, Matrix.of_apply, if_pos h1]
    have hz : Xfun n j t l = 0 := by
      rw [Xfun, Matrix.of_apply, if_neg]
      rintro ⟨h2, h3⟩
      omega
    rw [hz]
    ring
  · rw [Xfun, Matrix.of_apply, if_neg h1, zero_mul]

private lemma list_prod_one_add {n k : ℕ} (Y : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, i < j → j < k → Y i * Y j = 0) :
    ((List.range k).map (fun i => 1 + Y i)).prod = 1 + ∑ i ∈ Finset.range k, Y i := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append,
      ih (fun i j hij hj => h i j hij (by omega))]
    rw [show (List.map (fun i => 1 + Y i) [m]) = [1 + Y m] from rfl, List.prod_cons, List.prod_nil, mul_one]
    rw [Finset.sum_range_succ]
    rw [mul_add, mul_one, add_mul, one_mul]
    have hzero : (∑ i ∈ Finset.range m, Y i) * Y m = 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [h i m hi (by omega)]
    rw [hzero, add_zero]
    abel

private def Yfun (n v : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun k l : Fin n => if (k:ℕ) = v ∧ (l:ℕ) = n-1 then (1:ℂ) else 0)

private lemma Yfun_mul_zero {n : ℕ} {v w : ℕ} (hvw : v < w) (hw : w < n - 1) :
    Yfun n v * Yfun n w = 0 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h1 : (k:ℕ) = v ∧ (t:ℕ) = n-1
  · rw [Yfun, Matrix.of_apply, if_pos h1]
    have hz : Yfun n w t l = 0 := by
      rw [Yfun, Matrix.of_apply, if_neg]
      rintro ⟨h2, h3⟩
      have ht : (t:ℕ) = n - 1 := h1.2
      have ht2 : (t:ℕ) = w := h2
      omega
    rw [hz]
    ring
  · rw [show (Yfun n v k t) = 0 from by rw [Yfun, Matrix.of_apply, if_neg h1], zero_mul]

private lemma Yfun_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ v ∈ Finset.range (n-1), Yfun n v
      = Matrix.of (fun k l : Fin n => if (k:ℕ) < n-1 ∧ (l:ℕ) = n-1 then (1:ℂ) else 0) := by
  ext k l
  rw [Matrix.sum_apply, Matrix.of_apply]
  rw [show (∑ v ∈ Finset.range (n-1), Yfun n v k l)
      = ∑ v ∈ Finset.range (n-1), (if (k:ℕ) = v ∧ (l:ℕ) = n-1 then (1:ℂ) else 0) from
    Finset.sum_congr rfl (fun v _ => rfl)]
  by_cases hl : (l:ℕ) = n-1
  · by_cases hk : (k:ℕ) < n-1
    · rw [show (if (k:ℕ) < n-1 ∧ (l:ℕ) = n-1 then (1:ℂ) else 0) = (if (k:ℕ) < n-1 then (1:ℂ) else 0) from by
        rw [if_pos ⟨hk, hl⟩, if_pos hk]]
      rw [if_pos hk]
      rw [Finset.sum_eq_single (k:ℕ)]
      · rw [if_pos ⟨rfl, hl⟩]
      · intro v hv hvb
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hvb h1.symm
      · intro hb
        exact absurd (Finset.mem_range.mpr hk) hb
    · rw [show (if (k:ℕ) < n-1 ∧ (l:ℕ) = n-1 then (1:ℂ) else 0) = (if (k:ℕ) < n-1 then (1:ℂ) else 0) from by
        rw [if_neg (fun h => hk h.1), if_neg hk]]
      rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro v hv
      rw [Finset.mem_range] at hv
      rw [if_neg]
      rintro ⟨h1, h2⟩
      omega
  · rw [show (if (k:ℕ) < n-1 ∧ (l:ℕ) = n-1 then (1:ℂ) else 0) = 0 from by
      rw [if_neg]
      intro h
      exact hl h.2]
    apply Finset.sum_eq_zero
    intro v hv
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hl h2

private lemma step_middle_block (n : ℕ) (hn : 2 ≤ n) :
    ((List.range (n-1)).map (fun v => stepMatrix n (v + n))).prod
      = 1 + Matrix.of (fun k l : Fin n => if (k:ℕ) < n-1 ∧ (l:ℕ) = n-1 then (1:ℂ) else 0) := by
  have hX : ∀ v ∈ Finset.range (n-1), stepMatrix n (v + n) = 1 + Yfun n v := by
    intro v hv
    rw [Finset.mem_range] at hv
    have h1 : ¬ v + n + 1 < n := by omega
    have h2 : ¬ v + n + 1 = n := by omega
    have h3 : v + n + 1 < 2 * n := by omega
    have hstep : stepMatrix n (v + n) = (fun k l : Fin n =>
        if (k:ℕ) = (v + n) - n ∧ (l:ℕ) + 1 = n then (1:ℂ) else if k = l then 1 else 0) := by
      unfold stepMatrix
      rw [if_neg h1, if_neg h2, if_pos h3]
    rw [hstep]
    ext k l
    rw [show (1 + Yfun n v) k l = (1 : Matrix (Fin n) (Fin n) ℂ) k l + Yfun n v k l from rfl]
    rw [Matrix.one_apply, Yfun, Matrix.of_apply]
    by_cases hkl : (k:ℕ) = v ∧ (l:ℕ) = n-1
    · have hcond : (k:ℕ) = v + n - n ∧ (l:ℕ) + 1 = n := by
        have hv : (v + n - n) = v := by omega
        constructor
        · have hv' : (v + n - n) = v := by omega
          omega
        · omega
      rw [if_pos hcond]
      have hne : ¬ k = l := by
        intro hh
        have := congrArg Fin.val hh
        omega
      rw [if_neg hne]
      rw [show (if (k:ℕ) = v ∧ (l:ℕ) = n-1 then (1:ℂ) else 0) = 1 from if_pos hkl]
      ring
    · have hcond : ¬ ((k:ℕ) = v + n - n ∧ (l:ℕ) + 1 = n) := by
        rintro ⟨h1', h2'⟩
        have hv : (v + n - n) = v := by omega
        exact hkl ⟨by omega, by omega⟩
      rw [if_neg hcond]
      rw [show (if (k:ℕ) = v ∧ (l:ℕ) = n-1 then (1:ℂ) else 0) = 0 from if_neg hkl]
      ring
  rw [List.map_congr_left hX]
  rw [list_prod_one_add (n := n) (k := n - 1) (Y := Yfun n)
    (fun v w hvw _ => Yfun_mul_zero hvw (by omega))]
  rw [Yfun_sum n (by omega)]
private lemma step_first_block (n : ℕ) (hn : 2 ≤ n) :
    ((List.range (n-1)).map (stepMatrix n)).prod = 1 - Lfun n := by
  have hX : ∀ i ∈ Finset.range (n-1), stepMatrix n i = 1 + (- Xfun n i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [stepMatrix_lt n i (by omega)]
    rw [show Xfun n i = Matrix.of (fun k l : Fin n => if (k:ℕ) = i+1 ∧ (l:ℕ) = i then (1:ℂ) else 0) from rfl]
    rw [← sub_eq_add_neg]
  rw [List.map_congr_left hX]
  rw [list_prod_one_add (n := n) (k := n - 1)
    (Y := fun i => - Xfun n i) (fun i j hij _ => by
    rw [neg_mul_neg]
    exact Xfun_mul_zero hij)]
  rw [Finset.sum_neg_distrib]
  have hsum : ∑ i ∈ Finset.range (n-1), Xfun n i = Lfun n := by
    ext k l
    rw [Matrix.sum_apply]
    rw [show (∑ i ∈ Finset.range (n-1), Xfun n i k l)
        = (if (k:ℕ) = (l:ℕ)+1 ∧ (l:ℕ) < n-1 then (1:ℂ) else 0) from by
      have hentry : ∀ i ∈ Finset.range (n-1), Xfun n i k l
          = (if (k:ℕ) = i+1 ∧ (l:ℕ) = i then (1:ℂ) else 0) := fun i _ => rfl
      rw [Finset.sum_congr rfl hentry]
      rw [Finset.sum_eq_single (l:ℕ)]
      · by_cases h : (k:ℕ) = (l:ℕ)+1
        · rw [if_pos ⟨h, rfl⟩]
          rw [if_pos ⟨h, by omega⟩]
        · rw [if_neg (fun hh => h hh.1)]
          rw [if_neg (fun hh => h hh.1)]
      · intro i hi hib
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hib h2.symm
      · intro hb
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hb (Finset.mem_range.mpr (by have := l.isLt; omega))
    ]
    rw [Lfun, Matrix.of_apply]
    by_cases h : (k:ℕ) = (l:ℕ)+1
    · rw [if_pos h]
      rw [if_pos ⟨h, by omega⟩]
    · rw [if_neg h, if_neg (fun hh => h hh.1)]
  rw [hsum]
  abel


private lemma Lfun_eq_sum (n : ℕ) :
    Lfun n = ∑ i : Fin (n-1), Matrix.single ⟨(i:ℕ)+1, by omega⟩ ⟨(i:ℕ), by omega⟩ (1) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases hb : (b:ℕ) < n - 1
  swap
  · have hsum : ∑ i : Fin (n-1), Matrix.single (⟨(i:ℕ)+1, by omega⟩ : Fin n) ⟨(i:ℕ), by omega⟩ (1:ℂ) a b = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [Matrix.single, Matrix.of_apply, if_neg]
      rintro ⟨h1, h2⟩
      have hb' : ((⟨(i:ℕ), by omega⟩ : Fin (n-1)) : ℕ) = (b:ℕ) := congrArg Fin.val h2
      have hi : (i:ℕ) < n - 1 := i.isLt
      have h5 : ((⟨(i:ℕ), by omega⟩ : Fin (n-1)) : ℕ) = (i:ℕ) := rfl
      omega
    rw [hsum]
    rw [Lfun, Matrix.of_apply]
    rw [if_neg]
    intro h
    have ha : (a:ℕ) < n := a.isLt
    omega
  rw [Finset.sum_eq_single (⟨(b:ℕ), hb⟩ : Fin (n-1))]
  · rw [Lfun, Matrix.of_apply, Matrix.single, Matrix.of_apply]
    by_cases h : (a:ℕ) = (b:ℕ) + 1
    · rw [if_pos h]
      have h1 : (⟨(b:ℕ)+1, by omega⟩ : Fin n) = a := Fin.ext h.symm
      rw [if_pos ⟨h1, rfl⟩]
    · rw [if_neg h]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have hv : ((⟨(b:ℕ)+1, by omega⟩ : Fin n) : ℕ) = ((b:ℕ) : ℕ) + 1 := rfl
      rw [h1] at hv
      exact h hv
  · intro i _ hib
    rw [Matrix.single, Matrix.of_apply, if_neg]
    rintro ⟨h1, h2⟩
    exact hib (Fin.ext (by simpa using congrArg Fin.val h2))
  · intro hb'
    exact absurd (Finset.mem_univ _) hb'


theorem hermitianMatrix_properties (n : ℕ) (hn : 2 ≤ n) :
    (hermitianMatrix n)ᵀ = hermitianMatrix n ∧ (contractMatrix n).det = 1 + Complex.I ∧
      (hermitianMatrix n).det ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext k l
    unfold hermitianMatrix
    rw [Matrix.transpose_apply]
    by_cases hkl : k = l
    · rw [hkl]
    · rw [if_neg hkl, if_neg (Ne.symm hkl)]
      by_cases hlt : (k : ℕ) < (l : ℕ)
      · rw [if_pos hlt, if_neg (by omega : ¬ (l : ℕ) < (k : ℕ))]
      · rw [if_neg hlt, if_pos (by omega : (l : ℕ) < (k : ℕ))]
  · -- `det Q = ∏ᵢ det Pᵢ = 1^(n-1) * (1 - i) * 1^(n-1) * i = 1 + i`.
    exact contractMatrix_det n (by omega)
  · -- `det A ≠ 0`, via `H = Qᵀ A Q` and diagonal dominance of `H`.
    sorry

/-- 19. Example (continued): `Qᵀ A Q = H` for `n ≥ 3`. -/
theorem hermitianMatrix_congruence (n : ℕ) (hn : 3 ≤ n) :
    (contractMatrix n)ᵀ * hermitianMatrix n * contractMatrix n = hMatrix n := by
  sorry

/-- 19. Example (continued): `det (hermitianMatrix 2) = 3 - 4i`. -/
theorem hermitianMatrix_det_two : (hermitianMatrix 2).det = 3 - Complex.I * 4 := by
  rw [Matrix.det_fin_two]
  simp [hermitianMatrix]
  norm_num [Complex.ext_iff]

/-- 19. Example (continued): `det (hermitianMatrix 3) = -50 - 10i`. -/
theorem hermitianMatrix_det_three : (hermitianMatrix 3).det = -50 - Complex.I * 10 := by
  rw [Matrix.det_fin_three]
  simp [hermitianMatrix]
  norm_num [Complex.ext_iff, Complex.I_mul_I]

/-! ## Discriminants, resultants and symmetric polynomials -/

/-- The polynomial attached to the coefficient sequence `a` of degree `d`. -/
noncomputable def polyOf (d : ℕ) (a : ℕ → ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (a k) * Polynomial.X ^ (d - k)

/-- The polynomial `Δ(a₀,…,aₙ) = (-1)^{n(n-1)/2} det (T(f;n))` attached to `f`. -/
noncomputable def Delta (n : ℕ) (a : ℕ → ℤ) : ℤ :=
  (-1) ^ (n * (n - 1) / 2) * (Tmat n a).det

/-! ### Helper lemmas about `coeffOf` -/

private lemma coeffOf_cons_succ (n : ℕ) (a : ℕ → ℤ) (k : ℤ) :
    coeffOf (fun k => if k = 0 then 0 else a (k - 1)) (n + 1) (k + 1) = coeffOf a n k := by
  unfold coeffOf
  by_cases hk : 0 ≤ k
  · have hk1 : 0 ≤ k + 1 := by omega
    have htn : (k + 1).toNat = k.toNat + 1 := by omega
    by_cases hle : k ≤ (n : ℤ)
    · have hout : k + 1 ≤ ((n + 1 : ℕ) : ℤ) := by omega
      rw [if_pos ⟨hk1, hout⟩, htn]
      show (if k.toNat + 1 = 0 then 0 else a (k.toNat + 1 - 1)) = _
      rw [if_neg (by omega : k.toNat + 1 ≠ 0)]
      rw [show k.toNat + 1 - 1 = k.toNat from by omega]
      rw [if_pos ⟨hk, hle⟩]
    · rw [if_neg (by omega : ¬ (0 ≤ k + 1 ∧ k + 1 ≤ ((n + 1 : ℕ) : ℤ)))]
      rw [if_neg (by omega : ¬ (0 ≤ k ∧ k ≤ ((n : ℕ) : ℤ)))]
  · have hneg : k ≤ -1 := by omega
    rw [if_neg (by omega : ¬ (0 ≤ k ∧ k ≤ ((n : ℕ) : ℤ)))]
    rcases eq_or_lt_of_le hneg with h | h
    · subst h
      rw [if_pos ⟨by omega, by omega⟩]
      norm_num
    · rw [if_neg]
      omega

private lemma coeffOf_cons_self (n : ℕ) (a : ℕ → ℤ) (k : ℤ) :
    coeffOf (fun k => if k = 0 then 0 else a (k - 1)) (n + 1) k
      = if k = 0 then 0 else coeffOf a n (k - 1) := by
  by_cases hk : k = 0
  · subst hk
    unfold coeffOf
    rw [if_pos ⟨le_rfl, by omega⟩]
    rfl
  · rw [if_neg hk]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [show k' + 1 - 1 = k' from by ring]
    exact coeffOf_cons_succ n a k'

private lemma coeffOf_cons_sub_one (n : ℕ) (a : ℕ → ℤ) (K : ℤ) :
    coeffOf (fun k => if k = 0 then 0 else a (k - 1)) (n + 1) K = coeffOf a n (K - 1) := by
  rw [coeffOf_cons_self]
  by_cases hK : K = 0
  · subst hK
    rw [if_pos rfl]
    have h0 : coeffOf a n (0 - 1) = 0 := by
      unfold coeffOf
      rw [if_neg]
      omega
    rw [h0]
  · rw [if_neg hK]

private lemma coeffOf_eq_zero_of_neg {a : ℕ → ℤ} {n : ℕ} {K : ℤ} (h : K < 0) :
    coeffOf a n K = 0 := by
  unfold coeffOf
  rw [if_neg]
  omega

private lemma coeffOf_eq_zero_of_gt {a : ℕ → ℤ} {n : ℕ} {K : ℤ} (h : (n : ℤ) < K) :
    coeffOf a n K = 0 := by
  unfold coeffOf
  rw [if_neg]
  omega


/-! ### Entrywise description of `Tmat` -/

private lemma Tmat_row0 (N : ℕ) (a : ℕ → ℤ) (hN : 1 ≤ N) (j : Fin (2 * N - 1)) :
    Tmat N a ⟨0, by omega⟩ j
      = if (j : ℕ) = 0 then 1 else if (j : ℕ) = N - 1 then (N : ℤ) else 0 := by
  unfold Tmat
  rw [if_pos rfl]

private lemma Tmat_col0 (N : ℕ) (a : ℕ → ℤ) (hN : 1 ≤ N) (i : Fin (2 * N - 1))
    (hi : (i : ℕ) ≠ 0) :
    Tmat N a i ⟨0, by omega⟩ = coeffOf a N (i : ℤ) := by
  unfold Tmat
  rw [if_neg hi, if_pos (show ((⟨0, by omega⟩ : Fin (2 * N - 1)) : ℕ) ≤ N - 2 from by
    show (0:ℕ) ≤ N - 2
    omega)]
  congr 1

private lemma Tmat_entry (N : ℕ) (a : ℕ → ℤ) (i j : Fin (2 * N - 1))
    (hi : (i : ℕ) ≠ 0) :
    Tmat N a i j = if (j : ℕ) ≤ N - 2 then coeffOf a N ((i : ℤ) - (j : ℤ))
      else (1 - ((i : ℤ) - (j : ℤ))) * coeffOf a N ((i : ℤ) - (j : ℤ) + N - 1) := by
  unfold Tmat
  rw [if_neg hi]

/-- Entry formula for `Tmat (m+2) (0 :: a)` away from row `0`. -/
private lemma Tmat_cons_entry (m : ℕ) (a : ℕ → ℤ) (i j : Fin (2 * (m + 2) - 1))
    (hi : (i : ℕ) ≠ 0) :
    Tmat (m + 2) (fun k => if k = 0 then 0 else a (k - 1)) i j
      = if (j : ℕ) ≤ m then coeffOf a (m + 1) ((i : ℤ) - (j : ℤ) - 1)
        else (1 - ((i : ℤ) - (j : ℤ))) * coeffOf a (m + 1) ((i : ℤ) - (j : ℤ) + m) := by
  unfold Tmat
  rw [if_neg hi]
  by_cases hj : (j : ℕ) ≤ (m + 2) - 2
  · rw [if_pos hj, if_pos (by omega : (j : ℕ) ≤ m)]
    exact coeffOf_cons_sub_one (m + 1) a ((i : ℤ) - (j : ℤ))
  · rw [if_neg hj, if_neg (by omega : ¬ (j : ℕ) ≤ m)]
    have h : ((i : ℤ) - (j : ℤ) + ((m + 2 : ℕ) : ℤ) - 1)
        = ((i : ℤ) - (j : ℤ) + (m : ℤ)) + 1 := by
      push_cast
      ring
    rw [h, coeffOf_cons_succ]

/-- Row `0` of `Tmat (m+2) (0 :: a)`. -/
private lemma Tmat_cons_row0 (m : ℕ) (a : ℕ → ℤ) (j : Fin (2 * (m + 2) - 1)) :
    Tmat (m + 2) (fun k => if k = 0 then 0 else a (k - 1)) ⟨0, by omega⟩ j
      = if (j : ℕ) = 0 then 1 else if (j : ℕ) = m + 1 then ((m + 2 : ℕ) : ℤ) else 0 := by
  rw [Tmat_row0 (m + 2) _ (by omega) j]
  rfl

/-! ### Row reduction preserves the determinant -/

private lemma det_rowReduce (N : ℕ) (hN : 1 ≤ N) (A : Matrix (Fin N) (Fin N) ℤ) :
    (Matrix.det (fun i j => if i = ⟨0, by omega⟩ then A i j
      else A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j)) = A.det := by
  classical
  have key : ∀ s : Finset (Fin N), (⟨0, by omega⟩ : Fin N) ∉ s →
      (Matrix.det (fun i j => if i ∈ s then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j
        else A i j)) = A.det := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert k s hk ih =>
      intro h0
      have hk0 : k ≠ ⟨0, by omega⟩ := by intro h; exact h0 (h ▸ Finset.mem_insert_self _ _)
      have h0' : (⟨0, by omega⟩ : Fin N) ∉ s := by
        intro h; exact h0 (Finset.mem_insert_of_mem h)
      have hM : (fun i j => if i ∈ insert k s
            then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j else A i j)
          = Matrix.updateRow (fun i j => if i ∈ s
              then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j else A i j) k
                (fun j => A k j - A k ⟨0, by omega⟩ * A ⟨0, by omega⟩ j) := by
        ext i j
        show (if i ∈ insert k s then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j else A i j)
          = Matrix.updateRow (fun i j => if i ∈ s
              then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j else A i j) k
                (fun j => A k j - A k ⟨0, by omega⟩ * A ⟨0, by omega⟩ j) i j
        rw [Matrix.updateRow_apply]
        by_cases hi : i = k
        · subst hi
          rw [if_pos rfl, if_pos (Finset.mem_insert_self _ _)]
        · rw [if_neg hi]
          by_cases his : i ∈ s
          · rw [if_pos (Finset.mem_insert_of_mem his), if_pos his]
          · rw [if_neg (by simp [his, hi]), if_neg his]
      rw [hM]
      have hM0 : (fun j => A k j - A k ⟨0, by omega⟩ * A ⟨0, by omega⟩ j)
          = (fun j => (fun i j => if i ∈ s then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j
                else A i j) k j
              + (-A k ⟨0, by omega⟩) • (fun i j => if i ∈ s
                then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j else A i j)
                  ⟨0, by omega⟩ j) := by
        funext j
        rw [show (fun i j => if i ∈ s then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j
            else A i j) k j = A k j from by
          show (if k ∈ s then A k j - A k ⟨0, by omega⟩ * A ⟨0, by omega⟩ j else A k j) = A k j
          rw [if_neg hk]]
        rw [show (fun i j => if i ∈ s then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j
            else A i j) ⟨0, by omega⟩ j = A ⟨0, by omega⟩ j from by
          show (if _ ∈ s then _ - _ * A ⟨0, by omega⟩ j else A ⟨0, by omega⟩ j) = A ⟨0, by omega⟩ j
          rw [if_neg h0']]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      set M := (fun i j => if i ∈ s then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j
        else A i j) with hMdef
      have hrow : (fun j => A k j - A k ⟨0, by omega⟩ * A ⟨0, by omega⟩ j)
          = (M k + (-A k ⟨0, by omega⟩) • M ⟨0, by omega⟩) := by
        funext j
        simp only [hMdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [if_neg hk, if_neg h0']
        ring
      rw [hrow]
      rw [Matrix.det_updateRow_add]
      rw [Matrix.det_updateRow_smul]
      rw [Matrix.det_updateRow_eq_zero (i := ⟨0, by omega⟩) (j := k) (Ne.symm hk0)]
      rw [mul_zero, add_zero]
      rw [Matrix.updateRow_eq_self]
      exact ih h0'
  have h := key (Finset.univ.erase (⟨0, by omega⟩ : Fin N)) (Finset.not_mem_erase _ _)
  rw [show (fun i j => if i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin N))
        then A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j else A i j)
      = (fun i j => if i = ⟨0, by omega⟩ then A i j
          else A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j) from by
    funext i j
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      rw [if_neg (Finset.not_mem_erase _ _), if_pos rfl]
    · rw [if_pos (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩), if_neg hi]] at h
  exact h
set_option maxHeartbeats 2000000 in
private lemma Tmat_cons_det (m : ℕ) (a : ℕ → ℤ) :
    (Tmat (m + 2) (fun k => if k = 0 then 0 else a (k - 1))).det
      = (-1) ^ (m + 1) * a 0 ^ 2 * (Tmat (m + 1) a).det := by
  classical
  let A : Matrix (Fin (2 * (m + 2) - 1)) (Fin (2 * (m + 2) - 1)) ℤ :=
    Tmat (m + 2) (fun k => if k = 0 then 0 else a (k - 1))
  let B : Matrix (Fin (2 * (m + 2) - 1)) (Fin (2 * (m + 2) - 1)) ℤ :=
    fun i j => if i = ⟨0, by omega⟩ then A i j
      else A i j - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j
  have hA00 : A ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    show Tmat (m + 2) (fun k => if k = 0 then 0 else a (k - 1)) ⟨0, by omega⟩ ⟨0, by omega⟩ = 1
    rfl
  have hA0j : ∀ j : Fin (2 * (m + 2) - 1), A ⟨0, by omega⟩ j
      = if (j : ℕ) = 0 then 1 else if (j : ℕ) = m + 1 then ((m + 2 : ℕ) : ℤ) else 0 := by
    intro j
    show Tmat (m + 2) (fun k => if k = 0 then 0 else a (k - 1)) ⟨0, by omega⟩ j = _
    exact Tmat_cons_row0 m a j
  have hB0 : ∀ j, B ⟨0, by omega⟩ j = A ⟨0, by omega⟩ j := by
    intro j; show (if _ = _ then _ else _) = _; rw [if_pos rfl]
  have hBi0 : ∀ i : Fin (2 * (m + 2) - 1), i ≠ ⟨0, by omega⟩ → B i ⟨0, by omega⟩ = 0 := by
    intro i hi
    show (if i = ⟨0, by omega⟩ then A i ⟨0, by omega⟩
      else A i ⟨0, by omega⟩ - A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ ⟨0, by omega⟩) = 0
    rw [if_neg hi, hA00]
    ring
  have hdetBA : B.det = A.det := by
    exact det_rowReduce _ (by omega) A
  let M1 : Matrix (Fin (2 * m + 2)) (Fin (2 * m + 2)) ℤ :=
    B.submatrix Fin.succ Fin.succ
  have hdetM1 : B.det = M1.det := by
    have h := det_succ_column_zero (n := 2 * m + 2) B
    rw [show B.det = ∑ i : Fin ((2 * m + 2) + 1), (-1) ^ (i : ℕ) * B i ⟨0, by omega⟩
        * (B.submatrix i.succAbove Fin.succ).det from h]
    have hM1def : M1 = B.submatrix Fin.succ Fin.succ := rfl
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin ((2 * m + 2) + 1))]
    · show (1 : ℤ) * B ⟨0, by omega⟩ ⟨0, by omega⟩
          * (B.submatrix (Fin.succAbove ⟨0, by omega⟩) Fin.succ).det = M1.det
      rw [hB0, hA00]
      norm_num
      rw [hM1def]
      rfl
    · intro b _ hb
      have hb' : b ≠ ⟨0, by omega⟩ := hb
      rw [hBi0 b hb']
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  -- The single nonzero entry of row `0` of `M1`
  have hM1row : ∀ j : Fin (2 * m + 2),
      M1 ⟨0, by omega⟩ j = if j = ⟨m, by omega⟩ then -a 0 else 0 := by
    intro j
    have hM1apply : M1 ⟨0, by omega⟩ j = B ⟨1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ := rfl
    have hA10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ = a 0 := by
      show Tmat (m + 2) (fun k => if k = 0 then 0 else a (k - 1)) ⟨1, by omega⟩ ⟨0, by omega⟩ = a 0
      rw [Tmat_cons_entry m a ⟨1, by omega⟩ ⟨0, by omega⟩ (by norm_num),
        if_pos (by omega : (0 : ℕ) ≤ m)]
      show coeffOf a (m + 1) ((1 : ℤ) - 0 - 1) = a 0
      rw [show (1 : ℤ) - 0 - 1 = 0 from by ring]
      unfold coeffOf
      rw [if_pos ⟨le_rfl, by omega⟩]
      rfl
    have hA0 : A ⟨0, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩
        = if (j : ℕ) = m then ((m + 2 : ℕ) : ℤ) else 0 := by
      rw [hA0j]
      by_cases hj : (j : ℕ) = m
      · rw [if_neg (by omega : (j : ℕ) + 1 ≠ 0), if_pos (by omega : (j : ℕ) + 1 = m + 1), hj, if_pos rfl]
      · rw [if_neg (by omega : (j : ℕ) + 1 ≠ 0), if_neg (by omega : (j : ℕ) + 1 ≠ m + 1), if_neg hj]
    have hA1 : A ⟨1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩
        = if (j : ℕ) + 1 ≤ m then 0 else ((j : ℕ) + 1 : ℤ) * coeffOf a (m + 1) ((m : ℤ) - j) := by
      show Tmat (m + 2) (fun k => if k = 0 then 0 else a (k - 1))
        ⟨1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ = _
      rw [Tmat_cons_entry m a ⟨1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ (by norm_num)]
      by_cases hjm : (j : ℕ) + 1 ≤ m
      · rw [if_pos hjm, if_pos hjm]
        apply coeffOf_eq_zero_of_neg
        push_cast
        omega
      · rw [if_neg hjm, if_neg hjm]
        have hcast : ((⟨↑j + 1, by omega⟩ : Fin (2 * (m + 2) - 1)) : ℤ) = (j : ℤ) + 1 := by
          push_cast
          ring
        rw [hcast]
        norm_num
        ring
    rw [hM1apply]
    show (if _ = _ then _ else A ⟨1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩
        - A ⟨1, by omega⟩ ⟨0, by omega⟩ * A ⟨0, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩)
      = if j = ⟨m, by omega⟩ then -a 0 else 0
    rw [if_neg (by intro h; have hv := congrArg Fin.val h; simp at hv)]
    rw [hA10, hA1]
    by_cases hj : (j : ℕ) = m
    · have hc : coeffOf a (m + 1) ((m : ℤ) - j) = a 0 := by
        rw [show (m : ℤ) - j = 0 from by rw [hj]; ring]
        unfold coeffOf
        rw [if_pos ⟨le_rfl, by omega⟩]
        rfl
      rw [if_neg (by omega : ¬ (j : ℕ) + 1 ≤ m), hc, hA0, if_pos hj,
        if_pos (Fin.ext hj)]
      push_cast
      rw [hj]
      ring
    · rw [hA0]
      rw [if_neg hj]
      by_cases hlt : (j : ℕ) + 1 ≤ m
      · rw [if_pos hlt, if_neg (by intro h; exact hj (congrArg Fin.val h))]
        ring
      · rw [if_neg hlt, if_neg (by intro h; exact hj (congrArg Fin.val h))]
        have hc : coeffOf a (m + 1) ((m : ℤ) - j) = 0 := by
          apply coeffOf_eq_zero_of_neg
          push_cast
          omega
        rw [hc]
        ring
  let M2 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ :=
    M1.submatrix Fin.succ (fun j => (⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j)
  have hcv : ∀ j : Fin (2 * m + 1),
      ((((⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j).succ : Fin (2 * m + 3)) : ℕ)
        = if (j : ℕ) < m then (j : ℕ) + 1 else (j : ℕ) + 2 := by
    intro j
    by_cases h : (j : ℕ) < m
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using h), if_pos h]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simpa using Nat.le_of_not_lt h),
        if_neg h]
      rfl
  have hA0c : ∀ j : Fin (2 * m + 1),
      A ⟨0, by omega⟩
        ⟨(((⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j).succ : Fin (2 * m + 3)), by omega⟩ = 0 := by
    intro j
    rw [hA0j, hcv]
    by_cases h : (j : ℕ) < m
    · rw [if_pos h, if_neg (by omega : (j : ℕ) + 1 ≠ 0),
        if_neg (by omega : (j : ℕ) + 1 ≠ m + 1)]
    · rw [if_neg h, if_neg (by omega : (j : ℕ) + 2 ≠ 0),
        if_neg (by omega : (j : ℕ) + 2 ≠ m + 1)]
  have hA2j : ∀ (i j : Fin (2 * m + 1)),
      A ⟨(i : ℕ) + 2, by omega⟩
        ⟨(((⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j).succ : Fin (2 * m + 3)), by omega⟩
        = if (j : ℕ) < m then coeffOf a (m + 1) ((i : ℤ) - (j : ℤ))
          else (1 - ((i : ℤ) - (j : ℤ))) * coeffOf a (m + 1) ((i : ℤ) - (j : ℤ) + m) := by
    intro i j
    show Tmat (m + 2) (fun k => if k = 0 then 0 else a (k - 1))
      ⟨(i : ℕ) + 2, by omega⟩
      ⟨(((⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j).succ : Fin (2 * m + 3)), by omega⟩ = _
    by_cases h : (j : ℕ) < m
    · have hcol : (⟨(((⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j).succ : Fin (2 * m + 3)),
          by omega⟩ : Fin (2 * (m + 2) - 1)) = ⟨(j : ℕ) + 1, by omega⟩ :=
        Fin.ext (by rw [hcv j, if_pos h])
      rw [hcol, if_pos h]
      rw [Tmat_cons_entry m a ⟨(i : ℕ) + 2, by omega⟩
        ⟨(j : ℕ) + 1, by omega⟩ (by show (i : ℕ) + 2 ≠ 0; omega)]
      rw [if_pos (by omega : (j : ℕ) + 1 ≤ m)]
      congr 1
      push_cast
      ring
    · have hcol : (⟨(((⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j).succ : Fin (2 * m + 3)),
          by omega⟩ : Fin (2 * (m + 2) - 1)) = ⟨(j : ℕ) + 2, by omega⟩ :=
        Fin.ext (by rw [hcv j, if_neg h])
      rw [hcol, if_neg h]
      rw [Tmat_cons_entry m a ⟨(i : ℕ) + 2, by omega⟩
        ⟨(j : ℕ) + 2, by omega⟩ (by show (i : ℕ) + 2 ≠ 0; omega)]
      rw [if_neg (by omega : ¬ (j : ℕ) + 2 ≤ m)]
      rw [show ((⟨(i : ℕ) + 2, by omega⟩ : Fin (2 * (m + 2) - 1)) : ℤ) = (i : ℤ) + 2 from by
        push_cast; ring]
      rw [show ((⟨(j : ℕ) + 2, by omega⟩ : Fin (2 * (m + 2) - 1)) : ℤ) = (j : ℤ) + 2 from by
        push_cast; ring]
      congr 2 <;> ring
  have hAi0 : ∀ i : Fin (2 * m + 1),
      A ⟨(i : ℕ) + 2, by omega⟩ ⟨0, by omega⟩ = coeffOf a (m + 1) ((i : ℕ) + 1) := by
    intro i
    show Tmat (m + 2) (fun k => if k = 0 then 0 else a (k - 1))
      ⟨(i : ℕ) + 2, by omega⟩ ⟨0, by omega⟩ = _
    rw [Tmat_cons_entry m a ⟨(i : ℕ) + 2, by omega⟩ ⟨0, by omega⟩
      (by show (i : ℕ) + 2 ≠ 0; omega)]
    rw [if_pos (by omega : (0 : ℕ) ≤ m)]
    rw [show ((⟨0, by omega⟩ : Fin (2 * (m + 2) - 1)) : ℤ) = 0 from rfl]
    rw [show ((⟨(i : ℕ) + 2, by omega⟩ : Fin (2 * (m + 2) - 1)) : ℤ) = (i : ℤ) + 2 from by
      push_cast; ring]
    congr 1
    push_cast
    ring
  have hM2 : M2 = Matrix.updateRow (Tmat (m + 1) a) ⟨0, by omega⟩
      (a 0 • (Tmat (m + 1) a) ⟨0, by omega⟩) := by
    ext i j
    have hL : M2 i j = B ⟨(i : ℕ) + 2, by omega⟩
        ⟨(((⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j).succ : Fin (2 * m + 3)), by omega⟩ := rfl
    rw [hL]
    have hBeq : B ⟨(i : ℕ) + 2, by omega⟩
        ⟨(((⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j).succ : Fin (2 * m + 3)), by omega⟩
        = A ⟨(i : ℕ) + 2, by omega⟩
            ⟨(((⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j).succ : Fin (2 * m + 3)), by omega⟩
          - A ⟨(i : ℕ) + 2, by omega⟩ ⟨0, by omega⟩
            * A ⟨0, by omega⟩
              ⟨(((⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove j).succ : Fin (2 * m + 3)), by omega⟩ := by
      show (if _ = _ then _ else _) = _
      rw [if_neg (by intro h; have hv := congrArg Fin.val h; simp at hv)]
    rw [hBeq, hA0c j, mul_zero, sub_zero, hA2j i j]
    have hupd : ∀ (i : Fin (2 * (m + 1) - 1)), (Tmat (m + 1) a).updateRow ⟨0, by omega⟩
        (a 0 • (Tmat (m + 1) a) ⟨0, by omega⟩) i j
        = if (i : ℕ) = 0 then a 0 * (Tmat (m + 1) a) ⟨0, by omega⟩ j else (Tmat (m + 1) a) i j := by
      intro i
      rw [Matrix.updateRow_apply]
      by_cases hh : i = ⟨0, by omega⟩
      · rw [if_pos hh]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [if_pos (by rw [hh] : (i : ℕ) = 0)]
      · rw [if_neg hh]
        rw [if_neg (by intro h; exact hh (Fin.ext (by simpa using h)))]
    by_cases hiF : i = (⟨0, by omega⟩ : Fin (2 * (m + 1) - 1))
    · rw [hiF, Matrix.updateRow_self]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (Tmat (m + 1) a ⟨0, by omega⟩) j
          = if (j : ℕ) = 0 then 1 else if (j : ℕ) = m then ((m + 1 : ℕ) : ℤ) else 0 from
        Tmat_row0 (m + 1) a (by omega) j]
      by_cases h : (j : ℕ) < m
      · rw [if_pos h]
        rw [if_neg (by omega : (j : ℕ) ≠ m)]
        by_cases hj0 : (j : ℕ) = 0
        · rw [if_pos hj0]
          have h0j : ((0 : ℕ) : ℤ) - (j : ℤ) = 0 := by
            rw [show (j : ℤ) = 0 from by exact_mod_cast hj0]; ring
          rw [h0j]
          unfold coeffOf
          rw [if_pos ⟨le_rfl, by omega⟩]
          norm_num
        · rw [if_neg hj0]
          have hneg : ((0 : ℕ) : ℤ) - (j : ℤ) < 0 := by
            have : 0 < (j : ℤ) := by
              have : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
              exact_mod_cast this
            omega
          rw [coeffOf_eq_zero_of_neg hneg]
          ring
      · rw [if_neg h]
        by_cases hjm : (j : ℕ) = m
        · rw [if_pos hjm]
          by_cases hj0 : (j : ℕ) = 0
          · rw [if_pos hj0]
            have hc : coeffOf a (m + 1) (((0 : ℕ) : ℤ) - (j : ℤ) + m) = a 0 := by
              rw [show ((0 : ℕ) : ℤ) - (j : ℤ) + m = 0 from by
                rw [show (j : ℤ) = (m : ℤ) from by exact_mod_cast hjm]; ring]
              unfold coeffOf
              rw [if_pos ⟨le_rfl, by omega⟩]
              rfl
            rw [hc]
            have hm0 : m = 0 := by omega
            have hj0' : j = (⟨0, by omega⟩ : Fin (2*m+1)) := Fin.ext hj0
            rw [hj0']
            subst hm0
            norm_num
          · rw [if_neg hj0]
            have hc : coeffOf a (m + 1) (((0 : ℕ) : ℤ) - (j : ℤ) + m) = a 0 := by
              rw [show ((0 : ℕ) : ℤ) - (j : ℤ) + m = 0 from by
                rw [show (j : ℤ) = (m : ℤ) from by exact_mod_cast hjm]; ring]
              unfold coeffOf
              rw [if_pos ⟨le_rfl, by omega⟩]
              rfl
            rw [hc]
            rw [show (j : ℤ) = (m : ℤ) from by exact_mod_cast hjm]
            push_cast
            ring
        · rw [if_neg hjm]
          have hneg : ((0 : ℕ) : ℤ) - (j : ℤ) + m < 0 := by
            have : m < (j : ℤ) := by
              have hj : m < (j : ℕ) := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (Ne.symm hjm)
              exact_mod_cast hj
            omega
          rw [if_neg (by omega : (j : ℕ) ≠ 0)]
          rw [coeffOf_eq_zero_of_neg hneg]
          ring
    · rw [Matrix.updateRow_ne hiF]
      have hiv : (i : ℕ) ≠ 0 := by
        intro hh; exact hiF (Fin.ext (by simpa using hh))
      rw [Tmat_entry (m + 1) a i j hiv]
      by_cases h : (j : ℕ) < m
      · rw [if_pos h]
        rw [if_pos (by omega : (j : ℕ) ≤ (m + 1) - 2)]
      · rw [if_neg h]
        rw [if_neg (by omega : ¬ (j : ℕ) ≤ (m + 1) - 2)]
        rw [show ((i : ℤ) - (j : ℤ) + ((m + 1 : ℕ) : ℤ) - 1) = ((i : ℤ) - (j : ℤ) + m) from by
          push_cast
          ring]
  have hdetM2 : M2.det = a 0 * (Tmat (m + 1) a).det := by
    rw [hM2, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    rfl
  have hdetM1row : M1.det = (-1) ^ m * (-a 0) * M2.det := by
    have h := det_succ_row M1 (⟨0, by omega⟩ : Fin (2 * m + 2))
    rw [show M1.det = ∑ j : Fin (2 * m + 2), (-1) ^ ((⟨0, by omega⟩ : Fin (2 * m + 2)) + j : ℕ)
        * M1 ⟨0, by omega⟩ j
        * (M1.submatrix (⟨0, by omega⟩ : Fin (2 * m + 2)).succAbove j.succAbove).det from h]
    rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (2 * m + 2))]
    · rw [hM1row]
      rw [if_pos rfl]
      rw [show ((⟨0, by omega⟩ : Fin (2 * m + 2)) : ℕ) + ((⟨m, by omega⟩ : Fin (2 * m + 2)) : ℕ) = m from by
        simp only [Fin.val_zero, Fin.val_mk, Nat.zero_add]]
      rw [show M1.submatrix (⟨0, by omega⟩ : Fin (2 * m + 2)).succAbove
          (⟨m, by omega⟩ : Fin (2 * m + 2)).succAbove = M2 from rfl]
    · intro b _ hb
      rw [hM1row]
      rw [if_neg hb]
      ring
    · intro h; exact absurd (Finset.mem_univ _) h
  change A.det = (-1) ^ (m + 1) * a 0 ^ 2 * (Tmat (m + 1) a).det
  rw [← hdetBA]
  rw [hdetM1]
  rw [hdetM1row]
  rw [hdetM2]
  ring

private lemma half_arith (m : ℕ) :
    (m + 2) * (m + 2 - 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
  have hn : m + 2 - 1 = m + 1 := by omega
  rw [hn, mul_comm (m + 2) (m + 1)]
  rw [show (m + 1) * (m + 2) = (m + 1) * 2 + (m + 1) * m from by ring]
  rw [Nat.add_div_of_dvd_right (dvd_mul_left 2 _)]
  rw [show (m + 1) * 2 / 2 = m + 1 from by
    rw [mul_comm, Nat.mul_div_right _ (by norm_num : 0 < 2)]]
  rw [add_comm]

private lemma neg_one_pow_sq (k : ℕ) : ((-1 : ℤ) ^ (k + 1)) ^ 2 = 1 := by
  rw [pow_two, ← pow_add, show k + 1 + (k + 1) = 2 * (k + 1) from by ring, pow_mul]
  norm_num

/-- 20. Example: `Δ(0,a₁,…,aₙ) = a₁² Δ(a₁,…,aₙ)` for `n ≥ 2`.

Here `a` is the coefficient sequence of the shorter polynomial
(`a₀, a₁, …` standing for `a₁, …, aₙ` of the book) and `Delta n` is the book's
`Δ` on `n + 1` coefficients, so this is exactly the book's identity under the
relabeling `a 0 ↔ a₁`, `Δₙ ↔ Δ_{n-1}`. -/
theorem Delta_zero_cons (n : ℕ) (hn : 2 ≤ n) (a : ℕ → ℤ) :
    Delta n (fun k => if k = 0 then 0 else a (k - 1))
      = a 0 ^ 2 * Delta (n - 1) a := by
  set_option maxHeartbeats 1000000 in
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Delta, Delta]
  rw [show (m + 2 - 1) = m + 1 from by omega]
  rw [show (m + 1 - 1) = m from by omega]
  rw [Tmat_cons_det m a]
  have hhalf : (m + 2) * (m + 1) / 2 = (m + 1) * m / 2 + (m + 1) := half_arith m
  rw [hhalf]
  rw [pow_add]
  have hsq : ((-1 : ℤ) ^ (m + 1)) ^ 2 = 1 := neg_one_pow_sq m
  calc (-1 : ℤ) ^ ((m + 1) * m / 2) * (-1 : ℤ) ^ (m + 1)
        * ((-1) ^ (m + 1) * a 0 ^ 2 * (Tmat (m + 1) a).det)
      = (-1 : ℤ) ^ ((m + 1) * m / 2) * ((-1) ^ (m + 1) * (-1) ^ (m + 1))
        * a 0 ^ 2 * (Tmat (m + 1) a).det := by ring
    _ = (-1 : ℤ) ^ ((m + 1) * m / 2) * (((-1) ^ (m + 1)) ^ 2)
        * a 0 ^ 2 * (Tmat (m + 1) a).det := by
        rw [← pow_two]
    _ = a 0 ^ 2 * ((-1 : ℤ) ^ ((m + 1) * m / 2) * (Tmat (m + 1) a).det) := by
        rw [hsq]
        ring

/-- 20. Example (continued): for `n = 2`, `Δ(a,b,c) = b² - 4ac`. -/
theorem Delta_two (a b c : ℤ) :
    Delta 2 (fun k => if k = 0 then a else if k = 1 then b else c) = b ^ 2 - 4 * a * c := by
  have h : Delta 2 (fun k => if k = 0 then a else if k = 1 then b else c)
      = -(Tmat 2 (fun k => if k = 0 then a else if k = 1 then b else c)).det := by
    rw [Delta]
    norm_num
  rw [h]
  have e : Tmat 2 (fun k => if k = 0 then a else if k = 1 then b else c)
      = !![1, 2, 0; b, b, 2*a; c, 0, b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Tmat, coeffOf]
  rw [e]
  have hdet : (!![1, 2, 0; b, b, 2*a; c, 0, b] : Matrix (Fin 3) (Fin 3) ℤ).det = -(b^2 - 4*a*c) := by
    rw [Matrix.det_fin_three]
    simp
    ring
  rw [hdet]
  ring

/-- 20. Example (continued): `Δ(b,c) = 1` for a linear polynomial. -/
theorem Delta_one (b c : ℤ) : Delta 1 (fun k => if k = 0 then b else c) = 1 := by
  have e : Tmat 1 (fun k => if k = 0 then b else c) = (fun _ _ : Fin 1 => (1:ℤ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Tmat]
  show (-1) ^ (1 * (1 - 1) / 2) * (Tmat 1 (fun k => if k = 0 then b else c)).det = 1
  rw [e]
  simp

/-- The product of coefficient sequences. -/
def polyMul (p q : ℕ → ℤ) : ℕ → ℤ := fun k => ∑ i ∈ Finset.range (k + 1), p i * q (k - i)

/-- 21. Example: multiplicativity of the resultant in the first argument,
`det S(f₁f₂, g; p+q, r) = det S(f₁,g;p,r) · det S(f₂,g;q,r)`.

Still open. The straightforward induction on `r` (with the support lemma
`evalPoly (p+q) (polyMul a b) x = evalPoly p a x * evalPoly q b x`) reaches the
step where `c` is truncated at `r+1` while the recursion `resultant_recursive`
needs it truncated at `r`: `R_{r+1}(A, c)` genuinely depends on `c (r+1)`.
Splitting `c = ct + c (r+1) · X^{r+1}` does not close it either: `c` enters the
Sylvester block as a Toeplitz vector, so the split is a `2^{r+1}`-term expansion,
and `R_{r+1}(A, c) = a₀^{r+1} ∏ ct (xᵢ) + c (r+1) xᵢ^{r+1}` is not determined by
`R_r(A, ct)`. A complete proof needs a different route, e.g. a block
triangularization of `S(ab, c)` into `diag(S(a,c), S(b,c))` up to unimodular
factors (cf. `sylvester_mul_blockFactor`, `resultant_invariant` in the resultants
file). Partial work compiles in scratch: the support lemma, `polyMul_trunc`,
`horner_zero`, `coeffOf_eq_of_agree` and `resultant_eq_of_agree`. -/
theorem resultant_mul (p q r : ℕ) (a b c : ℕ → ℤ) (hnm : 1 ≤ r)
    (ha : ∀ k, p < k → a k = 0) (hb : ∀ k, q < k → b k = 0) (hc : ∀ k, r < k → c k = 0) :
    resultant (p + q) r (polyMul a b) c = resultant p r a c * resultant q r b c := by
  sorry

/-- 22. Example: for `f`, `g` with nonzero leading coefficients, where `f` has
degree `n` and `g` has degree `m`, with `m`, `n ≥ 1` (the book's hypotheses),
`det S(fg, D(fg); m+n, m+n-1) = (-1)^{mn} (det S(f,g;n,m))² ·
det S(f,Df;n,n-1) · det S(g,Dg;m,m-1)`.
Correction: the earlier hypothesis was `1 ≤ m + n`, which also admits `m = 0` or
`n = 0`, where the statement is FALSE: for `m = 0`, `n = 1`, `a = (2, 0, …)` and
`b = (1, 3, 0, …)` the left side is `2` but the right side is `4` (checked with
`decide`). The book assumes `n`, `m ≥ 1`, encoded below as `1 ≤ m` and `1 ≤ n`,
and its standing assumption that the leading coefficients are nonzero, encoded as
`ha0 : a 0 ≠ 0` and `hb0 : b 0 ≠ 0` (needed for the division by `a₀`, `b₀` in the
book's final discriminant step).

The indices follow the book: `a` encodes `f` of degree `n` and `b` encodes `g` of
degree `m`, so the cross-resultant is `S(f,g;n,m)`, the derivative resultants are
`S(f,Df;n,n-1)` and `S(g,Dg;m,m-1)`. (An earlier encoding swapped `m` and `n` in
these resultants, which is false: for `m = 1`, `n = 2`, `a = (2, 3)` and
`b = (1, 4, 5)` the left side and the book's right side are both `200`, while the
swapped right side is `-7200`.)

Still open. The exponent bookkeeping matches: if `a = a₀ ∏ (x - xᵢ)` and
`b = b₀ ∏ (x - yⱼ)` then both sides are `(∏_{i,j} (xᵢ - yⱼ)²) * (∏_{i<k} (xᵢ - xₖ)²) *
(∏_{j<l} (yⱼ - yₗ)²)` times `a₀ ^ (2m+2n-1) * b₀ ^ (2m+2n-1)` (e.g. for `m = n = 2`
both sides are `144 a₀⁷ b₀⁷`). The remaining gap is structural: the factorized
route needs `a` and `b` to split into linear factors over `ℤ`, which fails for
arbitrary coefficients, so a complete proof needs a factorization-free route
(e.g. the block triangularization of the Sylvester matrix sketched for item 21).
The pieces that compile are `derivEval_polyMul`, its root specializations,
`coeffOf_eq_of_agree`, `resultant_eq_of_agree` and `resultant_self_eq_zero`. -/
theorem resultant_mul_deriv (m n : ℕ) (a b : ℕ → ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ha : ∀ k, n < k → a k = 0) (hb : ∀ k, m < k → b k = 0) (ha0 : a 0 ≠ 0) (hb0 : b 0 ≠ 0) :
    resultant (m + n) (m + n - 1) (polyMul a b) (polyDeriv (m + n) (polyMul a b))
      = (-1) ^ (m * n) * (resultant n m a b) ^ 2 *
        resultant n (n - 1) a (polyDeriv n a) * resultant m (m - 1) b (polyDeriv m b) := by
  sorry

/-- The composition of the polynomial `f` with the polynomial encoded by `b`. -/
noncomputable def compPoly (m : ℕ) (b : ℕ → ℤ) (f : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.C (b k) * f ^ (m - k)

/-- 23. Example: for `g ∘ f` the derivative rule `D(g ∘ f) = (Dg ∘ f) · Df`. -/
theorem derivative_comp (m : ℕ) (b : ℕ → ℤ) (f : Polynomial ℤ) :
    Polynomial.derivative (compPoly m b f)
      = compPoly (m - 1) (polyDeriv m b) f * Polynomial.derivative f := by
  unfold compPoly
  rw [Polynomial.derivative_sum]
  have key : ∀ k : ℕ, k ≤ m →
      Polynomial.derivative (Polynomial.C (b k) * f ^ (m - k))
      = Polynomial.C (b k) * (((m : ℤ) - k) * f ^ (m - k - 1) * Polynomial.derivative f) := by
    intro k hk
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_pow]
    have hcast : (Polynomial.C (↑(m - k) : ℤ) : Polynomial ℤ) = ↑↑m - ↑↑k := by
      push_cast [hk]
      rw [Polynomial.C_sub]
      norm_num
    rw [hcast]
    simp only [Int.cast_natCast]
  rw [Finset.sum_congr rfl (fun k hk => key k (by
    have := Finset.mem_range.mp hk; omega))]
  rw [show (∑ k ∈ Finset.range (m + 1),
        Polynomial.C (b k) * (((m : ℤ) - k) * f ^ (m - k - 1) * Polynomial.derivative f))
      = (∑ k ∈ Finset.range (m + 1),
          Polynomial.C (b k) * (((m : ℤ) - k) * f ^ (m - k - 1))) * Polynomial.derivative f from by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc]]
  congr 1
  by_cases hm : m = 0
  · subst hm
    simp [Finset.sum_range_one, polyDeriv]
  · obtain ⟨mq, rfl⟩ : ∃ mq, m = mq + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ]
    rw [Int.cast_natCast, sub_self, zero_mul, mul_zero, add_zero]
    rw [show mq + 1 - 1 = mq from by omega]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [polyDeriv, if_pos (by omega)]
    rw [show mq + 1 - k - 1 = mq - k from by omega]
    rw [Polynomial.C_mul']
    rw [Polynomial.smul_eq_C_mul]
    rw [show (↑(mq + 1) - ↑k : Polynomial ℤ) = ((↑(mq + 1) - ↑k : ℤ) : Polynomial ℤ) from by
      push_cast
      ring]
    rw [show (((↑(mq + 1) - ↑k : ℤ)) : Polynomial ℤ) = Polynomial.C ((↑(mq + 1) - ↑k : ℤ)) from
      (Polynomial.C_eq_intCast _).symm]
    rw [← mul_assoc, ← Polynomial.C_mul]
    rw [mul_comm (b k) (↑(mq + 1) - ↑k)]

/-- The `k`-th elementary symmetric polynomial of `x`. -/
def elemSymm (n : ℕ) (x : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ i ∈ t, x i

/-- The `k`-th power sum of `x`. -/
def powSum (n : ℕ) (x : Fin n → ℤ) (k : ℕ) : ℤ := ∑ i : Fin n, x i ^ k

lemma aeval_esymm (n : ℕ) (x : Fin n → ℤ) (k : ℕ) :
    MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℤ k) = elemSymm n x k := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  simp only [elemSymm]
  rw [Finset.esymm_map_val]

lemma aeval_psum (n : ℕ) (x : Fin n → ℤ) (k : ℕ) :
    MvPolynomial.aeval x (MvPolynomial.psum (Fin n) ℤ k) = powSum n x k := by
  simp [MvPolynomial.psum, powSum]

/-- 25. Theorem (Newton's formula): with `cₖ` the elementary symmetric polynomials
and `sₖ` the power sums,
`∑_{k<ℓ} (-1)^k cₖ s_{ℓ-k} + (-1)^ℓ ℓ c_ℓ = 0` for every `ℓ`. -/
theorem newton_formula (n : ℕ) (x : Fin n → ℤ) (ℓ : ℕ) :
    (∑ k ∈ Finset.range ℓ, (-1) ^ k * elemSymm n x k * powSum n x (ℓ - k))
      + (-1) ^ ℓ * ℓ * elemSymm n x ℓ = 0 := by
  have h := congrArg (MvPolynomial.aeval x)
    (MvPolynomial.mul_esymm_eq_sum (Fin n) ℤ ℓ)
  simp only [map_mul, map_pow, map_natCast, map_neg, map_one, map_sum,
    aeval_esymm, aeval_psum] at h
  have hsum : (∑ a ∈ Finset.antidiagonal ℓ with a.1 < ℓ,
      (-1) ^ a.1 * elemSymm n x a.1 * powSum n x a.2)
      = ∑ k ∈ Finset.range ℓ, (-1) ^ k * elemSymm n x k * powSum n x (ℓ - k) := by
    rw [Finset.sum_filter]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => if i < ℓ then (-1) ^ i * elemSymm n x i * powSum n x j else 0) ℓ]
    rw [Finset.sum_range_succ]
    have hlast : (if ℓ < ℓ then (-1) ^ ℓ * elemSymm n x ℓ * powSum n x (ℓ - ℓ) else 0) = 0 := by
      simp
    rw [hlast, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_pos hk]
  rw [hsum] at h
  have h3 : (-1 : ℤ) ^ ℓ * (-1) ^ (ℓ + 1) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨ℓ, by ring⟩
  have key : (-1 : ℤ) ^ ℓ * (ℓ * elemSymm n x ℓ)
      = -∑ k ∈ Finset.range ℓ, (-1) ^ k * elemSymm n x k * powSum n x (ℓ - k) := by
    rw [h, ← mul_assoc, h3, neg_one_mul]
  linear_combination key

/-- The elementary symmetric polynomials in terms of the lower ones and the power
sums: `l c_l = ∑_{k<l} (-1)^{l+1+k} c_k s_{l-k}`. -/
lemma mul_elemSymm_eq_sum_powSum (n : ℕ) (x : Fin n → ℤ) (l : ℕ) :
    (l : ℤ) * elemSymm n x l =
      ∑ k ∈ Finset.range l, (-1) ^ (l + 1 + k) * elemSymm n x k * powSum n x (l - k) := by
  have h := newton_formula n x l
  have hsum : ∑ k ∈ Finset.range l, (-1) ^ (l + 1 + k) * elemSymm n x k * powSum n x (l - k)
      = (-1) ^ (l + 1) * ∑ k ∈ Finset.range l,
        (-1) ^ k * elemSymm n x k * powSum n x (l - k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc, ← mul_assoc, ← pow_add]
  have h2 : (-1 : ℤ) ^ l * ((l : ℤ) * elemSymm n x l)
      = -∑ k ∈ Finset.range l, (-1) ^ k * elemSymm n x k * powSum n x (l - k) := by
    nlinarith [h]
  have hl : (-1 : ℤ) ^ l * (-1) ^ l = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨l, by ring⟩
  have h3 : (-1 : ℤ) ^ l * (-1) = (-1) ^ (l + 1) := by rw [pow_succ]
  rw [hsum]
  calc (l : ℤ) * elemSymm n x l
      = ((-1) ^ l * (-1) ^ l) * ((l : ℤ) * elemSymm n x l) := by rw [hl, one_mul]
    _ = (-1) ^ l * ((-1) ^ l * ((l : ℤ) * elemSymm n x l)) := by ring
    _ = (-1) ^ l * (-∑ k ∈ Finset.range l, (-1) ^ k * elemSymm n x k * powSum n x (l - k)) := by
      rw [h2]
    _ = (-1) ^ (l + 1) * ∑ k ∈ Finset.range l,
        (-1) ^ k * elemSymm n x k * powSum n x (l - k) := by
      rw [← h3]
      ring

/-- 24. Example: for `f = a₀∏(x - xᵢ)`, comparing the coefficient of `xⁿ` in
`x^{ℓ+1} Df(x) = (∑ sₖ x^{ℓ-k}) f(x) + r(x)` gives
`∑_{k<ℓ} aₖ s_{ℓ-k} + ℓ a_ℓ = 0`. -/
theorem newton_power_sum_identity (n : ℕ) (a : ℕ → ℤ) (x : Fin n → ℤ) (a0 : ℤ)
    (hf : ∀ z, evalPoly n a z = a0 * ∏ i : Fin n, (z - x i))
    (ha : ∀ k, n < k → a k = 0) (ℓ : ℕ) :
    (∑ k ∈ Finset.range ℓ, a k * powSum n x (ℓ - k)) + ℓ * a ℓ = 0 := by
  have hz : ∀ k, n < k → elemSymm n x k = 0 := by
    intro k hk
    rw [elemSymm]
    rw [show Finset.powersetCard k (Finset.univ : Finset (Fin n)) = ∅ from by
      rw [Finset.powersetCard_eq_empty]
      simpa using hk]
    simp
  have hpoly : (∑ k ∈ Finset.range (n + 1), Polynomial.C (a k) * Polynomial.X ^ (n - k) : Polynomial ℤ)
      = Polynomial.C a0 * ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub]
    rw [← hf z, evalPoly]
  have hcoeff : ∀ j ≤ n, a j = a0 * (-1) ^ j * elemSymm n x j := by
    intro j hj
    have h := congrArg (fun p : Polynomial ℤ => p.coeff (n - j)) hpoly
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul, Multiset.prod_X_sub_C_coeff, Finset.card_univ,
      Fintype.card_fin] at h
    have hRHS : (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))).coeff (n - j)
        = (-1) ^ j * elemSymm n x j := by
      have hcard : (Finset.univ.val.map x : Multiset ℤ).card = n := by
        rw [Multiset.card_map]
        exact Finset.card_univ.trans (Fintype.card_fin n)
      have hk : n - j ≤ (Finset.univ.val.map x : Multiset ℤ).card := by
        rw [hcard]
        omega
      have hmap : (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)))
          = ((Finset.univ.val.map x).map (fun t => Polynomial.X - Polynomial.C t)).prod := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
        rfl
      rw [hmap, Multiset.prod_X_sub_C_coeff _ hk, hcard, show n - (n - j) = j by omega]
      congr 1
      rw [elemSymm, Finset.esymm_map_val]
    rw [Finset.sum_eq_single j] at h
    · rw [Polynomial.coeff_X_pow] at h
      rw [if_pos rfl, mul_one] at h
      rw [h, hRHS, mul_assoc]
    · intro b hb hbj
      rw [Polynomial.coeff_X_pow, if_neg, mul_zero]
      intro hbn
      have hb' : b ≤ n := by
        have := Finset.mem_range.mp hb
        omega
      exact hbj (by omega)
    · intro hjn
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjn
  by_cases hℓn : ℓ ≤ n
  · have hall : ∀ k ∈ Finset.range ℓ, a k = a0 * (-1) ^ k * elemSymm n x k := fun k hk =>
      hcoeff k (le_trans (Nat.le_of_lt (Finset.mem_range.mp hk)) hℓn)
    have hsum' : (∑ k ∈ Finset.range ℓ, a k * powSum n x (ℓ - k))
        = ∑ k ∈ Finset.range ℓ, a0 * (-1) ^ k * elemSymm n x k * powSum n x (ℓ - k) :=
      Finset.sum_congr rfl (fun k hk => by rw [hall k hk])
    rw [hsum', hcoeff ℓ hℓn]
    have hnf := newton_formula n x ℓ
    have hfac : (∑ k ∈ Finset.range ℓ, a0 * (-1) ^ k * elemSymm n x k * powSum n x (ℓ - k))
        = a0 * ∑ k ∈ Finset.range ℓ, (-1) ^ k * elemSymm n x k * powSum n x (ℓ - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hfac]
    linear_combination a0 * hnf
  · push_neg at hℓn
    have hnf := newton_formula n x ℓ
    rw [hz ℓ hℓn, mul_zero, add_zero] at hnf
    have hsum : (∑ k ∈ Finset.range ℓ, a k * powSum n x (ℓ - k))
        = a0 * ∑ k ∈ Finset.range ℓ, (-1) ^ k * elemSymm n x k * powSum n x (ℓ - k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hkn : k ≤ n
      · rw [hcoeff k hkn]
        ring
      · push_neg at hkn
        rw [ha k (by omega), hz k hkn]
        ring
    rw [hsum, hnf, mul_zero, ha ℓ (by omega), mul_zero]
    rfl


/-- 26. Example: Newton's formula solved for `s_m`,
`s_m = ∑_{1≤k<m} s_{m-k} (-1)^{k-1} cₖ + m (-1)^{m-1} c_m`. -/
theorem powSum_rec (n : ℕ) (x : Fin n → ℤ) (m : ℕ) (hm : 1 ≤ m) :
    powSum n x m =
      (∑ k ∈ Finset.range m,
        if k = 0 then 0 else powSum n x (m - k) * (-1) ^ (k - 1) * elemSymm n x k)
      + m * (-1) ^ (m - 1) * elemSymm n x m := by
  obtain ⟨mq, rfl⟩ : ∃ mq, m = mq + 1 := ⟨m - 1, by omega⟩
  have h := newton_formula n x (mq + 1)
  rw [Finset.sum_range_succ'] at h
  have h0 : elemSymm n x 0 = 1 := by
    rw [elemSymm]
    rw [show Finset.powersetCard 0 (Finset.univ : Finset (Fin n)) = {∅} from by
      ext t
      simp [Finset.card_eq_zero]]
    simp
  simp only [pow_zero, one_mul, pow_one] at h
  rw [show mq + 1 - 0 = mq + 1 from by omega, h0, one_mul] at h
  have h' : (∑ k ∈ Finset.range mq, (-1 : ℤ) ^ (k + 1) * elemSymm n x (k + 1) * powSum n x (mq + 1 - (k + 1)))
      = ∑ k ∈ Finset.range mq, (-1 : ℤ) ^ (k + 1) * elemSymm n x (k + 1) * powSum n x (mq - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show mq + 1 - (k + 1) = mq - k from by omega]
  rw [h'] at h
  have key : (∑ k ∈ Finset.range (mq + 1),
        if k = 0 then 0 else powSum n x (mq + 1 - k) * (-1) ^ (k - 1) * elemSymm n x k)
      = ∑ i ∈ Finset.range mq,
          powSum n x (mq - i) * (-1) ^ i * elemSymm n x (i + 1) := by
    rw [Finset.sum_range_succ']
    simp
  have hA : (∑ k ∈ Finset.range mq, (-1 : ℤ) ^ (k + 1) * elemSymm n x (k + 1) * powSum n x (mq - k))
      = - (∑ i ∈ Finset.range mq,
          powSum n x (mq - i) * (-1) ^ i * elemSymm n x (i + 1)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  rw [hA] at h
  rw [key]
  have hpow : (-1 : ℤ) ^ (mq + 1) = -((-1) ^ mq) := by
    rw [pow_succ]
    ring
  rw [hpow] at h
  push_cast at h ⊢
  linarith

/-- The matrix `P_ℓ` of the last theorem: `[P_ℓ]_{i,j} = i+1` when `j = i+1` and
`s_{i+1-j}` when `j ≤ i` (with `s_k = 0` for `k > n`), i.e. a lower Hessenberg matrix
with superdiagonal `1, …, ℓ` and power sums below it.

Correction: the original encoding put `i+1` on the diagonal and `s_{i-j}` below it,
which swaps the special entry with the diagonal and shifts the power sums. With that
encoding the statement of `det_Pmat_Qmat` is false: for `n = ℓ = 2` and `x = (1, 2)`
one has `det P₂ = 2` while `c₂ = 2` (so `c₂ ≠ det P₂ / 2!`), and `det Q₂ = 3` while
`s₂ = 5`. -/
noncomputable def Pmat (n ℓ : ℕ) (x : Fin n → ℤ) : Matrix (Fin ℓ) (Fin ℓ) ℤ :=
  fun i j =>
    if (j : ℕ) = (i : ℕ) + 1 then ((i : ℕ) + 1 : ℤ)
    else if (j : ℕ) ≤ (i : ℕ) then powSum n x ((i : ℕ) + 1 - (j : ℕ)) else 0

/-- The matrix `Q_ℓ`: `[Q_ℓ]_{i,j} = (i+1) c_{i+1}` when `j = 0` and `c_{i+1-j}` when
`1 ≤ j ≤ i+1` (with `c_k = 0` for `k > n`).

Correction: the original encoding used `c_{i-j}` off the first column, so that the
entry just above the diagonal vanished, and the statement `s_ℓ = det Q_ℓ` failed
(`n = ℓ = 2`, `x = (1, 2)`: `s₂ = 5` but `det Q₂ = 3`). -/
noncomputable def Qmat (n ℓ : ℕ) (x : Fin n → ℤ) : Matrix (Fin ℓ) (Fin ℓ) ℤ :=
  fun i j =>
    if (j : ℕ) = 0 then ((i : ℕ) + 1 : ℤ) * elemSymm n x ((i : ℕ) + 1)
    else if (j : ℕ) ≤ (i : ℕ) + 1 then elemSymm n x ((i : ℕ) + 1 - (j : ℕ)) else 0



/-! ## Item 27: the determinants of `P_ℓ` and `Q_ℓ` -/

private lemma elemSymm_zero (n : ℕ) (x : Fin n → ℤ) : elemSymm n x 0 = 1 := by
  rw [elemSymm, Finset.powersetCard_zero]
  simp

private lemma Qmat_apply_zero {n ℓ : ℕ} {x : Fin n → ℤ} {r : Fin ℓ} (h : 0 < ℓ) :
    Qmat n ℓ x r ⟨0, h⟩ = ((r : ℕ) + 1 : ℤ) * elemSymm n x ((r : ℕ) + 1) := by
  simp [Qmat]

private lemma Qmat_apply_of_ne_zero {n ℓ : ℕ} {x : Fin n → ℤ} {r i : Fin ℓ} (hi : (i : ℕ) ≠ 0) :
    Qmat n ℓ x r i = if (i : ℕ) ≤ (r : ℕ) + 1 then elemSymm n x ((r : ℕ) + 1 - (i : ℕ)) else 0 := by
  simp only [Qmat]
  rw [if_neg hi]

private lemma sum_erase_zero_eq_range_sum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (g : ℕ → ℤ) :
    ∑ i ∈ (Finset.univ : Finset (Fin ℓ)).erase ⟨0, by omega⟩, g (i : ℕ)
      = ∑ k ∈ Finset.range (ℓ - 1), g (k + 1) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_fin_eq_sum_range]
  simp only [Fin.val_zero]
  have hcl : (∑ x ∈ Finset.range ℓ, if h : x < ℓ then g x else 0) = ∑ x ∈ Finset.range ℓ, g x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [dif_pos hx]
  rw [hcl]
  have h1 : ℓ - 1 + 1 = ℓ := by omega
  conv_lhs => rw [← h1]
  rw [Finset.sum_range_succ' g (ℓ - 1)]
  ring

private noncomputable def cvec (n ℓ : ℕ) (x : Fin n → ℤ) : Fin ℓ → ℤ :=
  fun i => if (i : ℕ) = 0 then 1 else (-1) ^ (i : ℕ) * powSum n x (i : ℕ)

private noncomputable def avec (n ℓ : ℕ) (x : Fin n → ℤ) : Fin ℓ → ℤ :=
  fun i => if (i : ℕ) + 1 = ℓ then (-1) ^ (ℓ - 1) * powSum n x ℓ else 0

private lemma conv_shift (n m : ℕ) (x : Fin n → ℤ) :
    ∑ k ∈ Finset.range m, (-1) ^ (k + 1) * powSum n x (k + 1) * elemSymm n x (m - 1 - k)
      = -(m : ℤ) * elemSymm n x m := by
  have h := newton_formula n x m
  rw [← Finset.sum_range_reflect (fun k => (-1) ^ k * elemSymm n x k * powSum n x (m - k)) m] at h
  have hcongr : ∑ k ∈ Finset.range m,
      (-1) ^ (m - 1 - k) * elemSymm n x (m - 1 - k) * powSum n x (m - (m - 1 - k))
      = ∑ k ∈ Finset.range m,
          (-1) ^ (m - 1 - k) * elemSymm n x (m - 1 - k) * powSum n x (k + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show m - (m - 1 - k) = k + 1 by omega]
  rw [hcongr] at h
  have hmul := congrArg (fun t => (-1) ^ m * t) h
  simp only [mul_add, Finset.mul_sum, mul_zero] at hmul
  have hconst : (-1 : ℤ) ^ m * ((-1) ^ m * (m : ℤ) * elemSymm n x m)
      = (m : ℤ) * elemSymm n x m := by
    rw [show (-1 : ℤ) ^ m * ((-1) ^ m * (m : ℤ) * elemSymm n x m)
      = ((-1) ^ m * (-1) ^ m) * ((m : ℤ) * elemSymm n x m) by ring]
    rw [show (-1 : ℤ) ^ m * (-1) ^ m = 1 by
      rw [← pow_add]; exact Even.neg_one_pow ⟨m, by ring⟩]
    rw [one_mul]
  rw [hconst] at hmul
  have hcongr2 : ∑ i ∈ Finset.range m,
      (-1) ^ m * ((-1) ^ (m - 1 - i) * elemSymm n x (m - 1 - i) * powSum n x (i + 1))
      = ∑ i ∈ Finset.range m, (-1) ^ (i + 1) * powSum n x (i + 1) * elemSymm n x (m - 1 - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hpar : (-1 : ℤ) ^ m * (-1) ^ (m - 1 - i) = (-1) ^ (i + 1) := by
      rw [← pow_add]
      rw [show m + (m - 1 - i) = (i + 1) + 2 * (m - 1 - i) by omega, pow_add, pow_mul]
      norm_num
    calc (-1 : ℤ) ^ m * ((-1) ^ (m - 1 - i) * elemSymm n x (m - 1 - i) * powSum n x (i + 1))
        = (-1) ^ m * (-1) ^ (m - 1 - i) * elemSymm n x (m - 1 - i) * powSum n x (i + 1) := by ring
      _ = (-1) ^ (i + 1) * elemSymm n x (m - 1 - i) * powSum n x (i + 1) := by rw [hpar]
      _ = (-1) ^ (i + 1) * powSum n x (i + 1) * elemSymm n x (m - 1 - i) := by ring
  rw [hcongr2] at hmul
  linear_combination hmul

private lemma sum_cvec_mul (n ℓ : ℕ) (x : Fin n → ℤ) (hℓ : 1 ≤ ℓ) (r : Fin ℓ) :
    (∑ i : Fin ℓ, cvec n ℓ x i * Qmat n ℓ x r i) = avec n ℓ x r := by
  have h0 : (⟨0, by omega⟩ : Fin ℓ) ∈ (Finset.univ : Finset (Fin ℓ)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ (fun i => cvec n ℓ x i * Qmat n ℓ x r i) h0]
  have hterm0 : cvec n ℓ x ⟨0, by omega⟩ * Qmat n ℓ x r ⟨0, by omega⟩
      = ((r : ℕ) + 1 : ℤ) * elemSymm n x ((r : ℕ) + 1) := by
    rw [Qmat_apply_zero (h := by omega), cvec]
    simp
  rw [hterm0]
  have hsumg : ∑ i ∈ (Finset.univ : Finset (Fin ℓ)).erase ⟨0, by omega⟩,
      cvec n ℓ x i * Qmat n ℓ x r i
      = ∑ i ∈ (Finset.univ : Finset (Fin ℓ)).erase ⟨0, by omega⟩,
          (if h : (i : ℕ) < ℓ then cvec n ℓ x ⟨i, h⟩ * Qmat n ℓ x r ⟨i, h⟩ else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos i.isLt]
  rw [hsumg]
  rw [sum_erase_zero_eq_range_sum (hℓ := hℓ)
    (g := fun k => if h : k < ℓ then cvec n ℓ x ⟨k, h⟩ * Qmat n ℓ x r ⟨k, h⟩ else 0)]
  have hstep : ∀ k ∈ Finset.range (ℓ - 1),
      (if h : k + 1 < ℓ then cvec n ℓ x ⟨k + 1, h⟩ * Qmat n ℓ x r ⟨k + 1, h⟩ else 0)
        = (-1) ^ (k + 1) * powSum n x (k + 1) *
            (if k + 1 ≤ (r : ℕ) + 1 then elemSymm n x ((r : ℕ) + 1 - (k + 1)) else 0) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : k + 1 < ℓ := by omega
    rw [dif_pos hk']
    rw [Qmat_apply_of_ne_zero (i := ⟨k + 1, hk'⟩) (r := r) (by simp), cvec]
    simp only [Fin.val_mk, Nat.succ_ne_zero, if_false]
  have hsum' : ∑ k ∈ Finset.range (ℓ - 1),
      (if h : k + 1 < ℓ then cvec n ℓ x ⟨k + 1, h⟩ * Qmat n ℓ x r ⟨k + 1, h⟩ else 0)
      = ∑ k ∈ Finset.range (ℓ - 1),
          (-1) ^ (k + 1) * powSum n x (k + 1) *
            (if k + 1 ≤ (r : ℕ) + 1 then elemSymm n x ((r : ℕ) + 1 - (k + 1)) else 0) :=
    Finset.sum_congr rfl hstep
  rw [hsum']
  by_cases hr : (r : ℕ) + 1 = ℓ
  · rw [avec, if_pos hr]
    have hiff : ∀ k ∈ Finset.range (ℓ - 1), (k + 1 ≤ (r : ℕ) + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      omega
    have hsum : ∑ k ∈ Finset.range (ℓ - 1),
        (-1) ^ (k + 1) * powSum n x (k + 1) *
          (if k + 1 ≤ (r : ℕ) + 1 then elemSymm n x ((r : ℕ) + 1 - (k + 1)) else 0)
        = ∑ k ∈ Finset.range (ℓ - 1), (-1) ^ (k + 1) * powSum n x (k + 1) *
            elemSymm n x (ℓ - 1 - k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [if_pos (hiff k hk)]
      congr 2
      omega
    rw [hsum]
    have hterm0'' : ((r : ℕ) + 1 : ℤ) * elemSymm n x ((r : ℕ) + 1) = (ℓ : ℤ) * elemSymm n x ℓ := by
      have h' : ((r : ℕ) + 1) = ℓ := by omega
      have hcast' : (ℓ : ℤ) = ((r : ℕ) : ℤ) + 1 := by
        have h2 : (ℓ : ℤ) = (((r : ℕ) + 1 : ℕ) : ℤ) := by rw [h']
        rw [h2]
        push_cast
        ring
      rw [hcast']
      congr 2
    rw [hterm0'']
    have hsplit : ∑ k ∈ Finset.range ℓ, (-1) ^ (k + 1) * powSum n x (k + 1) * elemSymm n x (ℓ - 1 - k)
        = ∑ k ∈ Finset.range (ℓ - 1), (-1) ^ (k + 1) * powSum n x (k + 1) * elemSymm n x (ℓ - 1 - k)
          + (-1) ^ (ℓ - 1 + 1) * powSum n x (ℓ - 1 + 1) * elemSymm n x (ℓ - 1 - (ℓ - 1)) := by
      rw [← Finset.sum_range_succ (fun k => (-1) ^ (k + 1) * powSum n x (k + 1) * elemSymm n x (ℓ - 1 - k)) (ℓ - 1),
        show ℓ - 1 + 1 = ℓ by omega]
    have hconv := conv_shift n ℓ x
    rw [hsplit] at hconv
    have hlast : (-1 : ℤ) ^ (ℓ - 1 + 1) * powSum n x (ℓ - 1 + 1) * elemSymm n x (ℓ - 1 - (ℓ - 1))
        = (-1) ^ ℓ * powSum n x ℓ := by
      rw [show ℓ - 1 + 1 = ℓ by omega, show ℓ - 1 - (ℓ - 1) = 0 by omega, elemSymm_zero, mul_one]
    rw [hlast] at hconv
    have hcast : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]
      norm_num
    have hsign : (-1 : ℤ) ^ ℓ = -(-1) ^ (ℓ - 1) := by
      rw [show (-1 : ℤ) ^ ℓ = (-1) ^ (ℓ - 1) * (-1) ^ 1 by rw [← pow_add]; congr 1; omega]
      ring
    rw [hsign] at hconv
    linear_combination hconv
  · push_neg at hr
    rw [avec, if_neg (by omega)]
    have hsub : Finset.range ((r : ℕ) + 1) ⊆ Finset.range (ℓ - 1) := by
      intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · have hcongr : ∑ k ∈ Finset.range ((r : ℕ) + 1),
          (-1) ^ (k + 1) * powSum n x (k + 1) *
            (if k + 1 ≤ (r : ℕ) + 1 then elemSymm n x ((r : ℕ) + 1 - (k + 1)) else 0)
          = ∑ k ∈ Finset.range ((r : ℕ) + 1),
              (-1) ^ (k + 1) * powSum n x (k + 1) * elemSymm n x ((r : ℕ) - k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [if_pos (by omega)]
        congr 2
        omega
      rw [hcongr]
      have hconv := conv_shift n ((r : ℕ) + 1) x
      rw [show (r : ℕ) + 1 - 1 = (r : ℕ) by omega] at hconv
      rw [hconv]
      push_cast
      ring
    · intro k hk hnk
      rw [Finset.mem_range] at hk hnk
      rw [if_neg (by omega), mul_zero]


private lemma det_minor_last (n k : ℕ) (x : Fin n → ℤ) :
    ((Qmat n (k + 1) x).submatrix (Fin.last k).succAbove (Fin.succAbove ⟨0, by omega⟩)).det = 1 := by
  have htri : ((Qmat n (k + 1) x).submatrix (Fin.last k).succAbove
      (Fin.succAbove ⟨0, by omega⟩)).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := by exact_mod_cast hij
    rw [Matrix.submatrix_apply, Fin.succAbove_last]
    have hj : (Fin.succAbove (⟨0, by omega⟩ : Fin (k + 1)) j : Fin (k + 1)) = j.succ := by
      rw [Fin.zero_eta, Fin.succAbove_zero]
    rw [hj]
    rw [Qmat_apply_of_ne_zero (i := j.succ) (r := i.castSucc) (by simp)]
    rw [if_neg (by simp; omega)]
  rw [Matrix.det_of_lowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  rw [Matrix.submatrix_apply, Fin.succAbove_last]
  have hj : (Fin.succAbove (⟨0, by omega⟩ : Fin (k + 1)) i : Fin (k + 1)) = i.succ := by
    rw [Fin.zero_eta, Fin.succAbove_zero]
  rw [hj]
  rw [Qmat_apply_of_ne_zero (i := i.succ) (r := i.castSucc) (by simp)]
  rw [if_pos (by simp)]
  have h : ((i.castSucc : Fin (k + 1)) : ℕ) + 1 - ((i.succ : Fin (k + 1)) : ℕ) = 0 := by
    simp [Fin.coe_castSucc, Fin.val_succ]
  rw [h, elemSymm_zero]

private lemma det_updateCol (n k : ℕ) (x : Fin n → ℤ) :
    ((Qmat n (k + 1) x).updateCol ⟨0, by omega⟩
        (fun r => ∑ i, cvec n (k + 1) x i • Qmat n (k + 1) x r i)).det
      = (Qmat n (k + 1) x).det := by
  rw [Matrix.det_updateCol_sum]
  simp [cvec]

private lemma updateCol_submatrix (n k : ℕ) (x : Fin n → ℤ) :
    ((Qmat n (k + 1) x).updateCol ⟨0, by omega⟩ (avec n (k + 1) x)).submatrix
        (Fin.last k).succAbove (⟨0, by omega⟩ : Fin (k + 1)).succAbove
      = (Qmat n (k + 1) x).submatrix (Fin.last k).succAbove (⟨0, by omega⟩ : Fin (k + 1)).succAbove := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
  rw [Matrix.updateCol_ne (j' := ((⟨0, by omega⟩ : Fin (k + 1)).succAbove j)) (j := ⟨0, by omega⟩) (by simp)]

private lemma det_modified (n k : ℕ) (x : Fin n → ℤ) :
    ((Qmat n (k + 1) x).updateCol ⟨0, by omega⟩ (avec n (k + 1) x)).det = powSum n x (k + 1) := by
  rw [Matrix.det_succ_column _ ⟨0, by omega⟩]
  rw [Finset.sum_eq_single (Fin.last k)]
  · have hval : ((Fin.last k : Fin (k + 1)) : ℕ) = k := Fin.val_last _
    have hav : avec n (k + 1) x (Fin.last k) = (-1) ^ k * powSum n x (k + 1) := by
      simp [avec, hval, Nat.add_sub_cancel]
    have hcol : (Qmat n (k + 1) x).updateCol ⟨0, by omega⟩ (avec n (k + 1) x) (Fin.last k)
        ⟨0, by omega⟩ = (-1) ^ k * powSum n x (k + 1) := by
      rw [Matrix.updateCol_self]
      exact hav
    rw [hcol]
    have hsign : ((Fin.last k : Fin (k + 1)) : ℕ) + ((⟨0, by omega⟩ : Fin (k + 1)) : ℕ) = k := by
      rw [hval]; simp
    rw [hsign]
    rw [updateCol_submatrix n k x, det_minor_last n k x]
    rw [mul_one]
    have h2 : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨k, by ring⟩
    calc (-1 : ℤ) ^ k * ((-1) ^ k * powSum n x (k + 1))
        = ((-1) ^ k * (-1) ^ k) * powSum n x (k + 1) := by ring
      _ = powSum n x (k + 1) := by rw [h2, one_mul]
  · intro b _ hb
    have hbval : ((Fin.last k : Fin (k + 1)) : ℕ) = k := Fin.val_last _
    have hz : avec n (k + 1) x b = 0 := by
      simp only [avec]
      rw [if_neg]
      intro h
      apply hb
      have h0 : (b : ℕ) = 0 := by omega
      exact Fin.ext (by rw [Fin.val_last]; omega)
    rw [Matrix.updateCol_self, hz]
    show _ * (0 : ℤ) * _ = 0
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem det_Qmat_eq_powSum_aux (n ℓ : ℕ) (x : Fin n → ℤ) (hℓ : 1 ≤ ℓ) :
    (Qmat n ℓ x).det = powSum n x ℓ := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have h1 : (Qmat n (k + 1) x).det
      = ((Qmat n (k + 1) x).updateCol ⟨0, by omega⟩ (avec n (k + 1) x)).det := by
    rw [← det_updateCol n k x]
    congr 1
    rw [show (fun r => ∑ i, cvec n (k + 1) x i • Qmat n (k + 1) x r i) = avec n (k + 1) x from by
      funext r
      rw [show (∑ i, cvec n (k + 1) x i • Qmat n (k + 1) x r i)
          = ∑ i, cvec n (k + 1) x i * Qmat n (k + 1) x r i from by
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_eq_mul]]
      exact sum_cvec_mul n (k + 1) x (by omega) r]
  rw [h1]
  exact det_modified n k x

private theorem det_Qmat_eq_powSum (n ℓ : ℕ) (x : Fin n → ℤ) (hℓ : 1 ≤ ℓ) :
    powSum n x ℓ = det ℓ (Qmat n ℓ x) := by
  exact (det_Qmat_eq_powSum_aux n ℓ x hℓ).symm.trans (det_eq_mathlib ℓ (Qmat n ℓ x)).symm

open Matrix

/-- The lower triangular Toeplitz matrix whose `k`-th subdiagonal is `(-1)^k e_k`. -/
noncomputable def Emat (n ℓ : ℕ) (x : Fin n → ℤ) : Matrix (Fin ℓ) (Fin ℓ) ℤ :=
  fun i j => if (j : ℕ) ≤ (i : ℕ) then
    (-1) ^ ((i : ℕ) - (j : ℕ)) * elemSymm n x ((i : ℕ) - (j : ℕ)) else 0

private lemma det_Emat (n ℓ : ℕ) (x : Fin n → ℤ) : (Emat n ℓ x).det = 1 := by
  have htri : (Emat n ℓ x).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [Emat]
    rw [if_neg (not_le.mpr hlt)]
  rw [Matrix.det_of_lowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  simp [Emat, elemSymm_zero]

private lemma Emat_zero (n ℓ : ℕ) (x : Fin n → ℤ) (k : Fin ℓ) :
    Emat n ℓ x k ⟨0, by have := k.isLt; omega⟩ = (-1) ^ (k : ℕ) * elemSymm n x (k : ℕ) := by
  simp [Emat]

private lemma Emat_self (n ℓ : ℕ) (x : Fin n → ℤ) (k : Fin ℓ) : Emat n ℓ x k k = 1 := by
  simp [Emat, elemSymm_zero]

private lemma Pmat_apply_succ (n ℓ : ℕ) (x : Fin n → ℤ) (i : Fin ℓ) (k : ℕ) (hk : k < ℓ)
    (hki : k = (i : ℕ) + 1) : Pmat n ℓ x i ⟨k, hk⟩ = ((i : ℕ) + 1 : ℤ) := by
  simp [Pmat, hki]

private lemma Pmat_apply_le (n ℓ : ℕ) (x : Fin n → ℤ) (i : Fin ℓ) (k : ℕ) (hk : k < ℓ)
    (hki : k ≤ (i : ℕ)) : Pmat n ℓ x i ⟨k, hk⟩ = powSum n x ((i : ℕ) + 1 - k) := by
  have hne : ¬ (k = (i : ℕ) + 1) := by omega
  simp [Pmat, hne, hki]

private lemma Pmat_apply_zero (n ℓ : ℕ) (x : Fin n → ℤ) (i : Fin ℓ) (k : ℕ) (hk : k < ℓ)
    (hk1 : ¬ (k ≤ (i : ℕ))) (hk2 : ¬ (k = (i : ℕ) + 1)) :
    Pmat n ℓ x i ⟨k, hk⟩ = 0 := by
  simp [Pmat, hk1, hk2]

-- Newton in the form needed
private lemma newton_range (n : ℕ) (x : Fin n → ℤ) (r : ℕ) :
    (∑ k ∈ Finset.range r, powSum n x (r - k) * ((-1) ^ k * elemSymm n x k))
      = -((-1) ^ r * (r : ℤ) * elemSymm n x r) := by
  have h := newton_formula n x r
  have hsum : (∑ k ∈ Finset.range r, powSum n x (r - k) * ((-1) ^ k * elemSymm n x k))
      = ∑ k ∈ Finset.range r, (-1) ^ k * elemSymm n x k * powSum n x (r - k) := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum]
  linarith

-- The main entry computation in column 0
private lemma mul_Emat_zero_eq (n ℓ : ℕ) (x : Fin n → ℤ) (i : Fin ℓ) :
    (Pmat n ℓ x * Emat n ℓ x) i ⟨0, by have := i.isLt; omega⟩ =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        powSum n x ((i : ℕ) + 1 - k) * ((-1) ^ k * elemSymm n x k))
      + (if (i : ℕ) + 1 < ℓ then
          ((i : ℕ) + 1 : ℤ) * ((-1) ^ ((i : ℕ) + 1) * elemSymm n x ((i : ℕ) + 1)) else 0) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
  by_cases hi : (i : ℕ) + 1 < ℓ
  · rw [if_pos hi]
    have hzero : ∀ k ∈ Finset.range ℓ, k ∉ Finset.range ((i : ℕ) + 1 + 1) →
        (if h : k < ℓ then Pmat n ℓ x i ⟨k, h⟩ *
          Emat n ℓ x ⟨k, h⟩ ⟨0, by have := i.isLt; omega⟩ else 0) = 0 := by
      intro k hk hk'
      rw [Finset.mem_range] at hk hk'
      push_neg at hk'
      rw [dif_pos hk, Pmat_apply_zero n ℓ x i k hk (by omega) (by omega), zero_mul]
    rw [← Finset.sum_subset (Finset.range_subset.mpr (by omega)) hzero]
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [dif_pos (by omega), Pmat_apply_le n ℓ x i k (by omega) (by omega), Emat_zero]
    · rw [dif_pos (by omega), Pmat_apply_succ n ℓ x i ((i : ℕ) + 1) (by omega) rfl, Emat_zero]
  · rw [if_neg hi]
    have hℓ : (i : ℕ) + 1 = ℓ := by
      have := i.isLt
      omega
    rw [add_zero, show (i : ℕ) + 1 = ℓ from hℓ]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : k ≤ (i : ℕ) := by omega
    rw [dif_pos hk, Pmat_apply_le n ℓ x i k hk hk', Emat_zero,
      show (i : ℕ) + 1 - k = ℓ - k from by omega]

private lemma mul_Emat_zero_lt (n ℓ : ℕ) (x : Fin n → ℤ) (i : Fin ℓ)
    (hi : (i : ℕ) + 1 < ℓ) :
    (Pmat n ℓ x * Emat n ℓ x) i ⟨0, by have := i.isLt; omega⟩ = 0 := by
  rw [mul_Emat_zero_eq, if_pos hi, newton_range]
  push_cast
  ring

private lemma mul_Emat_zero_last (n : ℕ) (x : Fin n → ℤ) (m : ℕ) :
    (Pmat n (m + 1) x * Emat n (m + 1) x) ⟨m, by omega⟩ ⟨0, by omega⟩ =
      -((-1) ^ (m + 1) * ((m + 1) : ℤ) * elemSymm n x (m + 1)) := by
  have key := mul_Emat_zero_eq n (m + 1) x ⟨m, by omega⟩
  have hi : ¬ ((⟨m, by omega⟩ : Fin (m + 1)) : ℕ) + 1 < m + 1 := by simp
  rw [if_neg hi, add_zero] at key
  rw [key]
  have := newton_range n x (m + 1)
  simpa using this

private lemma mul_Emat_super (n ℓ : ℕ) (x : Fin n → ℤ) (i : Fin ℓ) (h : (i : ℕ) + 1 < ℓ) :
    (Pmat n ℓ x * Emat n ℓ x) i ⟨(i : ℕ) + 1, h⟩ = ((i : ℕ) + 1 : ℤ) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
  · rw [Pmat_apply_succ n ℓ x i ((i : ℕ) + 1) h rfl, Emat_self]
    ring
  · intro k _ hk
    by_cases hk1 : (k : ℕ) ≤ (i : ℕ)
    · rw [show Emat n ℓ x k ⟨(i : ℕ) + 1, h⟩ = 0 from by
        simp only [Emat]
        rw [if_neg (by omega : ¬ ((i : ℕ) + 1) ≤ (k : ℕ))]]
      ring
    · push_neg at hk1
      have hk2 : ¬ ((k : ℕ) = (i : ℕ) + 1) := by
        intro h'
        exact hk (Fin.ext h')
      rw [Pmat_apply_zero n ℓ x i k k.isLt (by omega) hk2, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

private lemma mul_Emat_upper_zero (n ℓ : ℕ) (x : Fin n → ℤ) (i j : Fin ℓ)
    (hij : (i : ℕ) + 1 < (j : ℕ)) : (Pmat n ℓ x * Emat n ℓ x) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : (k : ℕ) < (j : ℕ)
  · rw [show Emat n ℓ x k j = 0 from by
      simp only [Emat]
      rw [if_neg (by omega : ¬ (j : ℕ) ≤ (k : ℕ))]]
    ring
  · push_neg at hk
    rw [Pmat_apply_zero n ℓ x i k k.isLt (by omega) (by omega), zero_mul]

private lemma prod_fin_succ_eq_factorial (m : ℕ) :
    (∏ a : Fin m, ((a : ℕ) + 1 : ℤ)) = (m.factorial : ℤ) := by
  have h := Fin.prod_univ_eq_prod_range (fun i => ((i : ℕ) + 1 : ℤ)) m
  rw [h]
  rw [show (∏ i ∈ Finset.range m, ((i : ℕ) + 1 : ℤ)) = (∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℤ)) from rfl]
  rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial, Nat.cast_factorial]

private lemma factorial_succ_cast (m : ℕ) :
    ((m + 1).factorial : ℤ) = ((m + 1 : ℕ) : ℤ) * (m.factorial : ℤ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

private theorem det_Pmat_eq_mul_elemSymm (n ℓ : ℕ) (x : Fin n → ℤ) :
    (Pmat n ℓ x).det = (Nat.factorial ℓ : ℤ) * elemSymm n x ℓ := by
  rcases ℓ with _ | m
  · rw [Matrix.det_fin_zero]
    simp [elemSymm_zero]
  · set A := Pmat n (m + 1) x * Emat n (m + 1) x
    have hdet : (Pmat n (m + 1) x).det = A.det := by
      rw [show A = Pmat n (m + 1) x * Emat n (m + 1) x from rfl, Matrix.det_mul,
        det_Emat, mul_one]
    rw [hdet, Matrix.det_succ_column_zero]
    have hsingle : (∑ i : Fin (m + 1), (-1) ^ (i : ℕ) * A i ⟨0, by omega⟩ *
        (A.submatrix i.succAbove Fin.succ).det) =
        (-1) ^ m * A ⟨m, by omega⟩ ⟨0, by omega⟩ *
          (A.submatrix (Fin.last m).succAbove Fin.succ).det := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · rw [show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl]
        simp only [Fin.val_last]
      · intro i _ hi
        have hval : (i : ℕ) < m := by
          have h1 := i.isLt
          have h2 : (i : ℕ) ≠ m := by
            intro h'
            exact hi (Fin.ext h')
          omega
        have hzero : A i ⟨0, by omega⟩ = 0 := by
          rw [show A i ⟨0, by omega⟩ = (Pmat n (m + 1) x * Emat n (m + 1) x) i
            ⟨0, by omega⟩ from rfl]
          exact mul_Emat_zero_lt n (m + 1) x i (by omega)
        rw [hzero]
        ring
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    rw [show (∑ i : Fin (m + 1), (-1) ^ (i : ℕ) * A i 0 *
        (A.submatrix i.succAbove Fin.succ).det) =
        ∑ i : Fin (m + 1), (-1) ^ (i : ℕ) * A i ⟨0, by omega⟩ *
          (A.submatrix i.succAbove Fin.succ).det from rfl]
    rw [hsingle]
    have hlast : A ⟨m, by omega⟩ ⟨0, by omega⟩ =
        -((-1) ^ (m + 1) * ((m + 1) : ℤ) * elemSymm n x (m + 1)) := by
      rw [show A = Pmat n (m + 1) x * Emat n (m + 1) x from rfl]
      exact mul_Emat_zero_last n x m
    have hminor : (A.submatrix (Fin.last m).succAbove Fin.succ).det = (m.factorial : ℤ) := by
      rw [show (Fin.last m).succAbove = (Fin.castSucc : Fin m → Fin (m + 1)) from
        Fin.succAbove_last]
      have htri : (A.submatrix Fin.castSucc Fin.succ).BlockTriangular OrderDual.toDual := by
        intro a b hab
        have hab' : (a : ℕ) < (b : ℕ) := hab
        have h := mul_Emat_upper_zero n (m + 1) x (Fin.castSucc a) (Fin.succ b) (by
          show (Fin.castSucc a : ℕ) + 1 < (Fin.succ b : ℕ)
          simp only [Fin.coe_castSucc, Fin.val_succ]
          omega)
        exact h
      rw [Matrix.det_of_lowerTriangular _ htri]
      apply Eq.trans _ (prod_fin_succ_eq_factorial m)
      apply Finset.prod_congr rfl
      intro a _
      have h := mul_Emat_super n (m + 1) x a (by
        exact Nat.succ_lt_succ (by simpa using a.isLt))
      simpa using h
    rw [hlast, hminor]
    have h2 : (-1 : ℤ) ^ (m * 2) = 1 := by
      rw [mul_comm, pow_mul]
      norm_num
    rw [show (-1 : ℤ) ^ (m + 1) = (-1) ^ m * (-1) from by rw [pow_succ]]
    ring_nf
    rw [h2]
    rw [show ((1 + m).factorial : ℤ) = ((m + 1).factorial : ℤ) from by
      rw [show 1 + m = m + 1 from by omega]]
    rw [show (((m + 1).factorial : ℤ)) = ((m : ℤ) + 1) * (m.factorial : ℤ) from by
      rw [factorial_succ_cast]
      push_cast
      ring]
    ring

/-- 27. Theorem: `det (P_ℓ) = ℓ! c_ℓ` and `det (Q_ℓ) = s_ℓ`. -/
theorem det_Pmat_Qmat (n ℓ : ℕ) (x : Fin n → ℤ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) :
    det ℓ (Pmat n ℓ x) = (Nat.factorial ℓ : ℤ) * elemSymm n x ℓ ∧
      powSum n x ℓ = det ℓ (Qmat n ℓ x) := by
  constructor
  · rw [show det ℓ (Pmat n ℓ x) = (Pmat n ℓ x).det from det_eq_mathlib ℓ _]
    exact det_Pmat_eq_mul_elemSymm n ℓ x
  · exact det_Qmat_eq_powSum n ℓ x hℓ

end Det

namespace Det

/-- Expansion of `det` along row `i` (reproved from `det_eq_mathlib` and `Matrix.det_succ_row`). -/
private lemma det_minor_eq_sum (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) :
    det n A = ∑ k : Fin n, (-1 : ℤ) ^ ((i : ℕ) + (k : ℕ)) * A i k * det (n - 1) (minor A i k) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    show detRec (m + 1) A = _
    rw [det_eq_mathlib, Matrix.det_succ_row A i]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : (A.submatrix i.succAbove k.succAbove).det = det (m + 1 - 1) (minor A i k) := by
      show _ = detRec m (minor A i k)
      rw [det_eq_mathlib]
      rfl
    rw [h]

/-- Row expansion of a matrix whose row `i` has been replaced. -/
private lemma det_updateRow_eq_sum (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ)
    (i : Fin n) :
    det n (A.updateRow i v) = ∑ k : Fin n, (-1 : ℤ) ^ ((i : ℕ) + (k : ℕ)) * v k *
      det (n - 1) (minor (A.updateRow i v) i k) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    show detRec (m + 1) _ = _
    rw [det_eq_mathlib, Matrix.det_succ_row _ i]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.updateRow_self]
    have h : ((A.updateRow i v).submatrix i.succAbove k.succAbove).det
        = det (m + 1 - 1) (minor (A.updateRow i v) i k) := by
      show _ = detRec m _
      rw [det_eq_mathlib]
      rfl
    rw [h]

/-- Replacing row `i` by the `i`-th row and then column `i` by the negative of the
`i`-th row recovers an antisymmetric matrix. -/
private lemma updateRow_updateCol_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsAntisymmetric n A) (i : Fin n) :
    (A.updateRow i (fun k => A i k)).updateCol i (fun k => -A i k) = A := by
  ext a b
  simp only [Matrix.updateCol_apply, Matrix.updateRow_apply]
  by_cases hb : b = i
  · rw [if_pos hb, hb]
    have h := hA.2 a i
    linarith
  · rw [if_neg hb]
    by_cases ha : a = i
    · subst ha
      simp
    · rw [if_neg ha]

end Det

namespace Det

lemma monotone_to_emb {n : ℕ} {s : Finset (Fin n)} {k : ℕ} (h : s.card = k)
    {f : Fin k → Fin n} (hfs : ∀ x, f x ∈ s) (hmono : StrictMono f) : f = s.orderEmbOfFin h :=
  Finset.orderEmbOfFin_unique h hfs hmono

lemma submatrixDel_swap_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsAntisymmetric n A)
    (i k l : Fin n) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    Matrix.det (A.submatrix
        (({i, l}ᶜ : Finset (Fin n)).orderEmbOfFin (k := n - 2) (by rw [Finset.card_compl, Finset.card_pair hil, Fintype.card_fin]))
        (({k, i}ᶜ : Finset (Fin n)).orderEmbOfFin (k := n - 2) (by rw [Finset.card_compl, Finset.card_pair hik.symm, Fintype.card_fin]))) =
      (-1 : ℤ) ^ (n - 2) * Matrix.det (del2RC (n := n) A i k l hik hil) := by
  have hki : ∀ x, (({k, i}ᶜ : Finset (Fin n)).orderEmbOfFin (k := n - 2) (by rw [Finset.card_compl, Finset.card_pair hik.symm, Fintype.card_fin])) x =
      (({i, k}ᶜ : Finset (Fin n)).orderEmbOfFin (k := n - 2) (by rw [Finset.card_compl, Finset.card_pair hik, Fintype.card_fin])) x := by
    intro x
    have hp : ∀ y, y ∈ ({k, i}ᶜ : Finset (Fin n)) → y ∈ ({i, k}ᶜ : Finset (Fin n)) := by
      intro y hy
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hy ⊢
      exact ⟨hy.2, hy.1⟩
    exact congrFun (monotone_to_emb (s := {i, k}ᶜ) _ (fun y => hp _ (Finset.orderEmbOfFin_mem _ _ y))
      (Finset.orderEmbOfFin _ _).strictMono) x
  have h : A.submatrix
      (({i, l}ᶜ : Finset (Fin n)).orderEmbOfFin (k := n - 2) (by rw [Finset.card_compl, Finset.card_pair hil, Fintype.card_fin]))
      (({k, i}ᶜ : Finset (Fin n)).orderEmbOfFin (k := n - 2) (by rw [Finset.card_compl, Finset.card_pair hik.symm, Fintype.card_fin])) =
      -(A.submatrix
      (({i, k}ᶜ : Finset (Fin n)).orderEmbOfFin (k := n - 2) (by rw [Finset.card_compl, Finset.card_pair hik, Fintype.card_fin]))
      (({i, l}ᶜ : Finset (Fin n)).orderEmbOfFin (k := n - 2) (by rw [Finset.card_compl, Finset.card_pair hil, Fintype.card_fin]))).transpose := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.neg_apply]
    rw [hki b]
    have h := hA.2 (({i, l}ᶜ : Finset (Fin n)).orderEmbOfFin (by rw [Finset.card_compl, Finset.card_pair hil, Fintype.card_fin]) a)
      (({i, k}ᶜ : Finset (Fin n)).orderEmbOfFin (by rw [Finset.card_compl, Finset.card_pair hik, Fintype.card_fin]) b)
    linarith
  rw [h, Matrix.det_neg, Matrix.det_transpose]
  have h3 : Matrix.det (A.submatrix
      (({i, k}ᶜ : Finset (Fin n)).orderEmbOfFin (k := n - 2) (by rw [Finset.card_compl, Finset.card_pair hik, Fintype.card_fin]))
      (({i, l}ᶜ : Finset (Fin n)).orderEmbOfFin (k := n - 2) (by rw [Finset.card_compl, Finset.card_pair hil, Fintype.card_fin]))) =
      Matrix.det (del2RC (n := n) A i k l hik hil) := by
    rw [del2RC]
    congr 2 <;> rfl
  rw [h3]
  rw [Fintype.card_fin]

end Det
