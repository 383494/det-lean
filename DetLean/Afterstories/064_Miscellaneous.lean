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

/-- Auxiliary: the double-sum bridge in `minorSum_mul_comm` as an equality of the
single sums of principal `k × k` minors of `A * B` and `B * A`. -/
private theorem principalMinorSum_subtype_comm (m n k : ℕ) (hmn : n ≤ m) (hk : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin m) ℤ) :
    (∑ rows : { rows : Finset (Fin m) // rows.card = k },
        det k ((A * B).submatrix (rows.1.orderEmbOfFin rows.2) (rows.1.orderEmbOfFin rows.2)))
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
  rw [Finset.sum_congr rfl (fun rows _ => hAB rows.1 rows.2)]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))]
  exact Finset.sum_congr rfl (fun cols _ => (hBA cols.1 cols.2).symm)

/-- 3 (continued). The outer principal-minor equality from Example 3:
for `m ≥ n`, `k ≤ n`, `A` of size `m × n` and `B` of size `n × m`,
`∑_{|S|=k} det ((A*B)|_S) = ∑_{|S|=k} det ((B*A)|_S)`, stated as
`principalMinorSum m (A * B) k = principalMinorSum n (B * A) k`. -/
theorem principalMinorSum_mul_comm (m n k : ℕ) (hmn : n ≤ m) (hk : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin m) ℤ) :
    principalMinorSum m (A * B) k = principalMinorSum n (B * A) k := by
  have hconv (N : ℕ) (M : Matrix (Fin N) (Fin N) ℤ)
      (s : Finset (Fin N)) (hs : s.card = k) :
      principalMinor M s
        = det k (M.submatrix (s.orderEmbOfFin hs) (s.orderEmbOfFin hs)) := by
    rw [principalMinor,
      show det k _ = (M.submatrix (s.orderEmbOfFin hs) (s.orderEmbOfFin hs)).det from
        det_eq_mathlib _ _]
    let e : Fin k ≃ Fin s.card := (finCongr hs).symm
    have he : (s.orderEmbOfFin hs) = (s.orderEmbOfFin rfl) ∘ e := by
      funext a
      rfl
    rw [he, ← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self e]
  have hsum (N : ℕ) (M : Matrix (Fin N) (Fin N) ℤ) :
      principalMinorSum N M k
        = ∑ s : {s : Finset (Fin N) // s.card = k},
            det k (M.submatrix (s.1.orderEmbOfFin s.2) (s.1.orderEmbOfFin s.2)) := by
    rw [principalMinorSum, Finset.sum_subtype (p := fun s : Finset (Fin N) => s.card = k)
      (Finset.powersetCard k Finset.univ) (by intro s; simp [Finset.mem_powersetCard])]
    apply Finset.sum_congr rfl
    intro s _
    exact hconv N M s.1 s.2
  rw [hsum m (A * B), hsum n (B * A)]
  exact principalMinorSum_subtype_comm m n k hmn hk A B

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

/-- 4 (continued). The case `x = 1` of `det_scalar_add_mul`:
`det (I_m + A B) = det (I_n + B A)` for `m ≥ n`. -/
theorem det_one_add_mul_comm (m n : ℕ) (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin m) ℤ) :
    det m ((1 : Matrix (Fin m) (Fin m) ℤ) + A * B)
      = det n ((1 : Matrix (Fin n) (Fin n) ℤ) + B * A) := by
  simpa using det_scalar_add_mul m n hmn A B 1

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

/- Helper for item 2: principal minors of the negated matrix. -/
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

/-- 2. Example: for a number `x`,
`det (x Iₙ + A) = xⁿ + ∑_{k=1}^{n} x^{n-k} ∑_{j₁<…<j_k} det (A{j₁,…,j_k}{j₁,…,j_k})`. -/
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

/-- 10 (continued). The `n = 2` case of the book's `adj (-A) = ∑ c_k A^{n-1-k}` formula:
for `A = [[a, b], [c, d]]` over `ℤ`, `adj (-A) = 1·A + (-(a+d))·I`, and consequently
`adj A = -(1·A + (-(a+d))·I)`. -/
theorem adjugate_neg_two (A : Matrix (Fin 2) (Fin 2) ℤ) :
    adjugate 2 (-A)
        = (1 : ℤ) • A + (-(A 0 0 + A 1 1) : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      adjugate 2 A
        = -((1 : ℤ) • A + (-(A 0 0 + A 1 1) : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
  constructor
  · rw [show adjugate 2 (-A) = (-A).adjugate from rfl, Matrix.adjugate_fin_two]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  · rw [show adjugate 2 A = A.adjugate from rfl, Matrix.adjugate_fin_two]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp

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
  classical
  have hrho_pos : ∀ {m : ℕ} (p : Fin (m + 1)) (q : Fin m),
      (q : ℕ) + ρ ((p.succAbove q : Fin (m + 1)) : ℕ) (p : ℕ) = (p.succAbove q : ℕ) := by
    intro m p q
    by_cases h : (q : ℕ) < (p : ℕ)
    · rw [Fin.succAbove_of_castSucc_lt p q h]
      show (q : ℕ) + (if (↑(q.castSucc) : ℤ) < (↑p : ℤ) then 0 else 1) = (q.castSucc : ℕ)
      rw [if_pos (by change ((q : ℕ) : ℤ) < ((p : ℕ) : ℤ); omega)]
      simp
    · rw [Fin.succAbove_of_le_castSucc p q (by change (p : ℕ) ≤ (q : ℕ); omega : p ≤ q.castSucc)]
      show (q : ℕ) + (if (↑(q.succ) : ℤ) < (↑p : ℤ) then 0 else 1) = (q.succ : ℕ)
      rw [if_neg (by change ¬ ((q : ℕ) + 1 : ℤ) < ((p : ℕ) : ℤ); omega)]
      simp [Fin.val_succ, Nat.add_comm]
  have hrho_add : ∀ (a b : ℕ), a ≠ b → ρ (a : ℤ) (b : ℤ) + ρ (b : ℤ) (a : ℤ) = 1 := by
    intro a b hab
    unfold ρ
    split_ifs <;> omega
  match n with
  | 0 => exact i.elim0
  | 1 =>
    rw [det_antisymmetric_one A hA]
    symm
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l _
    have hki : k = i := Subsingleton.elim k i
    simp [hki]
  | m + 2 =>
    have hcol := det_expansion_any_column (m + 2) (by omega) A i
    have hdet : ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ), det r M = M.det :=
      fun r M => det_eq_mathlib r M
    rw [hcol]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hki : k = i
    · rw [hki, hA.1 i]
      simp
    · have hik : i ≠ k := fun h => hki h.symm
      have hsum_reindex :
          (∑ l : Fin (m + 2), if h : k ≠ i ∧ l ≠ i then
            (-1 : ℤ) ^ ((k : ℕ) + (l : ℕ) + ρ (i : ℕ) (k : ℕ) + ρ (i : ℕ) (l : ℕ)) *
              A i k * A i l *
                (del2RC A i k l (fun hki => h.1 hki.symm) (fun hli => h.2 hli.symm)).det
            else 0) =
          ∑ l' : Fin (m + 1),
            (-1 : ℤ) ^ ((k : ℕ) + (i.succAbove l' : ℕ) + ρ (i : ℕ) (k : ℕ) +
              ρ (i : ℕ) (i.succAbove l' : ℕ)) *
              A i k * A i (i.succAbove l') *
                (del2RC A i k (i.succAbove l') hik
                  (fun h => Fin.succAbove_ne i l' h.symm)).det := by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [ne_eq, not_true, and_false, false_and, dite_false, zero_add, add_zero]
        apply Finset.sum_congr rfl
        intro l' _
        rw [dif_pos ⟨hki, Fin.succAbove_ne i l'⟩]
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hik
      rw [hdet (m + 2 - 1) (minor A k i), hsum_reindex]
      have hrow := det_expansion_any_row (m + 1) (by omega)
        (A.submatrix k.succAbove i.succAbove) q
      have hrow' : (A.submatrix k.succAbove i.succAbove).det =
          ∑ l' : Fin (m + 1), (-1 : ℤ) ^ ((q : ℕ) + (l' : ℕ)) *
            (A.submatrix k.succAbove i.succAbove) q l' *
              ((A.submatrix k.succAbove i.succAbove).submatrix q.succAbove l'.succAbove).det := by
        simp only [hdet] at hrow
        exact hrow
      rw [show (minor A k i).det = (A.submatrix k.succAbove i.succAbove).det from rfl, hrow',
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l' _
      have hentry : (A.submatrix k.succAbove i.succAbove) q l' = A i (i.succAbove l') := by
        simp only [Matrix.submatrix_apply, hq]
      have horder_eq : ∀ {n d d' : ℕ} (s : Finset (Fin n)) (hd : s.card = d)
          (e : Fin d' ≃ Fin d), StrictMono e → StrictMono e.symm → (f : Fin d' → Fin n) →
          (∀ x, f x ∈ s) → StrictMono f →
          ∀ x, f x = s.orderEmbOfFin hd (e x) := by
        intro n d d' s hd e he hes f hfs hf x
        have hcomp : f ∘ e.symm = s.orderEmbOfFin hd := by
          apply Finset.orderEmbOfFin_unique hd
          · intro z; exact hfs (e.symm z)
          · exact hf.comp hes
        calc f x = (f ∘ e.symm) (e x) := by rw [Function.comp_apply, Equiv.symm_apply_apply]
          _ = s.orderEmbOfFin hd (e x) := by rw [hcomp]
      have hfsR : ∀ x : Fin m, k.succAbove (q.succAbove x) ∈ ({i, k}ᶜ : Finset (Fin (m + 2))) := by
        intro x
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, Fin.succAbove_ne k (q.succAbove x)⟩
        rw [← hq]
        exact (Fin.strictMono_succAbove k).injective.ne (Fin.succAbove_ne q x)
      have hmonoR : StrictMono (fun x : Fin m => k.succAbove (q.succAbove x)) :=
        (Fin.strictMono_succAbove k).comp (Fin.strictMono_succAbove q)
      have hfsC : ∀ x : Fin m, i.succAbove (l'.succAbove x) ∈
          ({i, i.succAbove l'}ᶜ : Finset (Fin (m + 2))) := by
        intro x
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Fin.succAbove_ne i (l'.succAbove x),
          (Fin.strictMono_succAbove i).injective.ne (Fin.succAbove_ne l' x)⟩
      have hmonoC : StrictMono (fun x : Fin m => i.succAbove (l'.succAbove x)) :=
        (Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove l')
      have hmat : ((A.submatrix k.succAbove i.succAbove).submatrix q.succAbove l'.succAbove).det =
          (del2RC A i k (i.succAbove l') hik (fun h => Fin.succAbove_ne i l' h.symm)).det := by
        have hmeq : ((A.submatrix k.succAbove i.succAbove).submatrix q.succAbove l'.succAbove) =
            del2RC A i k (i.succAbove l') hik (fun h => Fin.succAbove_ne i l' h.symm) := by
          ext a b
          simp only [Matrix.submatrix_apply, del2RC, submatrixDel]
          refine congrArg₂ A ?_ ?_
          · exact horder_eq (s := ({i, k}ᶜ : Finset (Fin (m + 2))))
              (d := m + 2 - ({i, k} : Finset (Fin (m + 2))).card) (d' := m)
              (by rw [Finset.card_compl, Fintype.card_fin])
              (finCongr _) (fun _ _ h => h) (fun _ _ h => h) _ hfsR hmonoR a
          · exact horder_eq (s := ({i, i.succAbove l'}ᶜ : Finset (Fin (m + 2))))
              (d := m + 2 - ({i, i.succAbove l'} : Finset (Fin (m + 2))).card) (d' := m)
              (by rw [Finset.card_compl, Fintype.card_fin])
              (finCongr _) (fun _ _ h => h) (fun _ _ h => h) _ hfsC hmonoC b
        exact congrArg Matrix.det hmeq
      have hAki : A k i = -A i k := by have := hA.2 k i; linarith
      rw [hentry, hAki]
      have hqpos := hrho_pos k q
      rw [hq] at hqpos
      have hlpos := hrho_pos i l'
      have hadd := hrho_add ((i.succAbove l' : ℕ)) (i : ℕ)
        (fun h => Fin.succAbove_ne i l' (Fin.ext h))
      have hpow : (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) * (-1 : ℤ) ^ ((q : ℕ) + (l' : ℕ)) =
          -(-1 : ℤ) ^ ((k : ℕ) + (i.succAbove l' : ℕ) + ρ (i : ℕ) (k : ℕ) +
            ρ (i : ℕ) (i.succAbove l' : ℕ)) := by
        rw [← pow_add]
        have h1 : (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ) + ((q : ℕ) + (l' : ℕ))) =
            (-1 : ℤ) ^ (((k : ℕ) + (i.succAbove l' : ℕ) + ρ (i : ℕ) (k : ℕ) +
              ρ (i : ℕ) (i.succAbove l' : ℕ)) + 1) := by
          have hmod : ((k : ℕ) + (i : ℕ) + ((q : ℕ) + (l' : ℕ))) % 2 =
              (((k : ℕ) + (i.succAbove l' : ℕ) + ρ (i : ℕ) (k : ℕ) +
                ρ (i : ℕ) (i.succAbove l' : ℕ)) + 1) % 2 := by
            omega
          rw [neg_one_pow_eq_pow_mod_two ((k : ℕ) + (i : ℕ) + ((q : ℕ) + (l' : ℕ))),
            neg_one_pow_eq_pow_mod_two (((k : ℕ) + (i.succAbove l' : ℕ) + ρ (i : ℕ) (k : ℕ) +
              ρ (i : ℕ) (i.succAbove l' : ℕ)) + 1), hmod]
        rw [h1, pow_succ]
        ring
      rw [show (-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) * -A i k *
          ((-1 : ℤ) ^ ((q : ℕ) + (l' : ℕ)) * A i (i.succAbove l') *
            ((A.submatrix k.succAbove i.succAbove).submatrix q.succAbove l'.succAbove).det) =
          ((-1 : ℤ) ^ ((k : ℕ) + (i : ℕ)) * (-1 : ℤ) ^ ((q : ℕ) + (l' : ℕ))) *
            -(A i k * A i (i.succAbove l') *
              ((A.submatrix k.succAbove i.succAbove).submatrix q.succAbove l'.succAbove).det)
          from by ring]
      rw [hpow, hmat]
      ring

namespace MiscPf1213


open Matrix Finset
open Det

noncomputable def pfS {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (s : Finset (Fin N)) : ℤ :=
  pfaffian s.card (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl))

noncomputable def DSub {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) {m : ℕ}
    (rEmb cEmb : Fin m → Fin N) : ℤ :=
  (A.submatrix rEmb cEmb).det

lemma pfS_congr {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) {s t : Finset (Fin N)} (h : s = t) :
    pfS A s = pfS A t := by
  subst h
  rfl

lemma strictMono_pos_card {N m : ℕ} (rEmb : Fin m → Fin N) (hr : StrictMono rEmb)
    (R : Finset (Fin N)) (hrange : Set.range rEmb = ↑R) (p : Fin m) :
    (p : ℕ) = ((R.filter (fun x => x < rEmb p)).card) := by
  have hc1 : (Finset.Iio p).card = (p : ℕ) := Fin.card_Iio p
  have hcard : (Finset.Iio p).card = (R.filter (fun x => x < rEmb p)).card := by
    apply Finset.card_bij (fun a _ => rEmb a)
    · intro a ha
      rw [Finset.mem_Iio] at ha
      apply Finset.mem_filter.mpr
      have hmem : rEmb a ∈ (↑R : Set (Fin N)) := by rw [← hrange]; exact ⟨a, rfl⟩
      exact ⟨hmem, hr.lt_iff_lt.mpr ha⟩
    · intro a _ b _ h
      exact hr.injective h
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨b, hb⟩ := (show x ∈ Set.range rEmb from hrange ▸ hx.1)
      refine ⟨b, ?_, hb⟩
      rw [Finset.mem_Iio]
      apply hr.lt_iff_lt.mp
      rw [hb]
      exact hx.2
  omega

lemma range_comp_succAbove {N m : ℕ} (rEmb : Fin (m + 1) → Fin N) (hr : StrictMono rEmb)
    (R : Finset (Fin N)) (hrange : Set.range rEmb = ↑R) (p : Fin (m + 1)) :
    Set.range (fun a : Fin m => rEmb (p.succAbove a)) = ↑((R.erase (rEmb p))) := by
  have hinj := hr.injective
  ext x
  simp only [Set.mem_range, Finset.coe_erase, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hrange]; exact ⟨p.succAbove a, rfl⟩
    · exact fun h => (Fin.succAbove_ne p a) (hinj h)
  · rintro ⟨hx, hne⟩
    have hxR : x ∈ Set.range rEmb := hrange ▸ hx
    obtain ⟨b, hb⟩ := hxR
    have hbp : b ≠ p := by
      intro h
      rw [h] at hb
      exact hne hb.symm
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hbp
    exact ⟨a, by rw [ha, hb]⟩

lemma strictMono_eq_orderEmb {N m : ℕ} {g : Fin m → Fin N} (hg : StrictMono g)
    (s : Finset (Fin N)) (hs : s.card = m) (hrange : Set.range g = ↑s) :
    g = ⇑(s.orderEmbOfFin hs) := by
  apply (StrictMono.range_inj hg (s.orderEmbOfFin hs).strictMono).mp
  rw [hrange, range_orderEmbOfFin]

lemma pfS_of_strictMono {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (g : Fin m → Fin N)
    (hg : StrictMono g) (t : Finset (Fin N)) (hcard : t.card = m)
    (hrange : Set.range g = ↑t) :
    pfaffian m (A.submatrix g g) = pfS A t := by
  subst m
  rw [pfS]
  have hgeq : g = ⇑(t.orderEmbOfFin rfl) := strictMono_eq_orderEmb hg t rfl hrange
  rw [hgeq]

lemma pfS_isAnti {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A)
    (s : Finset (Fin N)) : IsAntisymmetric s.card (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) :=
  IsAntisymmetric.submatrix A hA _

lemma DSub_of_strictMono_ranges {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℤ)
    {rEmb rEmb' cEmb cEmb' : Fin m → Fin N}
    (hr : StrictMono rEmb) (hc : StrictMono cEmb) (hr' : StrictMono rEmb') (hc' : StrictMono cEmb')
    (hr_eq : Set.range rEmb = Set.range rEmb') (hc_eq : Set.range cEmb = Set.range cEmb') :
    DSub A rEmb cEmb = DSub A rEmb' cEmb' := by
  have h1 : rEmb = rEmb' := (StrictMono.range_inj hr hr').mp hr_eq
  have h2 : cEmb = cEmb' := (StrictMono.range_inj hc hc').mp hc_eq
  subst h1
  subst h2
  rfl


noncomputable def posIn {N : ℕ} (s : Finset (Fin N)) (x : Fin N) : ℕ :=
  (s.filter (fun y => y < x)).card

lemma posIn_eq_of_strictMono {N m : ℕ} (rEmb : Fin m → Fin N) (hr : StrictMono rEmb)
    (s : Finset (Fin N)) (hrange : Set.range rEmb = ↑s) (q : Fin m) :
    posIn s (rEmb q) = (q : ℕ) := by
  rw [posIn]
  exact (strictMono_pos_card rEmb hr s hrange q).symm

lemma posIn_erase {N : ℕ} (s : Finset (Fin N)) {k x : Fin N} (hk : k ∈ s) (hxk : x ≠ k) :
    posIn (s.erase k) x + (if k < x then 1 else 0) = posIn s x := by
  by_cases hkx : k < x
  · rw [if_pos hkx]
    have hset : (s.erase k).filter (fun y => y < x) = (s.filter (fun y => y < x)).erase k := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [posIn, posIn, hset]
    have hkT : k ∈ s.filter (fun y => y < x) := Finset.mem_filter.mpr ⟨hk, hkx⟩
    rw [Finset.card_erase_of_mem hkT]
    have hpos : 1 ≤ (s.filter (fun y => y < x)).card := Finset.card_pos.mpr ⟨k, hkT⟩
    omega
  · rw [if_neg hkx, Nat.add_zero, posIn, posIn]
    congr 1
    ext y
    constructor
    · intro hy
      have hyf := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hyf.1).2, hyf.2⟩
    · intro hy
      have hy' := Finset.mem_filter.mp hy
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_erase.mpr ⟨?_, hy'.1⟩, hy'.2⟩
      intro hyk
      exact hkx (hyk ▸ hy'.2)

lemma posIn_add_one_le {N : ℕ} (s : Finset (Fin N)) (x : Fin N) : posIn s x ≤ s.card := by
  exact Finset.card_le_card (Finset.filter_subset _ _)

lemma sum_fin_of_strictMono {N m : ℕ} (rEmb : Fin m → Fin N) (hr : StrictMono rEmb)
    (s : Finset (Fin N)) (hs : s.card = m) (hrange : Set.range rEmb = ↑s) (F : Fin N → ℤ) :
    ∑ q : Fin m, F (rEmb q) = ∑ x ∈ s, F x := by
  have heq : rEmb = ⇑(s.orderEmbOfFin hs) := strictMono_eq_orderEmb hr s hs hrange
  rw [heq]
  have h := Equiv.sum_comp (s.orderIsoOfFin hs).toEquiv (fun x : {x // x ∈ s} => F (x : Fin N))
  exact h.trans (Finset.sum_coe_sort s F)

lemma succAbove_val_fin {n : ℕ} (p : Fin (n+1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rw [Fin.succAbove]
  by_cases h : (i : ℕ) < (p : ℕ)
  · rw [if_pos (Fin.lt_def.mpr h), if_pos h]; rfl
  · rw [if_neg (fun hh => h (Fin.lt_def.mp hh)), if_neg h]
    simp only [Fin.val_succ]

lemma delEmbI_range_fin {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j) :
    Set.range (Det.Det.Pfsign.delEmbI i j) = {x : Fin (m + 2) | x ≠ i ∧ x ≠ j} := by
  have e1 : ∀ a : Fin m, Det.Det.Pfsign.delEmbI i j a =
      Fin.succAbove i (Fin.succAbove
        (⟨if (j:ℕ) < (i:ℕ) then (j:ℕ) else (j:ℕ) - 1, by have := j.isLt; split_ifs <;> omega⟩ : Fin (m+1)) a) :=
    fun a => rfl
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  have hsub : Set.range (Det.Det.Pfsign.delEmbI i j) ⊆ {x : Fin (m + 2) | x ≠ i ∧ x ≠ j} := by
    rintro _ ⟨a, rfl⟩
    have ha := a.isLt
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      have hv : (Det.Det.Pfsign.delEmbI i j a : ℕ) = (i : ℕ) := congrArg Fin.val h
      rw [e1] at hv
      simp only [succAbove_val_fin] at hv
      split_ifs at hv <;> omega
    · intro h
      have hv : (Det.Det.Pfsign.delEmbI i j a : ℕ) = (j : ℕ) := congrArg Fin.val h
      rw [e1] at hv
      simp only [succAbove_val_fin] at hv
      split_ifs at hv <;> omega
  apply Set.eq_of_subset_of_ncard_le hsub
  show Set.ncard {x : Fin (m + 2) | x ≠ i ∧ x ≠ j} ≤ Set.ncard (Set.range (Det.Det.Pfsign.delEmbI i j))
  rw [show Set.ncard (Set.range (Det.Det.Pfsign.delEmbI i j)) =
    Nat.card {x : Fin (m+2) // x ∈ Set.range (Det.Det.Pfsign.delEmbI i j)} from rfl]
  rw [Nat.card_range_of_injective (Det.Det.Pfsign.delEmbI_strictMono i j).injective]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard : Set.ncard {x : Fin (m + 2) | x ≠ i ∧ x ≠ j} =
      (Finset.univ \ {i, j} : Finset (Fin (m + 2))).card := by
    rw [← Set.ncard_coe_Finset]
    congr 1
    ext x
    simp [and_comm]
  rw [hcard]
  rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hp : ({i, j} : Finset (Fin (m + 2))).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton]
  rw [hp]


lemma deleteIJ_eq_of_strictMono {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (hij : i ≠ j)
    (g : Fin (n - 2) → Fin n) (hg : StrictMono g) (hrange : Set.range g = {x | x ≠ i ∧ x ≠ j}) :
    deleteIJ A i j hij = A.submatrix g g := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst n
  have hrange' : Set.range g = Set.range (Det.Det.Pfsign.delEmbI i j) := by
    rw [delEmbI_range_fin i j hij]
    exact hrange
  have hgeq : g = Det.Det.Pfsign.delEmbI i j :=
    (StrictMono.range_inj hg (Det.Det.Pfsign.delEmbI_strictMono i j)).mp hrange'
  rw [hgeq]
  exact Det.Det.Pfsign.deleteIJ_eq_submatrix_gen A i j hij


lemma card_sdiff_pair {N : ℕ} (s : Finset (Fin N)) {a b : Fin N}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : (s \ {a, b}).card = s.card - 2 := by
  have hsub : ({a, b} : Finset (Fin N)) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hp : ({a, b} : Finset (Fin N)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  rw [Finset.card_sdiff hsub, hp]

lemma orderEmb_lt_card_filter {N k : ℕ} (s : Finset (Fin N)) (hs : s.card = k)
    (i : Fin k) : ((i : ℕ)) = posIn s (s.orderEmbOfFin hs i) := by
  apply (posIn_eq_of_strictMono _ (s.orderEmbOfFin hs).strictMono s (range_orderEmbOfFin s hs) i).symm

lemma deleteIJ_eq_of_strictMono' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (hij : i ≠ j)
    (g : Fin (n - 2) → Fin n) (hg : StrictMono g) (hrange : Set.range g = {x | x ≠ i ∧ x ≠ j}) :
    deleteIJ A i j hij = A.submatrix g g :=
  deleteIJ_eq_of_strictMono A i j hij g hg hrange

lemma submatrix_finCongr_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : n = n) :
    M.submatrix (finCongr h) (finCongr h) = M := by
  ext i j
  rfl

set_option maxHeartbeats 800000 in
lemma pfS_row_exp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A)
    (s : Finset (Fin N)) (hn : 2 < s.card) (a : Fin N) (ha : a ∈ s) :
    pfS A s = ∑ b ∈ s, if b = a then (0 : ℤ)
      else (-1 : ℤ) ^ (posIn s a + posIn s b + ρ (posIn s a) (posIn s b) + 1) * A a b *
        pfS A (s \ {a, b}) := by
  obtain ⟨p_a, hpa⟩ : ∃ p : Fin s.card, (s.orderEmbOfFin rfl) p = a := by
    have hmem : a ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact ha
    exact hmem
  have hpa_pos : posIn s a = (p_a : ℕ) := by
    have h := posIn_eq_of_strictMono _ (s.orderEmbOfFin rfl).strictMono s (range_orderEmbOfFin s rfl) p_a
    rw [hpa] at h
    exact h
  have hemb_mono : StrictMono (s.orderEmbOfFin rfl) := (s.orderEmbOfFin rfl).strictMono
  have hemb_inj : Function.Injective (s.orderEmbOfFin rfl) := hemb_mono.injective
  have hB : IsAntisymmetric s.card (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) := pfS_isAnti A hA s
  have hB' : IsAntisymmetric s.card (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) := hB
  have hrow := pfaffian_row_expansion s.card hn _ hB' p_a
  rw [pfS]
  rw [hrow]
  have hsumR := sum_fin_of_strictMono (⇑(s.orderEmbOfFin rfl)) hemb_mono s rfl (range_orderEmbOfFin s rfl)
    (fun b : Fin N => (if b = a then (0 : ℤ) else (-1 : ℤ) ^ (posIn s a + posIn s b + ρ (posIn s a) (posIn s b) + 1) * A a b * pfS A (s \ {a, b})))
  rw [← hsumR]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjp : j = p_a
  · subst j
    simp [hpa]
  · have hjp' : p_a ≠ j := fun h => hjp h.symm
    have hb_mem : s.orderEmbOfFin rfl j ∈ s := s.orderEmbOfFin_mem rfl j
    have hb_ne : s.orderEmbOfFin rfl j ≠ a := by
      intro h
      apply hjp'
      apply hemb_inj
      rw [hpa]
      exact h.symm
    simp only [dif_neg hjp', if_neg hb_ne]
    rw [submatrix_finCongr_self]
    have hjpos : (j : ℕ) = posIn s (s.orderEmbOfFin rfl j) := orderEmb_lt_card_filter s rfl j
    have hentry : (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) p_a j = A a (s.orderEmbOfFin rfl j) := by
      rw [Matrix.submatrix_apply, hpa]
    rw [hentry, ← hpa_pos, ← hjpos]
    have hpf_eq : pfaffian (s.card - 2) (deleteIJ (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) p_a j hjp') =
        pfS A (s \ {a, s.orderEmbOfFin rfl j}) := by
      have hcard_u : (Finset.univ \ {p_a, j} : Finset (Fin s.card)).card = s.card - 2 := by
        rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hp : ({p_a, j} : Finset (Fin s.card)).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hjp']), Finset.card_singleton]
        rw [hp]
      let u : Finset (Fin s.card) := Finset.univ \ {p_a, j}
      have hc_u : Fintype.card {x : Fin s.card // x ∈ u} = s.card - 2 := (Fintype.card_coe u).trans hcard_u
      let e0 : Fin (s.card - 2) ≃o {x : Fin s.card // x ∈ u} := Fintype.orderIsoFinOfCardEq _ hc_u
      let g0 : Fin (s.card - 2) → Fin s.card := fun a => (e0 a : Fin s.card)
      have hg0 : StrictMono g0 := by
        intro a b hab
        exact e0.lt_iff_lt.mpr hab
      have hrange0 : Set.range g0 = {x : Fin s.card | x ≠ p_a ∧ x ≠ j} := by
        ext x
        simp only [Set.mem_range, Set.mem_setOf_eq]
        constructor
        · rintro ⟨a, rfl⟩
          have hm := (e0 a).2
          simp only [u, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hm
          exact hm
        · intro hx
          have hxu : x ∈ u := by
            simp only [u, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
            exact hx
          refine ⟨e0.symm ⟨x, hxu⟩, ?_⟩
          show ((e0 (e0.symm ⟨x, hxu⟩) : {x : Fin s.card // x ∈ u}) : Fin s.card) = x
          rw [e0.apply_symm_apply]
      have hdelB : deleteIJ (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) p_a j hjp' = (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).submatrix g0 g0 :=
        deleteIJ_eq_of_strictMono _ p_a j hjp' g0 hg0 hrange0
      have hmat : deleteIJ (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) p_a j hjp' =
          A.submatrix (fun a => (s.orderEmbOfFin rfl) (g0 a)) (fun a => (s.orderEmbOfFin rfl) (g0 a)) := by
        rw [hdelB]
        ext x y
        rfl
      have hg : StrictMono (fun a => (s.orderEmbOfFin rfl) (g0 a)) := hemb_mono.comp hg0
      have hrange_g : Set.range (fun a => (s.orderEmbOfFin rfl) (g0 a)) = ↑(s \ {a, s.orderEmbOfFin rfl j}) := by
        ext x
        simp only [Set.mem_range, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨w, rfl⟩
          have hg0w : g0 w ≠ p_a ∧ g0 w ≠ j := by
            have hm : g0 w ∈ Set.range g0 := ⟨w, rfl⟩
            rw [hrange0] at hm
            exact hm
          have hws : (s.orderEmbOfFin rfl) (g0 w) ∈ s := by
            have hm : (s.orderEmbOfFin rfl) (g0 w) ∈ Set.range (s.orderEmbOfFin rfl) := ⟨g0 w, rfl⟩
            rw [range_orderEmbOfFin] at hm
            exact hm
          refine ⟨hws, ?_, ?_⟩
          · intro h1
            apply hg0w.1
            apply hemb_inj
            rw [hpa]
            exact h1
          · intro h2
            apply hg0w.2
            apply hemb_inj
            exact h2
        · rintro ⟨hxs, hxne⟩
          have hxrange : x ∈ Set.range (s.orderEmbOfFin rfl) := by
            rw [range_orderEmbOfFin]
            exact hxs
          obtain ⟨y, hy⟩ := hxrange
          have hya : y ≠ p_a := by
            intro h
            apply hxne.1
            rw [← hy, h, hpa]
          have hyj : y ≠ j := by
            intro h
            apply hxne.2
            rw [← hy, h]
          have hyr : y ∈ Set.range g0 := by
            rw [hrange0]
            exact ⟨hya, hyj⟩
          obtain ⟨w, hw⟩ := hyr
          exact ⟨w, by rw [hw, hy]⟩
      calc pfaffian (s.card - 2) (deleteIJ (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) p_a j hjp')
          = pfaffian (s.card - 2) (A.submatrix (fun a => (s.orderEmbOfFin rfl) (g0 a)) (fun a => (s.orderEmbOfFin rfl) (g0 a))) := by rw [hmat]
        _ = pfS A (s \ {a, s.orderEmbOfFin rfl j}) :=
          pfS_of_strictMono A _ hg _ (card_sdiff_pair s ha hb_mem hb_ne.symm) hrange_g
    rw [hpf_eq]


lemma DSub_laplace_row {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℤ)
    (rEmb cEmb : Fin (m + 1) → Fin N) (p : Fin (m + 1)) :
    DSub A rEmb cEmb =
      ∑ q : Fin (m + 1), (-1 : ℤ) ^ ((p : ℕ) + (q : ℕ)) * A (rEmb p) (cEmb q) *
        DSub A (fun a => rEmb (p.succAbove a)) (fun b => cEmb (q.succAbove b)) := by
  unfold DSub
  rw [Matrix.det_succ_row (A.submatrix rEmb cEmb) p]
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.submatrix_submatrix]
  rfl

lemma range_comp_succAbove_erase {N m : ℕ} (rEmb : Fin (m + 1) → Fin N) (hr : StrictMono rEmb)
    (R : Finset (Fin N)) (hrange : Set.range rEmb = ↑R) (p : Fin (m + 1)) :
    Set.range (fun a : Fin m => rEmb (p.succAbove a)) = ↑(R.erase (rEmb p)) := by
  exact range_comp_succAbove rEmb hr R hrange p

lemma DSub_laplace_col {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℤ)
    (rEmb cEmb : Fin (m + 1) → Fin N) (q : Fin (m + 1)) :
    DSub A rEmb cEmb =
      ∑ r : Fin (m + 1), (-1 : ℤ) ^ ((r : ℕ) + (q : ℕ)) * A (rEmb r) (cEmb q) *
        DSub A (fun a => rEmb (r.succAbove a)) (fun b => cEmb (q.succAbove b)) := by
  unfold DSub
  rw [Matrix.det_succ_column (A.submatrix rEmb cEmb) q]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.submatrix_submatrix]
  rfl

lemma card_of_strictMono_range {N m : ℕ} (f : Fin m → Fin N) (hf : StrictMono f)
    (t : Finset (Fin N)) (hr : Set.range f = ↑t) : t.card = m := by
  have h : Set.ncard (Set.range f) = t.card := by
    rw [hr]
    exact Set.ncard_coe_Finset t
  rw [show Set.ncard (Set.range f) = Nat.card {x : Fin N // x ∈ Set.range f} from rfl,
      Nat.card_range_of_injective hf.injective, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h.symm

lemma posIn_lt_of_lt {N : ℕ} (s : Finset (Fin N)) {x y : Fin N} (hx : x ∈ s) (hxy : x < y) :
    posIn s x < posIn s y := by
  unfold posIn
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨by intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hxy⟩,
    ?_⟩
  intro heq
  have hx2 : x ∈ s.filter (fun z => z < y) := by simp [hx, hxy]
  rw [← heq] at hx2
  simp at hx2

lemma posIn_lt_iff {N : ℕ} (s : Finset (Fin N)) {x y : Fin N} (hx : x ∈ s) (hy : y ∈ s) :
    x < y ↔ posIn s x < posIn s y := by
  constructor
  · exact posIn_lt_of_lt s hx
  · intro hc
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hlt | heq
    · have h2 := posIn_lt_of_lt s hy hlt
      omega
    · subst heq
      omega

lemma sum_erase_ite {N : ℕ} (s : Finset (Fin N)) (a : Fin N) (ha : a ∈ s) (f : Fin N → ℤ) :
    ∑ x ∈ s, (if x = a then (0 : ℤ) else f x) = ∑ x ∈ s.erase a, f x := by
  have hsub : s.erase a ⊆ s := Finset.erase_subset _ _
  have h1 := Finset.sum_subset hsub (show ∀ x ∈ s, x ∉ s.erase a → (if x = a then (0 : ℤ) else f x) = 0 by
    intro x hx1 hx2
    have hxa : x = a := by
      by_contra hne
      exact hx2 (Finset.mem_erase.mpr ⟨hne, hx1⟩)
    simp [hxa])
  have h2 : ∑ x ∈ s.erase a, (if x = a then (0 : ℤ) else f x) = ∑ x ∈ s.erase a, f x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg (Finset.mem_erase.mp hx).1]
  exact h1.symm.trans h2

abbrev F1Stmt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (K : ℕ) : Prop :=
  ∀ {m : ℕ} (s : Finset (Fin N)) (k l : Fin N) (hk : k ∈ s) (hl : l ∈ s) (hkl : k ≠ l)
    (hm : Even s.card) (hle : s.card ≤ K)
    (rk ck : Fin m → Fin N) (hrk : StrictMono rk) (hck : StrictMono ck)
    (hrkr : Set.range rk = ↑(s.erase k)) (hckr : Set.range ck = ↑(s.erase l)),
    DSub A rk ck =
      (if k < l then (-1 : ℤ) else 1) * pfS A (s \ {k, l}) * pfS A s

abbrev F2Stmt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (K : ℕ) : Prop :=
  ∀ {m : ℕ} (s : Finset (Fin N)) (k l : Fin N) (hk : k ∈ s) (hl : l ∈ s) (hkl : k ≠ l)
    (hm : Odd s.card) (hle : s.card ≤ K)
    (rk ck : Fin m → Fin N) (hrk : StrictMono rk) (hck : StrictMono ck)
    (hrkr : Set.range rk = ↑(s.erase k)) (hckr : Set.range ck = ↑(s.erase l)),
    DSub A rk ck = pfS A (s.erase k) * pfS A (s.erase l)

abbrev H0Stmt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (K : ℕ) : Prop :=
  ∀ {m : ℕ} (s : Finset (Fin N)) (hs : s.card = m) (hm : Even m) (hle : s.card ≤ K)
    (g : Fin m → Fin N) (hg : StrictMono g) (hr : Set.range g = ↑s),
    DSub A g g = (pfS A s) ^ 2


lemma sdiff_pair_eq_erase2 {N : ℕ} (s : Finset (Fin N)) (k l : Fin N) :
    s \ {k, l} = (s.erase k).erase l := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
  tauto

lemma sdiff_pair_eq_erase2' {N : ℕ} (s : Finset (Fin N)) (k l : Fin N) :
    s \ {k, l} = (s.erase l).erase k := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
  tauto

lemma sum_fin_value_eq {N m : ℕ} (rEmb : Fin m → Fin N) (hr : StrictMono rEmb)
    (t : Finset (Fin N)) (hs : t.card = m) (hrange : Set.range rEmb = ↑t)
    (f : Fin m → ℤ) (F : Fin N → ℤ) (hfF : ∀ q : Fin m, f q = F (rEmb q)) :
    ∑ q : Fin m, f q = ∑ x ∈ t, F x := by
  calc ∑ q : Fin m, f q = ∑ q : Fin m, F (rEmb q) := Finset.sum_congr rfl (fun q _ => hfF q)
    _ = ∑ x ∈ t, F x := sum_fin_of_strictMono rEmb hr t hs hrange F

lemma sum_erase_eq_sum {N : ℕ} (s : Finset (Fin N)) (a : Fin N) (ha : a ∈ s)
    (f : Fin N → ℤ) (hfa : f a = 0) :
    ∑ x ∈ s, f x = ∑ x ∈ s.erase a, f x := by
  have hsub : s.erase a ⊆ s := Finset.erase_subset _ _
  have h := Finset.sum_subset hsub (show ∀ x ∈ s, x ∉ s.erase a → f x = 0 by
    intro x hx1 hx2
    have hxa : x = a := by
      by_contra hne
      exact hx2 (Finset.mem_erase.mpr ⟨hne, hx1⟩)
    rw [hxa]
    exact hfa)
  exact h.symm

lemma pfS_empty {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) : pfS A ∅ = 1 := by
  change pfaffian 0 _ = 1
  rw [pfaffian]

lemma pfS_pair_lt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A)
    {k l : Fin N} (hkl : k < l) : pfS A {k, l} = A k l := by
  have hs : ({k, l} : Finset (Fin N)).card = 2 := Finset.card_pair hkl.ne
  let g : Fin 2 → Fin N := fun i => if i = 0 then k else l
  have hg : StrictMono g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [g] at * <;> omega
  have hrange : Set.range g = ↑({k, l} : Finset (Fin N)) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a <;> simp [g]
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [g]⟩
      · exact ⟨1, by simp [g]⟩
  have hpf := pfS_of_strictMono A g hg {k, l} hs hrange
  have hA2 : IsAntisymmetric 2 (A.submatrix g g) := IsAntisymmetric.submatrix A hA g
  rw [← hpf, (pfaffian_two _ hA2).1]
  show A (if (0 : Fin 2) = 0 then k else l) (if (1 : Fin 2) = 0 then k else l) = A k l
  norm_num

lemma strictMono_fin2_pair {N : ℕ} (f : Fin 2 → Fin N) (hf : StrictMono f)
    (a b : Fin N) (hab : a < b) (h : Set.range f = ↑({a, b} : Finset (Fin N))) :
    f 0 = a ∧ f 1 = b := by
  have h0 : f 0 ∈ ({a, b} : Finset (Fin N)) := by
    have hm : f 0 ∈ Set.range f := ⟨0, rfl⟩
    rw [h] at hm
    exact hm
  have h1 : f 1 ∈ ({a, b} : Finset (Fin N)) := by
    have hm : f 1 ∈ Set.range f := ⟨1, rfl⟩
    rw [h] at hm
    exact hm
  have hlt : f 0 < f 1 := hf (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  simp only [Fin.lt_def, Fin.ext_iff] at hlt
  constructor <;> omega

lemma anti_neg_m {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A)
    (x y : Fin N) : A x y = -A y x := by
  linarith [hA.2 x y]

lemma H0_small0 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) {m : ℕ}
    (s : Finset (Fin N)) (hs : s.card = m) (hmz : s.card = 0) (g : Fin m → Fin N) :
    DSub A g g = (pfS A s) ^ 2 := by
  have hm0 : m = 0 := by omega
  cases hm0
  have hs0 : s = ∅ := Finset.card_eq_zero.mp hmz
  subst hs0
  rw [pfS_empty]
  have hdet : DSub A g g = 1 := by
    unfold DSub
    exact Matrix.det_fin_zero
  rw [hdet]
  norm_num

lemma H0_small2 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A) {m : ℕ}
    (s : Finset (Fin N)) (hs : s.card = m) (hm : Even m) (g : Fin m → Fin N)
    (hg : StrictMono g) (hr : Set.range g = ↑s) (hs2 : s.card = 2) :
    DSub A g g = (pfS A s) ^ 2 := by
  have hm2 : m = 2 := by omega
  cases hm2
  have hA2 : IsAntisymmetric 2 (A.submatrix g g) := IsAntisymmetric.submatrix A hA g
  have hpf : pfaffian 2 (A.submatrix g g) = pfS A s := pfS_of_strictMono A g hg s hs hr
  calc DSub A g g = (A.submatrix g g).det := rfl
    _ = Det.det 2 (A.submatrix g g) := (det_eq_mathlib 2 _).symm
    _ = (pfaffian 2 (A.submatrix g g)) ^ 2 := (pfaffian_two _ hA2).2
    _ = (pfS A s) ^ 2 := by rw [← hpf]

lemma F1_small2 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A) {m : ℕ}
    (s : Finset (Fin N)) (k l : Fin N) (hk : k ∈ s) (hl : l ∈ s) (hkl : k ≠ l)
    (rk ck : Fin m → Fin N) (hrk : StrictMono rk) (hck : StrictMono ck)
    (hrkr : Set.range rk = ↑(s.erase k)) (hckr : Set.range ck = ↑(s.erase l))
    (hs2 : s.card = 2) :
    DSub A rk ck =
      (if k < l then (-1 : ℤ) else 1) * pfS A (s \ {k, l}) * pfS A s := by
  have hcard_rk := card_of_strictMono_range rk hrk (s.erase k) hrkr
  rw [Finset.card_erase_of_mem hk, hs2] at hcard_rk
  have hm1 : m = 1 := by omega
  cases hm1
  have hsub : ({k, l} : Finset (Fin N)) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hs_eq : s = {k, l} := by
    have h := Finset.eq_of_subset_of_card_le hsub (by rw [hs2, Finset.card_pair hkl])
    exact h.symm
  have hsk : s.erase k = {l} := by
    rw [hs_eq]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2 with rfl | rfl
      · exact absurd rfl h1
      · rfl
    · rintro rfl
      exact ⟨Ne.symm hkl, Or.inr rfl⟩
  have hsl : s.erase l = {k} := by
    rw [hs_eq]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2 with rfl | rfl
      · rfl
      · exact absurd rfl h1
    · rintro rfl
      exact ⟨hkl, Or.inl rfl⟩
  have hrk0 : rk 0 = l := by
    have h : rk 0 ∈ Set.range rk := ⟨0, rfl⟩
    rw [hrkr, hsk] at h
    simpa using h
  have hck0 : ck 0 = k := by
    have h : ck 0 ∈ Set.range ck := ⟨0, rfl⟩
    rw [hckr, hsl] at h
    simpa using h
  have hsdiff : s \ {k, l} = ∅ := by
    rw [hs_eq]
    ext x
    simp
  have hdet : DSub A rk ck = A l k := by
    unfold DSub
    rw [Matrix.det_fin_one]
    change A (rk 0) (ck 0) = A l k
    rw [hrk0, hck0]
  rw [hdet, hsdiff, pfS_empty]
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hpfS : pfS A s = A k l := by
      rw [hs_eq]
      exact pfS_pair_lt A hA hlt
    rw [hpfS, if_pos hlt]
    linarith [hA.2 k l]
  · have hlk : l < k := hgt
    have hpfS : pfS A s = A l k := by
      have hsk' : s = {l, k} := by rw [hs_eq, Finset.pair_comm]
      rw [hsk']
      exact pfS_pair_lt A hA hlk
    rw [hpfS, if_neg (not_lt.mpr hgt.le)]
    ring

lemma F2_small3 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A) {m : ℕ}
    (s : Finset (Fin N)) (k l : Fin N) (hk : k ∈ s) (hl : l ∈ s) (hkl : k ≠ l)
    (rk ck : Fin m → Fin N) (hrk : StrictMono rk) (hck : StrictMono ck)
    (hrkr : Set.range rk = ↑(s.erase k)) (hckr : Set.range ck = ↑(s.erase l))
    (hs3 : s.card = 3) :
    DSub A rk ck = pfS A (s.erase k) * pfS A (s.erase l) := by
  have hcard_rk := card_of_strictMono_range rk hrk (s.erase k) hrkr
  rw [Finset.card_erase_of_mem hk, hs3] at hcard_rk
  have hm2 : m = 2 := by omega
  cases hm2
  have hl' : l ∈ s.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkl, hl⟩
  have hcard2 : ((s.erase k).erase l).card = 1 := by
    rw [Finset.card_erase_of_mem hl', Finset.card_erase_of_mem hk, hs3]
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard2
  have hr_mem : r ∈ (s.erase k).erase l := by rw [hr_eq]; simp
  have hrm := Finset.mem_erase.mp hr_mem
  have hrm2 := Finset.mem_erase.mp hrm.2
  have hrl_ne : r ≠ l := hrm.1
  have hrk_ne : r ≠ k := hrm2.1
  have hrs : r ∈ s := hrm2.2
  have hs_eq : s = {k, l, r} := by
    have hsub : ({k, l, r} : Finset (Fin N)) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hk
      · exact hl
      · exact hrs
    have hc3 : ({k, l, r} : Finset (Fin N)).card = 3 := by
      have hk1 : k ∉ ({l, r} : Finset (Fin N)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hkl, Ne.symm hrk_ne⟩
      have hl1 : l ∉ ({r} : Finset (Fin N)) := by
        simp only [Finset.mem_singleton]
        exact Ne.symm hrl_ne
      rw [Finset.card_insert_of_notMem hk1, Finset.card_insert_of_notMem hl1, Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hs3, hc3])).symm
  have hkl_ne : k ≠ l := hkl
  have hkl_ne' : l ≠ k := Ne.symm hkl
  have hkr_ne : k ≠ r := Ne.symm hrk_ne
  have hkr_ne' : r ≠ k := hrk_ne
  have hlr_ne : l ≠ r := Ne.symm hrl_ne
  have hlr_ne' : r ≠ l := hrl_ne
  have finish : ∀ (a1 b1 a2 b2 : Fin N), a1 < b1 → a2 < b2 →
      s.erase k = {a1, b1} → s.erase l = {a2, b2} →
      A a1 a2 * A b1 b2 - A a1 b2 * A b1 a2 = A a1 b1 * A a2 b2 →
      DSub A rk ck = pfS A (s.erase k) * pfS A (s.erase l) := by
    intro a1 b1 a2 b2 h1 h2 hek hel hpoly
    have hrkp : rk 0 = a1 ∧ rk 1 = b1 :=
      strictMono_fin2_pair rk hrk a1 b1 h1 (by rw [hrkr, hek])
    have hckp : ck 0 = a2 ∧ ck 1 = b2 :=
      strictMono_fin2_pair ck hck a2 b2 h2 (by rw [hckr, hel])
    have hpfk : pfS A (s.erase k) = A a1 b1 := by rw [hek]; exact pfS_pair_lt A hA h1
    have hpfl : pfS A (s.erase l) = A a2 b2 := by rw [hel]; exact pfS_pair_lt A hA h2
    have hD : DSub A rk ck = A a1 a2 * A b1 b2 - A a1 b2 * A b1 a2 := by
      unfold DSub
      rw [Matrix.det_fin_two]
      change A (rk 0) (ck 0) * A (rk 1) (ck 1) - A (rk 0) (ck 1) * A (rk 1) (ck 0) = _
      rw [hrkp.1, hrkp.2, hckp.1, hckp.2]
    rw [hD, hpfk, hpfl]
    exact hpoly
  by_cases ht_k_l_1 : k < l
  case pos =>
    by_cases ht_k_r_2 : k < r
    case pos =>
      by_cases ht_l_r_3 : l < r
      case pos =>
        refine finish l r k r ht_l_r_3 ht_k_r_2 ?_ ?_ ?_
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [anti_neg_m A hA l k, anti_neg_m A hA r k]; simp only [hA.1]; ring
      case neg =>
        have hf_l_r_3 : r < l := lt_of_le_of_ne (le_of_not_gt ht_l_r_3) hlr_ne.symm
        refine finish r l k r hf_l_r_3 ht_k_r_2 ?_ ?_ ?_
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [anti_neg_m A hA r k, anti_neg_m A hA l r, anti_neg_m A hA l k]; simp only [hA.1]; ring
    case neg =>
      have hf_k_r_2 : r < k := lt_of_le_of_ne (le_of_not_gt ht_k_r_2) hkr_ne.symm
      by_cases ht_l_r_4 : l < r
      case pos =>
        refine finish r l r k (lt_trans hf_k_r_2 ht_k_l_1) hf_k_r_2 ?_ ?_ ?_
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [anti_neg_m A hA l r]; simp only [hA.1]; ring
      case neg =>
        have hf_l_r_4 : r < l := lt_of_le_of_ne (le_of_not_gt ht_l_r_4) hlr_ne.symm
        refine finish r l r k hf_l_r_4 hf_k_r_2 ?_ ?_ ?_
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [anti_neg_m A hA l k, anti_neg_m A hA l r]; simp only [hA.1]; ring
  case neg =>
    have hf_k_l_1 : l < k := lt_of_le_of_ne (le_of_not_gt ht_k_l_1) hkl_ne.symm
    by_cases ht_k_r_5 : k < r
    case pos =>
      by_cases ht_l_r_6 : l < r
      case pos =>
        refine finish l r k r ht_l_r_6 ht_k_r_5 ?_ ?_ ?_
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [anti_neg_m A hA r k]; simp only [hA.1]; ring
      case neg =>
        have hf_l_r_6 : r < l := lt_of_le_of_ne (le_of_not_gt ht_l_r_6) hlr_ne.symm
        refine finish r l r k hf_l_r_6 (lt_trans hf_l_r_6 hf_k_l_1) ?_ ?_ ?_
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [anti_neg_m A hA l r]; simp only [hA.1]; ring
    case neg =>
      have hf_k_r_5 : r < k := lt_of_le_of_ne (le_of_not_gt ht_k_r_5) hkr_ne.symm
      by_cases ht_l_r_7 : l < r
      case pos =>
        refine finish l r r k ht_l_r_7 hf_k_r_5 ?_ ?_ ?_
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · simp only [hA.1]; ring
      case neg =>
        have hf_l_r_7 : r < l := lt_of_le_of_ne (le_of_not_gt ht_l_r_7) hlr_ne.symm
        refine finish r l r k hf_l_r_7 hf_k_r_5 ?_ ?_ ?_
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [hs_eq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, ne_eq]; omega
        · rw [anti_neg_m A hA l r]; simp only [hA.1]; ring

lemma neg_one_pow_mod2 {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two a, neg_one_pow_eq_pow_mod_two b, h]

lemma rho_posIn {N : ℕ} (s : Finset (Fin N)) {x y : Fin N} (hx : x ∈ s) (hy : y ∈ s) :
    ρ ((posIn s x : ℕ) : ℤ) ((posIn s y : ℕ) : ℤ) = if x < y then 0 else 1 := by
  have hiff : x < y ↔ posIn s x < posIn s y := posIn_lt_iff s hx hy
  unfold ρ
  by_cases h : x < y
  · rw [if_pos h, if_pos (by exact_mod_cast hiff.mp h)]
  · rw [if_neg h, if_neg (by exact_mod_cast (not_congr hiff).mp h)]

lemma sgn_pow {N : ℕ} {x y : Fin N} : (if x < y then (-1 : ℤ) else 1) =
    (-1 : ℤ) ^ (if x < y then 1 else 0) := by
  by_cases h : x < y <;> simp [h]

lemma DSub_congr_ranges {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℤ)
    {r1 c1 r2 c2 : Fin m → Fin N}
    (hr1 : StrictMono r1) (hc1 : StrictMono c1) (hr2 : StrictMono r2) (hc2 : StrictMono c2)
    (hr : Set.range r1 = Set.range r2) (hc : Set.range c1 = Set.range c2) :
    DSub A r1 c1 = DSub A r2 c2 := by
  rw [(StrictMono.range_inj hr1 hr2).mp hr, (StrictMono.range_inj hc1 hc2).mp hc]

set_option maxHeartbeats 1200000 in
lemma F1_step_at {N K : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A)
    (ihF2 : F2Stmt A K) (ihH0 : H0Stmt A K) {m : ℕ}
    (s : Finset (Fin N)) (k l : Fin N) (hk : k ∈ s) (hl : l ∈ s) (hkl : k ≠ l)
    (hm : Even s.card) (hsc : s.card = K + 1)
    (rk ck : Fin m → Fin N) (hrk : StrictMono rk) (hck : StrictMono ck)
    (hrkr : Set.range rk = ↑(s.erase k)) (hckr : Set.range ck = ↑(s.erase l)) :
    DSub A rk ck =
      (if k < l then (-1 : ℤ) else 1) * pfS A (s \ {k, l}) * pfS A s := by
  classical
  by_cases h2 : s.card = 2
  · exact F1_small2 A hA s k l hk hl hkl rk ck hrk hck hrkr hckr h2
  · have hsub : ({k, l} : Finset (Fin N)) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2le : 2 ≤ s.card := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hkl] at hc
      exact hc
    have hsc4 : 4 ≤ s.card := by
      obtain ⟨t, ht⟩ := hm
      omega
    have hn2 : 2 < s.card := by omega
    have hm_dom := card_of_strictMono_range rk hrk (s.erase k) hrkr
    rw [Finset.card_erase_of_mem hk] at hm_dom
    have hm_shape : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
    obtain ⟨m0, hm_eq⟩ := hm_shape
    cases hm_eq
    have hcard_rk : (s.erase k).card = m0 + 1 := card_of_strictMono_range rk hrk (s.erase k) hrkr
    have hcard_ck : (s.erase l).card = m0 + 1 := card_of_strictMono_range ck hck (s.erase l) hckr
    have hsc_m0 : s.card = (m0 + 1) + 1 := by
      have h := card_erase_of_mem hk
      omega
    have hl_sk : l ∈ s.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkl, hl⟩
    have hlrange : l ∈ Set.range rk := by rw [hrkr]; exact hl_sk
    obtain ⟨p, hp⟩ := hlrange
    have hlap := DSub_laplace_row A rk ck p
    have hpfS_sum : pfS A s = ∑ c ∈ s.erase l,
        (-1 : ℤ) ^ (posIn s l + posIn s c + ρ (posIn s l) (posIn s c) + 1) * A l c * pfS A (s \ {l, c}) :=
      (pfS_row_exp A hA s hn2 l hl).trans
        (sum_erase_ite s l hl (fun c => (-1 : ℤ) ^ (posIn s l + posIn s c + ρ (posIn s l) (posIn s c) + 1) * A l c * pfS A (s \ {l, c})))
    rw [hlap, hpfS_sum, Finset.mul_sum]
    apply sum_fin_value_eq ck hck (s.erase l) hcard_ck hckr
    intro q
    have hp_pos : (p : ℕ) = posIn (s.erase k) l := by
      have h := posIn_eq_of_strictMono rk hrk (s.erase k) hrkr p
      rw [hp] at h
      exact h.symm
    have hq_pos : (q : ℕ) = posIn (s.erase l) (ck q) :=
      (posIn_eq_of_strictMono ck hck (s.erase l) hckr q).symm
    have hck_mem : ck q ∈ s.erase l := by
      have hm2 : ck q ∈ Set.range ck := ⟨q, rfl⟩
      rw [hckr] at hm2
      exact hm2
    have hck_s : ck q ∈ s := (Finset.mem_erase.mp hck_mem).2
    have hcl_ne : ck q ≠ l := (Finset.mem_erase.mp hck_mem).1
    have hrm : StrictMono (fun a => rk (p.succAbove a)) := hrk.comp (Fin.strictMono_succAbove p)
    have hcm : StrictMono (fun b => ck (q.succAbove b)) := hck.comp (Fin.strictMono_succAbove q)
    have hrow_r : Set.range (fun a => rk (p.succAbove a)) = ↑((s.erase k).erase l) := by
      have h1 := range_comp_succAbove_erase rk hrk (s.erase k) hrkr p
      rw [hp] at h1
      exact h1
    have hcol_r : Set.range (fun b => ck (q.succAbove b)) = ↑((s.erase l).erase (ck q)) :=
      range_comp_succAbove_erase ck hck (s.erase l) hckr q
    have hEQ : (s.erase k).erase l = (s.erase l).erase k := by
      ext x; simp only [Finset.mem_erase]; tauto
    have hmod : ((p : ℕ) + (q : ℕ)) % 2 =
        ((if k < l then 1 else 0) + (posIn s l + posIn s (ck q) +
          ρ ((posIn s l : ℕ) : ℤ) ((posIn s (ck q) : ℕ) : ℤ) + 1)) % 2 := by
      have hpe1 := posIn_erase s hk (hxk := fun h => hkl h.symm)
      have hpe2 := posIn_erase s hl (hxk := hcl_ne)
      have hrho := rho_posIn s hl hck_s
      rw [hrho]
      split_ifs at hpe1 hpe2 ⊢ <;> simp only [Fin.lt_def] at * <;> omega
    have hpow_direct : (-1 : ℤ) ^ ((p : ℕ) + (q : ℕ)) =
        (if k < l then (-1 : ℤ) else 1) *
          (-1 : ℤ) ^ (posIn s l + posIn s (ck q) + ρ ((posIn s l : ℕ) : ℤ) ((posIn s (ck q) : ℕ) : ℤ) + 1) := by
      rw [sgn_pow, ← pow_add]
      exact neg_one_pow_mod2 hmod
    rw [hpow_direct, hp]
    by_cases hckk : ck q = k
    · rw [hckk]
      have hcol_r_k : Set.range (fun b => ck (q.succAbove b)) = ↑((s.erase l).erase k) := by
        rw [← hckk]
        exact hcol_r
      have hrange_eq : Set.range (fun a => rk (p.succAbove a)) = Set.range (fun b => ck (q.succAbove b)) := by
        rw [hrow_r, hcol_r_k, hEQ]
      have hmaps : (fun a => rk (p.succAbove a)) = (fun b => ck (q.succAbove b)) :=
        (StrictMono.range_inj hrm hcm).mp hrange_eq
      have hcard_t : (s \ {k, l}).card = m0 := by
        rw [card_sdiff_pair s hk hl hkl]
        omega
      have hrange_t : Set.range (fun a => rk (p.succAbove a)) = ↑(s \ {k, l}) := by
        rw [hrow_r, ← sdiff_pair_eq_erase2]
      have hm0_even : Even m0 := by
        rw [Nat.even_iff] at hm ⊢
        omega
      have hle_t : (s \ {k, l}).card ≤ K := by
        rw [card_sdiff_pair s hk hl hkl]
        omega
      have hH0 := ihH0 (s \ {k, l}) hcard_t hm0_even hle_t
        (fun a => rk (p.succAbove a)) hrm hrange_t
      have hDminor : DSub A (fun a => rk (p.succAbove a)) (fun b => ck (q.succAbove b)) =
          (pfS A (s \ {k, l})) ^ 2 := by
        rw [← hmaps]
        exact hH0
      rw [hDminor]
      have hsk_eq : (s \ {l, k}) = s \ {k, l} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hsk_eq]
      ring
    · have hck_ne : ck q ≠ k := fun h => hckk h
      have hkl_ih : k ≠ ck q := fun h => hck_ne h.symm
      have hk_sl : k ∈ s.erase l := Finset.mem_erase.mpr ⟨hkl, hk⟩
      have hm_odd_sl : Odd (s.erase l).card := by
        have hme := Nat.even_iff.mp hm
        rw [Nat.odd_iff]
        have h := card_erase_of_mem hl
        omega
      have hle_sl : (s.erase l).card ≤ K := by
        rw [card_erase_of_mem hl]
        omega
      have hrow_ih : Set.range (fun a => rk (p.succAbove a)) = ↑((s.erase l).erase k) := by
        rw [hrow_r, hEQ]
      have him := ihF2 (s.erase l) k (ck q) hk_sl hck_mem hkl_ih hm_odd_sl hle_sl
        (fun a => rk (p.succAbove a)) (fun b => ck (q.succAbove b)) hrm hcm hrow_ih hcol_r
      have hs1 : (s.erase l).erase k = s \ {k, l} := (sdiff_pair_eq_erase2' s k l).symm
      have hs2 : (s.erase l).erase (ck q) = s \ {l, ck q} := (sdiff_pair_eq_erase2 s l (ck q)).symm
      rw [hs1, hs2] at him
      rw [him]
      ring


lemma pfS_odd {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A)
    (t : Finset (Fin N)) (ht : Odd t.card) : pfS A t = 0 := by
  unfold pfS
  exact pfaffian_odd _ _ (pfS_isAnti A hA t) ht

lemma pow3_neg_one (a b : ℕ) : (-1 : ℤ) ^ a * (-1 : ℤ) ^ b * (-1 : ℤ) = (-1 : ℤ) ^ (a + b + 1) := by
  rw [pow_succ, pow_add]

lemma DSub_eq_zero_of_range_eq_odd {N m : ℕ} (A : Matrix (Fin N) (Fin N) ℤ)
    (hA : IsAntisymmetric N A) {rmap cmap : Fin m → Fin N}
    (hr : StrictMono rmap) (hc : StrictMono cmap)
    (hreq : Set.range rmap = Set.range cmap) (t : Finset (Fin N))
    (htr : Set.range rmap = ↑t) (ht_odd : Odd t.card) :
    DSub A rmap cmap = 0 := by
  have hmaps : rmap = cmap := (StrictMono.range_inj hr hc).mp hreq
  have htcard : t.card = m := card_of_strictMono_range rmap hr t htr
  have hm_odd : Odd m := by rw [← htcard]; exact ht_odd
  have hsub : IsAntisymmetric m (A.submatrix rmap rmap) := IsAntisymmetric.submatrix A hA rmap
  have hdet := det_antisymmetric_odd m (A.submatrix rmap rmap) hsub hm_odd
  unfold DSub
  rw [← hmaps]
  calc (A.submatrix rmap rmap).det = Det.det m (A.submatrix rmap rmap) := (det_eq_mathlib m _).symm
    _ = 0 := hdet

set_option maxHeartbeats 1200000 in
lemma F2_step_at {N K : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A)
    (ihF1 : F1Stmt A K) {m : ℕ}
    (s : Finset (Fin N)) (k l : Fin N) (hk : k ∈ s) (hl : l ∈ s) (hkl : k ≠ l)
    (hm : Odd s.card) (hsc : s.card = K + 1)
    (rk ck : Fin m → Fin N) (hrk : StrictMono rk) (hck : StrictMono ck)
    (hrkr : Set.range rk = ↑(s.erase k)) (hckr : Set.range ck = ↑(s.erase l)) :
    DSub A rk ck = pfS A (s.erase k) * pfS A (s.erase l) := by
  classical
  by_cases h3 : s.card = 3
  · exact F2_small3 A hA s k l hk hl hkl rk ck hrk hck hrkr hckr h3
  · have hsub : ({k, l} : Finset (Fin N)) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2le : 2 ≤ s.card := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hkl] at hc
      exact hc
    have hsc5 : 5 ≤ s.card := by
      obtain ⟨t, ht⟩ := hm
      omega
    have hm_dom := card_of_strictMono_range rk hrk (s.erase k) hrkr
    rw [Finset.card_erase_of_mem hk] at hm_dom
    have hm_shape : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
    obtain ⟨m0, hm_eq⟩ := hm_shape
    cases hm_eq
    have hcard_rk : (s.erase k).card = m0 + 1 := card_of_strictMono_range rk hrk (s.erase k) hrkr
    have hcard_ck : (s.erase l).card = m0 + 1 := card_of_strictMono_range ck hck (s.erase l) hckr
    have hk_sl : k ∈ s.erase l := Finset.mem_erase.mpr ⟨hkl, hk⟩
    have hl_sk : l ∈ s.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkl, hl⟩
    have hk_range : k ∈ Set.range ck := by rw [hckr]; exact hk_sl
    obtain ⟨q, hq⟩ := hk_range
    have hn_sl : 2 < (s.erase l).card := by
      rw [card_erase_of_mem hl]
      omega
    have hT_eq : (s.erase k).erase l = (s.erase l).erase k := by
      ext x; simp only [Finset.mem_erase]; tauto
    let F : Fin N → ℤ := fun r =>
      pfS A (s.erase k) * ((-1 : ℤ) ^ (posIn (s.erase l) k + posIn (s.erase l) r +
        ρ ((posIn (s.erase l) k : ℕ) : ℤ) ((posIn (s.erase l) r : ℕ) : ℤ) + 1) * A k r *
        pfS A ((s.erase l) \ {k, r}))
    have h_u_eq : (s.erase l) \ {k, l} = (s.erase l).erase k := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]; tauto
    have hu_card : ((s.erase l) \ {k, l}).card = s.card - 2 := by
      rw [h_u_eq]
      have h1 := card_erase_of_mem hl
      have h2 := card_erase_of_mem hk_sl
      omega
    have hu_odd : Odd (((s.erase l) \ {k, l}).card) := by
      have ho := Nat.odd_iff.mp hm
      rw [Nat.odd_iff, hu_card]
      omega
    have hzero : pfS A ((s.erase l) \ {k, l}) = 0 := pfS_odd A hA _ hu_odd
    have hF_l_zero : F l = 0 := by
      dsimp only [F]
      rw [hzero]
      ring
    have hpf_sl_sum : pfS A (s.erase l) = ∑ c ∈ (s.erase l).erase k,
        ((-1 : ℤ) ^ (posIn (s.erase l) k + posIn (s.erase l) c +
          ρ ((posIn (s.erase l) k : ℕ) : ℤ) ((posIn (s.erase l) c : ℕ) : ℤ) + 1) * A k c *
          pfS A ((s.erase l) \ {k, c})) := by
      have h1 := pfS_row_exp A hA (s.erase l) hn_sl k hk_sl
      have h2 := sum_erase_ite (s.erase l) k hk_sl
        (fun c => (-1 : ℤ) ^ (posIn (s.erase l) k + posIn (s.erase l) c +
          ρ ((posIn (s.erase l) k : ℕ) : ℤ) ((posIn (s.erase l) c : ℕ) : ℤ) + 1) * A k c *
          pfS A ((s.erase l) \ {k, c}))
      exact h1.trans h2
    have hlap := DSub_laplace_col A rk ck q
    rw [hlap]
    trans (∑ r ∈ s.erase k, F r)
    · apply sum_fin_value_eq rk hrk (s.erase k) hcard_rk hrkr
      intro rpos
      have hr_k_mem : rk rpos ∈ s.erase k := by
        have hm2 : rk rpos ∈ Set.range rk := ⟨rpos, rfl⟩
        rw [hrkr] at hm2
        exact hm2
      have hrow_r := range_comp_succAbove_erase rk hrk (s.erase k) hrkr rpos
      have hcol_r : Set.range (fun b => ck (q.succAbove b)) = ↑((s.erase l).erase (ck q)) :=
        range_comp_succAbove_erase ck hck (s.erase l) hckr q
      have hr_pos : (rpos : ℕ) = posIn (s.erase k) (rk rpos) :=
        (posIn_eq_of_strictMono rk hrk (s.erase k) hrkr rpos).symm
      have hq_pos : (q : ℕ) = posIn (s.erase l) k := by
        have h := posIn_eq_of_strictMono ck hck (s.erase l) hckr q
        rw [hq] at h
        exact h.symm
      by_cases hr_l : rk rpos = l
      · have hrow_r_l : Set.range (fun a => rk (rpos.succAbove a)) = ↑((s.erase k).erase l) := by
          rw [hrow_r, hr_l]
        have hcol_r_k : Set.range (fun b => ck (q.succAbove b)) = ↑((s.erase l).erase k) := by
          rw [hcol_r, hq]
        have hreq : Set.range (fun a => rk (rpos.succAbove a)) = Set.range (fun b => ck (q.succAbove b)) := by
          rw [hrow_r_l, hcol_r_k, hT_eq]
        have ht_card : ((s.erase k).erase l).card = s.card - 2 := by
          have h1 := card_erase_of_mem hk
          have h2 := card_erase_of_mem hl_sk
          omega
        have ht_odd : Odd (((s.erase k).erase l).card) := by
          have ho := Nat.odd_iff.mp hm
          rw [Nat.odd_iff, ht_card]
          omega
        have hDzero : DSub A (fun a => rk (rpos.succAbove a)) (fun b => ck (q.succAbove b)) = 0 :=
          DSub_eq_zero_of_range_eq_odd A hA (hrk.comp (Fin.strictMono_succAbove _))
            (hck.comp (Fin.strictMono_succAbove _)) hreq _ hrow_r_l ht_odd
        rw [hDzero, hr_l, hF_l_zero]
        ring
      · have hrm : StrictMono (fun a => rk (rpos.succAbove a)) := hrk.comp (Fin.strictMono_succAbove rpos)
        have hcm : StrictMono (fun b => ck (q.succAbove b)) := hck.comp (Fin.strictMono_succAbove q)
        have hcol_ih : Set.range (fun b => ck (q.succAbove b)) = ↑((s.erase k).erase l) := by
          rw [hcol_r, hq, ← hT_eq]
        have hm_even_sk : Even (s.erase k).card := by
          have ho := Nat.odd_iff.mp hm
          rw [Nat.even_iff]
          have h1 := card_erase_of_mem hk
          omega
        have hle_sk : (s.erase k).card ≤ K := by
          rw [card_erase_of_mem hk]
          omega
        have him := ihF1 (s.erase k) (rk rpos) l hr_k_mem hl_sk hr_l hm_even_sk hle_sk
          (fun a => rk (rpos.succAbove a)) (fun b => ck (q.succAbove b)) hrm hcm hrow_r hcol_ih
        have hs_mid : (s.erase k) \ {rk rpos, l} = (s.erase l) \ {k, rk rpos} := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]; tauto
        rw [hs_mid] at him
        rw [him, hr_pos, hq_pos, hq]
        dsimp only [F]
        rw [anti_neg_m A hA (rk rpos) k]
        have hr_s : rk rpos ∈ s := (Finset.mem_erase.mp hr_k_mem).2
        have hr_sl : rk rpos ∈ s.erase l := Finset.mem_erase.mpr ⟨hr_l, hr_s⟩
        have hpe1 := posIn_erase s hk (hxk := (Finset.mem_erase.mp hr_k_mem).1)
        have hpe2 := posIn_erase s hl (hxk := hr_l)
        have hpe3 := posIn_erase s hl (hxk := hkl)
        have hrho := rho_posIn (s.erase l) hk_sl hr_sl
        have hmod_total : (posIn (s.erase k) (rk rpos) + posIn (s.erase l) k +
            (if rk rpos < l then 1 else 0) + 1) % 2 =
            (posIn (s.erase l) k + posIn (s.erase l) (rk rpos) +
              ρ ((posIn (s.erase l) k : ℕ) : ℤ) ((posIn (s.erase l) (rk rpos) : ℕ) : ℤ) + 1) % 2 := by
          rw [hrho]
          split_ifs at hpe1 hpe2 hpe3 ⊢ <;> simp only [Fin.lt_def] at * <;> omega
        have hpow_total : (-1 : ℤ) ^ (posIn (s.erase k) (rk rpos) + posIn (s.erase l) k) *
            (if rk rpos < l then (-1 : ℤ) else 1) * (-1 : ℤ) =
            (-1 : ℤ) ^ (posIn (s.erase l) k + posIn (s.erase l) (rk rpos) +
              ρ ((posIn (s.erase l) k : ℕ) : ℤ) ((posIn (s.erase l) (rk rpos) : ℕ) : ℤ) + 1) := by
          rw [sgn_pow, pow3_neg_one]
          exact neg_one_pow_mod2 hmod_total
        linear_combination (A k (rk rpos) * pfS A ((s.erase l) \ {k, rk rpos}) * pfS A (s.erase k)) * hpow_total
    · rw [sum_erase_eq_sum (s.erase k) l hl_sk F hF_l_zero, hT_eq, hpf_sl_sum, Finset.mul_sum]


set_option maxHeartbeats 1200000 in
lemma H0_step_at {N K : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A)
    (hF1 : F1Stmt A (K + 1)) {m : ℕ}
    (s : Finset (Fin N)) (hs : s.card = m) (hm : Even m) (hsc : s.card = K + 1)
    (g : Fin m → Fin N) (hg : StrictMono g) (hr : Set.range g = ↑s) :
    DSub A g g = (pfS A s) ^ 2 := by
  classical
  by_cases h0 : s.card = 0
  · exact H0_small0 A s hs h0 g
  · by_cases h2 : s.card = 2
    · have hm2 : m = 2 := by omega
      subst hm2
      exact H0_small2 A hA s hs hm g hg hr h2
    · have hn2 : 2 < s.card := by
        obtain ⟨t, ht⟩ := hm
        omega
      obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
      have hg_mem : ∀ q : Fin (d + 1), g q ∈ s := by
        intro q
        have hmem : g q ∈ Set.range g := ⟨q, rfl⟩
        rw [hr] at hmem
        exact hmem
      have hk : g 0 ∈ s := hg_mem 0
      have hposk : posIn s (g 0) = 0 := by
        have h := posIn_eq_of_strictMono g hg s hr (0 : Fin (d + 1))
        simpa using h
      have hterm : ∀ q : Fin (d + 1),
          (-1 : ℤ) ^ (((0 : Fin (d + 1)) : ℕ) + (q : ℕ)) * A (g 0) (g q) *
            DSub A (fun a => g ((0 : Fin (d + 1)).succAbove a)) (fun b => g (q.succAbove b)) =
          (if g q = g 0 then (0 : ℤ)
            else (-1 : ℤ) ^ (posIn s (g 0) + posIn s (g q) +
              ρ (posIn s (g 0)) (posIn s (g q)) + 1) * A (g 0) (g q) *
                pfS A (s \ {g 0, g q})) * pfS A s := by
        intro q
        by_cases hq : q = 0
        · subst hq
          simp [hA.1 (g 0)]
        · have hgq_ne : g q ≠ g 0 := fun heq => hq (hg.injective heq)
          rw [if_neg hgq_ne]
          have hrange_r : Set.range (fun a => g ((0 : Fin (d + 1)).succAbove a)) =
              ↑((s.erase (g 0)) : Finset (Fin N)) :=
            range_comp_succAbove g hg s hr 0
          have hrange_c : Set.range (fun b => g (q.succAbove b)) =
              ↑((s.erase (g q)) : Finset (Fin N)) :=
            range_comp_succAbove g hg s hr q
          have hf1 := hF1 s (g 0) (g q) hk (hg_mem q) hgq_ne.symm
            (by rw [hs]; exact hm) hsc.le
            (fun a => g ((0 : Fin (d + 1)).succAbove a)) (fun b => g (q.succAbove b))
            (hg.comp (Fin.strictMono_succAbove _)) (hg.comp (Fin.strictMono_succAbove _))
            hrange_r hrange_c
          rw [hf1]
          have hposq : posIn s (g q) = (q : ℕ) :=
            posIn_eq_of_strictMono g hg s hr q
          have hrho := rho_posIn s hk (hg_mem q)
          have hPow : (-1 : ℤ) ^ (q : ℕ) * (if g 0 < g q then (-1 : ℤ) else 1) =
              (-1 : ℤ) ^ (posIn s (g 0) + posIn s (g q) + ρ (posIn s (g 0)) (posIn s (g q)) + 1) := by
            rw [sgn_pow, ← pow_add]
            apply neg_one_pow_mod2
            rw [hposk, hposq] at hrho ⊢
            rw [hrho]
            split_ifs <;> omega
          calc (-1 : ℤ) ^ (((0 : Fin (d + 1)) : ℕ) + (q : ℕ)) * A (g 0) (g q) *
                ((if g 0 < g q then (-1 : ℤ) else 1) * pfS A (s \ {g 0, g q}) * pfS A s)
              = ((-1 : ℤ) ^ (q : ℕ) * (if g 0 < g q then (-1 : ℤ) else 1)) *
                (A (g 0) (g q) * pfS A (s \ {g 0, g q}) * pfS A s) := by
                rw [show ((0 : Fin (d + 1)) : ℕ) = 0 from rfl, zero_add]
                ring
            _ = (-1 : ℤ) ^ (posIn s (g 0) + posIn s (g q) +
                  ρ (posIn s (g 0)) (posIn s (g q)) + 1) *
                (A (g 0) (g q) * pfS A (s \ {g 0, g q}) * pfS A s) := by rw [hPow]
            _ = (-1 : ℤ) ^ (posIn s (g 0) + posIn s (g q) +
                  ρ (posIn s (g 0)) (posIn s (g q)) + 1) * A (g 0) (g q) *
                pfS A (s \ {g 0, g q}) * pfS A s := by ring
      calc DSub A g g = ∑ q : Fin (d + 1),
            (-1 : ℤ) ^ (((0 : Fin (d + 1)) : ℕ) + (q : ℕ)) * A (g 0) (g q) *
              DSub A (fun a => g ((0 : Fin (d + 1)).succAbove a)) (fun b => g (q.succAbove b)) :=
            DSub_laplace_row A g g 0
        _ = ∑ x ∈ s, (if x = g 0 then (0 : ℤ)
            else (-1 : ℤ) ^ (posIn s (g 0) + posIn s x +
              ρ (posIn s (g 0)) (posIn s x) + 1) * A (g 0) x *
                pfS A (s \ {g 0, x})) * pfS A s :=
            sum_fin_value_eq g hg s hs hr _ _ hterm
        _ = (∑ x ∈ s, if x = g 0 then (0 : ℤ)
            else (-1 : ℤ) ^ (posIn s (g 0) + posIn s x +
              ρ (posIn s (g 0)) (posIn s x) + 1) * A (g 0) x *
                pfS A (s \ {g 0, x})) * pfS A s := by
            rw [Finset.sum_mul]
        _ = pfS A s * pfS A s :=
            congrArg (fun z => z * pfS A s) (pfS_row_exp A hA s hn2 (g 0) hk).symm
        _ = (pfS A s) ^ 2 := (pow_two _).symm

theorem master (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ) (hA : IsAntisymmetric N A) (K : ℕ) :
    F1Stmt A K ∧ F2Stmt A K ∧ H0Stmt A K := by
  induction K with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro m s k l hk hl hkl hm hle rk ck hrk hck hrkr hckr
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hs0
      simp at hk
    · intro m s k l hk hl hkl hm hle rk ck hrk hck hrkr hckr
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hs0
      simp at hk
    · intro m s hs hm hle g hg hr
      have hm0 : m = 0 := by omega
      cases hm0
      exact H0_small0 A s hs (by omega) g
  | succ K ih =>
    obtain ⟨ihF1, ihF2, ihH0⟩ := ih
    have hF1_new : F1Stmt A (K + 1) := by
      intro m s k l hk hl hkl hm hle rk ck hrk hck hrkr hckr
      by_cases hle' : s.card ≤ K
      · exact ihF1 s k l hk hl hkl hm hle' rk ck hrk hck hrkr hckr
      · have hsc : s.card = K + 1 := by omega
        exact F1_step_at A hA ihF2 ihH0 s k l hk hl hkl hm hsc rk ck hrk hck hrkr hckr
    have hF2_new : F2Stmt A (K + 1) := by
      intro m s k l hk hl hkl hm hle rk ck hrk hck hrkr hckr
      by_cases hle' : s.card ≤ K
      · exact ihF2 s k l hk hl hkl hm hle' rk ck hrk hck hrkr hckr
      · have hsc : s.card = K + 1 := by omega
        exact F2_step_at A hA ihF1 s k l hk hl hkl hm hsc rk ck hrk hck hrkr hckr
    have hH0_new : H0Stmt A (K + 1) := by
      intro m s hs hm hle g hg hr
      by_cases hle' : s.card ≤ K
      · exact ihH0 s hs hm hle' g hg hr
      · have hsc : s.card = K + 1 := by omega
        exact H0_step_at A hA hF1_new s hs hm hsc g hg hr
    exact ⟨hF1_new, hF2_new, hH0_new⟩


open Det Matrix Finset

lemma range_succAbove_s {N : ℕ} (i : Fin (N + 1)) :
    Set.range (Fin.succAbove i) = {x : Fin (N + 1) | x ≠ i} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩; exact Fin.succAbove_ne i a
  · intro hx
    have hx' : x ≠ i := hx
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hx'
    exact ⟨a, ha⟩

lemma range_finCongr_comp_s {a b c : ℕ} (e : Fin a ≃ Fin b) (f : Fin b → Fin c) :
    Set.range (fun x => f (e x)) = Set.range f := by
  ext y
  constructor
  · rintro ⟨x, hx⟩; exact ⟨e x, hx⟩
  · rintro ⟨z, hz⟩; exact ⟨e.symm z, by simpa using hz⟩

lemma minor_det_eq_DSub {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℤ) (i l : Fin N)
    (rk ck : Fin (N - 1) → Fin N) (hrk : StrictMono rk) (hck : StrictMono ck)
    (hrkr : Set.range rk = ↑({i}ᶜ : Finset (Fin N)))
    (hckr : Set.range ck = ↑({l}ᶜ : Finset (Fin N))) :
    det (N - 1) (minor A i l) = DSub A rk ck := by
  match N, i, l, rk, ck, hN with
  | n + 1, i, l, rk, ck, _ =>
    have hm : minor A i l = A.submatrix i.succAbove l.succAbove := rfl
    have hr1 : Set.range (Fin.succAbove i) = ↑({i}ᶜ : Finset (Fin (n + 1))) := by
      rw [range_succAbove_s]
      ext x
      simp
    have hc1 : Set.range (Fin.succAbove l) = ↑({l}ᶜ : Finset (Fin (n + 1))) := by
      rw [range_succAbove_s]
      ext x
      simp
    have h1 : DSub A i.succAbove l.succAbove = DSub A rk ck :=
      DSub_congr_ranges A (Fin.strictMono_succAbove i) (Fin.strictMono_succAbove l) hrk hck
        (by rw [hr1, hrkr]) (by rw [hc1, hckr])
    have hdetm : det (n + 1 - 1) (minor A i l) = (minor A i l).det := det_eq_mathlib _ _
    rw [hdetm, hm]
    exact h1

lemma pf_deleteIJ_eq_pfS {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (i j : Fin N) (hij : i ≠ j)
    (t : Finset (Fin N)) (ht : t.card = N - 2)
    (hrange : (t : Set (Fin N)) = {x : Fin N | x ≠ i ∧ x ≠ j}) :
    pfaffian (N - 2) (deleteIJ A i j hij) = pfS A t := by
  have hg : StrictMono ⇑(t.orderEmbOfFin ht) := (t.orderEmbOfFin ht).strictMono
  have hr : Set.range ⇑(t.orderEmbOfFin ht) = (t : Set (Fin N)) := by
    exact Finset.range_orderEmbOfFin t ht
  have hrg : Set.range ⇑(t.orderEmbOfFin ht) = {x : Fin N | x ≠ i ∧ x ≠ j} := by
    rw [hr, hrange]
  rw [deleteIJ_eq_of_strictMono' A i j hij _ hg hrg]
  exact pfS_of_strictMono A _ hg t ht hr

lemma pfaff_eq_pfS_univ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) :
    pfaffian N A = pfS A Finset.univ := by
  have hg : StrictMono (id : Fin N → Fin N) := strictMono_id
  have hr : Set.range (id : Fin N → Fin N) = ↑(Finset.univ : Finset (Fin N)) := by
    simp [Set.range_id]
  have h := pfS_of_strictMono A (id : Fin N → Fin N) hg Finset.univ
    (by simp) hr
  have hmat : A.submatrix (id : Fin N → Fin N) (id : Fin N → Fin N) = A := by
    ext a b; rfl
  rw [hmat] at h
  exact h

lemma C1_from_F2_H0 {m : ℕ} (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hF2 : F2Stmt A (m + m)) (hH0 : H0Stmt A (m + m))
    (i k l : Fin (m + m)) (hik : i ≠ k) (hil : i ≠ l) :
    det (m + m - 2) (del2RC A i k l hik hil) =
      pfaffian (m + m - 2) (deleteIJ A i k hik) *
        pfaffian (m + m - 2) (deleteIJ A i l hil) := by
  classical
  have hm1 : 1 ≤ m := by have := i.isLt; omega
  have hcard_r : ({i, k}ᶜ : Finset (Fin (m + m))).card = m + m - 2 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hik]
  have hcard_l : ({i, l}ᶜ : Finset (Fin (m + m))).card = m + m - 2 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hil]
  have h0r : ({i, k}ᶜ : Finset (Fin (m + m))).card =
      m + m - ({i, k} : Finset (Fin (m + m))).card := by
    rw [Finset.card_compl]
    simp
  have h0l : ({i, l}ᶜ : Finset (Fin (m + m))).card =
      m + m - ({i, l} : Finset (Fin (m + m))).card := by
    rw [Finset.card_compl]
    simp
  have hfin_r : m + m - 2 = m + m - ({i, k} : Finset (Fin (m + m))).card := by
    rw [Finset.card_pair hik]
  have hfin_l : m + m - 2 = m + m - ({i, l} : Finset (Fin (m + m))).card := by
    rw [Finset.card_pair hil]
  let rDel : Fin (m + m - 2) → Fin (m + m) := fun a =>
    (({i, k}ᶜ : Finset (Fin (m + m))).orderEmbOfFin h0r) ((finCongr hfin_r) a)
  let cDel : Fin (m + m - 2) → Fin (m + m) := fun a =>
    (({i, l}ᶜ : Finset (Fin (m + m))).orderEmbOfFin h0l) ((finCongr hfin_l) a)
  have hmat0 : del2RC A i k l hik hil = A.submatrix rDel cDel := by
    ext a b
    simp only [del2RC, submatrixDel, Matrix.submatrix_apply, rDel, cDel]
  have hrDel_s : StrictMono rDel := by
    intro a b hab
    apply (Finset.orderEmbOfFin _ h0r).strictMono
    exact hab
  have hcDel_s : StrictMono cDel := by
    intro a b hab
    apply (Finset.orderEmbOfFin _ h0l).strictMono
    exact hab
  have hrDel_range : Set.range rDel = ↑({i, k}ᶜ : Finset (Fin (m + m))) := by
    have h1 : Set.range rDel =
        Set.range (⇑(({i, k}ᶜ : Finset (Fin (m + m))).orderEmbOfFin h0r)) :=
      range_finCongr_comp_s _ _
    rw [h1, Finset.range_orderEmbOfFin]
  have hcDel_range : Set.range cDel = ↑({i, l}ᶜ : Finset (Fin (m + m))) := by
    have h1 : Set.range cDel =
        Set.range (⇑(({i, l}ᶜ : Finset (Fin (m + m))).orderEmbOfFin h0l)) :=
      range_finCongr_comp_s _ _
    rw [h1, Finset.range_orderEmbOfFin]
  let r0 : Fin (m + m - 2) → Fin (m + m) := ⇑(({i, k}ᶜ : Finset (Fin (m + m))).orderEmbOfFin hcard_r)
  let c0 : Fin (m + m - 2) → Fin (m + m) := ⇑(({i, l}ᶜ : Finset (Fin (m + m))).orderEmbOfFin hcard_l)
  have hr0_s : StrictMono r0 := (Finset.orderEmbOfFin _ hcard_r).strictMono
  have hc0_s : StrictMono c0 := (Finset.orderEmbOfFin _ hcard_l).strictMono
  have hr0_range : Set.range r0 = ↑({i, k}ᶜ : Finset (Fin (m + m))) := by
    exact Finset.range_orderEmbOfFin _ hcard_r
  have hc0_range : Set.range c0 = ↑({i, l}ᶜ : Finset (Fin (m + m))) := by
    exact Finset.range_orderEmbOfFin _ hcard_l
  have hmat_det : (del2RC A i k l hik hil).det = DSub A r0 c0 := by
    have h1 : DSub A rDel cDel = DSub A r0 c0 :=
      DSub_congr_ranges A hrDel_s hcDel_s hr0_s hc0_s
        (by rw [hrDel_range, hr0_range]) (by rw [hcDel_range, hc0_range])
    unfold DSub at h1 ⊢
    rw [hmat0]
    exact h1
  have hdet_eq : det (m + m - 2) (del2RC A i k l hik hil) = DSub A r0 c0 :=
    (det_eq_mathlib _ _).trans hmat_det
  have hfk : (({i}ᶜ : Finset (Fin (m + m))).erase k) = {i, k}ᶜ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hfl : (({i}ᶜ : Finset (Fin (m + m))).erase l) = {i, l}ᶜ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hsrk : Set.range r0 = ↑(({i}ᶜ : Finset (Fin (m + m))).erase k) := by rw [hfk]; exact hr0_range
  have hscl : Set.range c0 = ↑(({i}ᶜ : Finset (Fin (m + m))).erase l) := by rw [hfl]; exact hc0_range
  have hsk_card : (({i}ᶜ : Finset (Fin (m + m))).erase k).card = m + m - 2 := by
    rw [hfk]; exact hcard_r
  have hsl_card : (({i}ᶜ : Finset (Fin (m + m))).erase l).card = m + m - 2 := by
    rw [hfl]; exact hcard_l
  have hsk_set : ((({i}ᶜ : Finset (Fin (m + m))).erase k : Finset (Fin (m + m))) :
      Set (Fin (m + m))) = {x : Fin (m + m) | x ≠ i ∧ x ≠ k} := by
    rw [hfk]
    ext x
    simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_setOf_eq]
    tauto
  have hsl_set : ((({i}ᶜ : Finset (Fin (m + m))).erase l : Finset (Fin (m + m))) :
      Set (Fin (m + m))) = {x : Fin (m + m) | x ≠ i ∧ x ≠ l} := by
    rw [hfl]
    ext x
    simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_setOf_eq]
    tauto
  have hpfk := (pf_deleteIJ_eq_pfS A i k hik _ hsk_card hsk_set).symm
  have hpfl := (pf_deleteIJ_eq_pfS A i l hil _ hsl_card hsl_set).symm
  by_cases hkl : k = l
  · subst l
    have hD := hH0 (({i}ᶜ : Finset (Fin (m + m))).erase k) hsk_card
      (by exact ⟨m - 1, by omega⟩) (by omega : (({i}ᶜ : Finset (Fin (m + m))).erase k).card ≤ m + m)
      r0 hr0_s hsrk
    have hc0_eq : c0 = r0 :=
      (StrictMono.range_inj hc0_s hr0_s).mp (hc0_range.trans hr0_range.symm)
    have hD2 : DSub A r0 c0 = (pfS A (({i}ᶜ : Finset (Fin (m + m))).erase k)) ^ 2 := by
      rw [hc0_eq]; exact hD
    rw [hdet_eq, hD2, hpfk, pow_two]
  · have hm_odd : Odd (({i}ᶜ : Finset (Fin (m + m))).card) := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      exact ⟨m - 1, by omega⟩
    have hk_s : k ∈ ({i}ᶜ : Finset (Fin (m + m))) := by
      simp only [Finset.mem_compl, Finset.mem_singleton]
      exact Ne.symm hik
    have hl_s : l ∈ ({i}ᶜ : Finset (Fin (m + m))) := by
      simp only [Finset.mem_compl, Finset.mem_singleton]
      exact Ne.symm hil
    have hF2res := hF2 ({i}ᶜ : Finset (Fin (m + m))) k l hk_s hl_s hkl hm_odd
      (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; omega)
      r0 c0 hr0_s hc0_s hsrk hscl
    rw [hdet_eq, hF2res, hpfk, hpfl]

lemma C2_from_F1 {m : ℕ} (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hF1 : F1Stmt A (m + m))
    (i l : Fin (m + m)) (hil : i ≠ l) :
    det (m + m - 1) (minor A i l) =
      (-1 : ℤ) ^ ρ (l : ℕ) (i : ℕ) * pfaffian (m + m - 2) (deleteIJ A i l hil) *
        pfaffian (m + m) A := by
  classical
  have hcard_ri : ({i}ᶜ : Finset (Fin (m + m))).card = m + m - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  have hcard_rl : ({l}ᶜ : Finset (Fin (m + m))).card = m + m - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  let r0 : Fin (m + m - 1) → Fin (m + m) := ⇑(({i}ᶜ : Finset (Fin (m + m))).orderEmbOfFin hcard_ri)
  let c0 : Fin (m + m - 1) → Fin (m + m) := ⇑(({l}ᶜ : Finset (Fin (m + m))).orderEmbOfFin hcard_rl)
  have hr0_s : StrictMono r0 := (Finset.orderEmbOfFin _ hcard_ri).strictMono
  have hc0_s : StrictMono c0 := (Finset.orderEmbOfFin _ hcard_rl).strictMono
  have hr0_range : Set.range r0 = ↑({i}ᶜ : Finset (Fin (m + m))) := by
    exact Finset.range_orderEmbOfFin _ hcard_ri
  have hc0_range : Set.range c0 = ↑({l}ᶜ : Finset (Fin (m + m))) := by
    exact Finset.range_orderEmbOfFin _ hcard_rl
  have hdet := minor_det_eq_DSub (by have := i.isLt; omega) A i l r0 c0 hr0_s hc0_s hr0_range hc0_range
  have huniv_i : (Finset.univ.erase i : Finset (Fin (m + m))) = {i}ᶜ := by
    ext x
    simp
  have huniv_l : (Finset.univ.erase l : Finset (Fin (m + m))) = {l}ᶜ := by
    ext x
    simp
  have hsrk : Set.range r0 = ↑((Finset.univ : Finset (Fin (m + m))).erase i) := by
    rw [huniv_i]; exact hr0_range
  have hscl : Set.range c0 = ↑((Finset.univ : Finset (Fin (m + m))).erase l) := by
    rw [huniv_l]; exact hc0_range
  have hm_even : Even ((Finset.univ : Finset (Fin (m + m))).card) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact ⟨m, by omega⟩
  have hF1res := hF1 (Finset.univ : Finset (Fin (m + m))) i l (Finset.mem_univ i) (Finset.mem_univ l)
    hil hm_even (by rw [Finset.card_univ, Fintype.card_fin]) r0 c0 hr0_s hc0_s hsrk hscl
  have huniv_sub : (Finset.univ \ {i, l} : Finset (Fin (m + m))) = {i, l}ᶜ := by
    ext x
    simp
  have hsub_card : ((Finset.univ : Finset (Fin (m + m))) \ {i, l}).card = m + m - 2 := by
    rw [huniv_sub, Finset.card_compl, Fintype.card_fin, Finset.card_pair hil]
  have hsub_set : (((Finset.univ : Finset (Fin (m + m))) \ {i, l} : Finset (Fin (m + m))) :
      Set (Fin (m + m))) = {x : Fin (m + m) | x ≠ i ∧ x ≠ l} := by
    rw [huniv_sub]
    ext x
    simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_setOf_eq]
    tauto
  have hpf_sub : pfaffian (m + m - 2) (deleteIJ A i l hil) =
      pfS A ((Finset.univ : Finset (Fin (m + m))) \ {i, l}) :=
    pf_deleteIJ_eq_pfS A i l hil _ hsub_card hsub_set
  have hpf_univ : pfS A (Finset.univ : Finset (Fin (m + m))) = pfaffian (m + m) A :=
    (pfaff_eq_pfS_univ A).symm
  have hsgn : (if i < l then (-1 : ℤ) else 1) = (-1 : ℤ) ^ ρ (l : ℕ) (i : ℕ) := by
    unfold ρ
    by_cases h : i < l
    · have h' : (i : ℕ) < (l : ℕ) := h
      have hlz : ¬ ((l : ℕ) : ℤ) < ((i : ℕ) : ℤ) := by omega
      rw [if_pos h, if_neg hlz]
      norm_num
    · have hne : (i : ℕ) ≠ (l : ℕ) := fun hc => hil (Fin.ext hc)
      have hl : (l : ℕ) < (i : ℕ) := by omega
      have hlz : ((l : ℕ) : ℤ) < ((i : ℕ) : ℤ) := by omega
      rw [if_neg h, if_pos hlz]
      norm_num
  rw [hdet, hF1res, ← hpf_sub, hpf_univ, hsgn]

private lemma i12_succAbove_val_solo {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  rw [Fin.succAbove]
  by_cases h : (i : ℕ) < (p : ℕ)
  · rw [if_pos (Fin.lt_def.mpr h), if_pos h]; rfl
  · rw [if_neg (fun hh => h (Fin.lt_def.mp hh)), if_neg h]
    simp only [Fin.val_succ]

private lemma i12_delEmbI_range_solo {m : ℕ} (i j : Fin (m + 2)) (hij : i ≠ j) :
    Set.range (Det.Det.Pfsign.delEmbI i j) = {x : Fin (m + 2) | x ≠ i ∧ x ≠ j} := by
  have e1 : ∀ a : Fin m, Det.Det.Pfsign.delEmbI i j a =
      Fin.succAbove i (Fin.succAbove
        (⟨if (j:ℕ) < (i:ℕ) then (j:ℕ) else (j:ℕ) - 1, by have := j.isLt; split_ifs <;> omega⟩ : Fin (m+1)) a) :=
    fun a => rfl
  have hi := i.isLt
  have hj := j.isLt
  have hsub : Set.range (Det.Det.Pfsign.delEmbI i j) ⊆ {x : Fin (m + 2) | x ≠ i ∧ x ≠ j} := by
    rintro _ ⟨a, rfl⟩
    have ha := a.isLt
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      have hv : (Det.Det.Pfsign.delEmbI i j a : ℕ) = (i : ℕ) := congrArg Fin.val h
      rw [e1] at hv
      simp only [i12_succAbove_val_solo] at hv
      split_ifs at hv <;> omega
    · intro h
      have hv : (Det.Det.Pfsign.delEmbI i j a : ℕ) = (j : ℕ) := congrArg Fin.val h
      rw [e1] at hv
      simp only [i12_succAbove_val_solo] at hv
      split_ifs at hv <;> omega
  apply Set.eq_of_subset_of_ncard_le hsub
  show Set.ncard {x : Fin (m + 2) | x ≠ i ∧ x ≠ j} ≤ Set.ncard (Set.range (Det.Det.Pfsign.delEmbI i j))
  rw [show Set.ncard (Set.range (Det.Det.Pfsign.delEmbI i j)) =
    Nat.card {x : Fin (m+2) // x ∈ Set.range (Det.Det.Pfsign.delEmbI i j)} from rfl]
  rw [Nat.card_range_of_injective (Det.Det.Pfsign.delEmbI_strictMono i j).injective]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcard : Set.ncard {x : Fin (m + 2) | x ≠ i ∧ x ≠ j} =
      (Finset.univ \ {i, j} : Finset (Fin (m + 2))).card := by
    rw [← Set.ncard_coe_Finset]
    congr 1
    ext x
    simp [and_comm]
  rw [hcard, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hp : ({i, j} : Finset (Fin (m + 2))).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton]
  rw [hp]

lemma i12_deleteIJ_comm_solo {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) (hij : i ≠ j) :
    deleteIJ A i j hij = deleteIJ A j i hij.symm := by
  match n with
  | 0 => exact i.elim0
  | 1 =>
    exfalso
    apply hij
    exact Fin.ext (by have := i.isLt; omega)
  | k + 2 =>
    rw [Det.Det.Pfsign.deleteIJ_eq_submatrix_gen A i j hij,
      Det.Det.Pfsign.deleteIJ_eq_submatrix_gen A j i hij.symm]
    have hidx : Det.Det.Pfsign.delEmbI i j = Det.Det.Pfsign.delEmbI j i := by
      apply (StrictMono.range_inj (Det.Det.Pfsign.delEmbI_strictMono i j)
        (Det.Det.Pfsign.delEmbI_strictMono j i)).mp
      rw [i12_delEmbI_range_solo i j hij, i12_delEmbI_range_solo j i hij.symm]
      ext x
      simp only [Set.mem_setOf_eq]
      tauto
    rw [hidx]

/-- Part 3 (adjugate formula), derived from Part 2 (C2) alone. -/
lemma i12_adj3_of_C2
    (C2 : ∀ (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
      (hA : IsAntisymmetric (m + m) A) (i l : Fin (m + m)) (hil : i ≠ l),
      det (m + m - 1) (minor A i l) =
        (-1 : ℤ) ^ ρ (l : ℕ) (i : ℕ) * pfaffian (m + m - 2) (deleteIJ A i l hil) *
          pfaffian (m + m) A)
    (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : IsAntisymmetric (m + m) A) (i j : Fin (m + m)) (hij : i ≠ j) :
    adjugate (m + m) A i j =
      (-1 : ℤ) ^ ρ (i : ℕ) (j : ℕ) * (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) *
        pfaffian (m + m - 2) (deleteIJ A i j hij) * pfaffian (m + m) A := by
  have hji : j ≠ i := Ne.symm hij
  rw [adjugate_entry, C2 m A hA j i hji,
    i12_deleteIJ_comm_solo A j i hji]
  rw [Nat.add_comm (j : ℕ) (i : ℕ)]
  ring

/-- Full assembly of item 12 from Part 1 (C1) and Part 2 (C2). -/
theorem i12_det_minor_eq_pfaffian_assembled
    (C1 : ∀ (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
      (hA : IsAntisymmetric (m + m) A) (i k l : Fin (m + m)) (hik : i ≠ k) (hil : i ≠ l),
      det (m + m - 2) (del2RC A i k l hik hil) =
        pfaffian (m + m - 2) (deleteIJ A i k hik) *
          pfaffian (m + m - 2) (deleteIJ A i l hil))
    (C2 : ∀ (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
      (hA : IsAntisymmetric (m + m) A) (i l : Fin (m + m)) (hil : i ≠ l),
      det (m + m - 1) (minor A i l) =
        (-1 : ℤ) ^ ρ (l : ℕ) (i : ℕ) * pfaffian (m + m - 2) (deleteIJ A i l hil) *
          pfaffian (m + m) A)
    (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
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
  exact ⟨C1 m A hA i k l hik hil, C2 m A hA i l hil, i12_adj3_of_C2 C2 m A hA i j hij⟩






theorem full_item12_proof (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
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
  obtain ⟨hF1, hF2, hH0⟩ := master (m + m) A hA (m + m)
  have hC1 := C1_from_F2_H0 A hF2 hH0 i k l hik hil
  have hC2 := C2_from_F1 A hF1 i l hil
  have hC3 := i12_adj3_of_C2
    (fun m' A' hA' i' l' hil' => C2_from_F1 A' (master (m' + m') A' hA' (m' + m')).1 i' l' hil')
    m A hA i j hij
  exact ⟨hC1, hC2, hC3⟩

end MiscPf1213

/-- 12. Theorem: for `2m`-square antisymmetric `A`, `i ≠ k, ℓ` and `i ≠ j`:
(C1) `det (A({i,k}|{i,ℓ})) = pf (A({i,k}|{i,k})) pf (A({i,ℓ}|{i,ℓ}))`;
(C2) `det (A(i|ℓ)) = (-1)^{ρ(ℓ,i)} pf (A({i,ℓ}|{i,ℓ})) pf A`;
(C3) `adj A i j = (-1)^{ρ(i,j)} (-1)^{i+j} pf (A({i,j}|{i,j})) pf A` for `i ≠ j`.
The diagonal case `adj A i i = 0` is stated and proved separately in
`adjugate_diagonal_eq_zero_of_antisymmetric`; C1 and C2 alone (without the extra
`j` binder) are exposed as `det_del2RC_eq_pfaffian_mul` and `det_minor_eq_pf_of_pf`. -/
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
  exact MiscPf1213.full_item12_proof m A hA i j k l hik hil hij

/-- Corollary of item 12: the diagonal entries of the adjugate of an even-sized
antisymmetric matrix over `ℤ` vanish (`adj A i i = 0`), since the `i`-th principal
minor has odd size. -/
theorem adjugate_diagonal_eq_zero_of_antisymmetric (m : ℕ)
    (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ) (hA : IsAntisymmetric (m + m) A)
    (i : Fin (m + m)) : adjugate (m + m) A i i = 0 := by
  rw [adjugate_entry,
    show det (m + m - 1) (minor A i i) = (minor A i i).det from det_eq_mathlib _ _,
    minor_self_det_eq_zero_of_antisymmetric (m + m) ⟨m, by omega⟩ A hA i, mul_zero]

/-- Item 12, formula C1 alone: `det (A({i,k}|{i,ℓ})) = pf (A({i,k}|{i,k})) pf (A({i,ℓ}|{i,ℓ}))`
for `i ≠ k` and `i ≠ ℓ` (no `j` hypothesis). -/
theorem det_del2RC_eq_pfaffian_mul (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : IsAntisymmetric (m + m) A) (i k l : Fin (m + m)) (hik : i ≠ k) (hil : i ≠ l) :
    det (m + m - 2) (del2RC A i k l hik hil)
      = pfaffian (m + m - 2) (deleteIJ A i k hik) *
        pfaffian (m + m - 2) (deleteIJ A i l hil) := by
  obtain ⟨-, hF2, hH0⟩ := MiscPf1213.master (m + m) A hA (m + m)
  exact MiscPf1213.C1_from_F2_H0 A hF2 hH0 i k l hik hil

/-- Item 12, formula C2 alone: `det (A(i|ℓ)) = (-1)^{ρ(ℓ,i)} pf (A({i,ℓ}|{i,ℓ})) pf A`
for `i ≠ ℓ` (no `j` or `k` hypothesis). -/
theorem det_minor_eq_pf_of_pf (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : IsAntisymmetric (m + m) A) (i l : Fin (m + m)) (hil : i ≠ l) :
    det (m + m - 1) (minor A i l)
      = (-1 : ℤ) ^ ρ (l : ℕ) (i : ℕ) * pfaffian (m + m - 2) (deleteIJ A i l hil) *
        pfaffian (m + m) A := by
  exact MiscPf1213.C2_from_F1 (m := m) A (MiscPf1213.master (m + m) A hA (m + m)).1 i l hil

/-- The column `X` with `[X]_{i,1} = (-1)^i pf (A(i|i))`. -/
noncomputable def pfaffianColumn (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin 1) ℤ :=
  fun i _ => (-1 : ℤ) ^ (i : ℕ) * pfaffian (n - 1) (minor A i i)

private lemma item13_core {N : ℕ} (n : ℕ) (hN : N = n + 1) (hOdd : Odd N)
    (A : Matrix (Fin N) (Fin N) ℤ)
    (i j : Fin N)
    (hMaster : ∀ (N' : ℕ) (B : Matrix (Fin N') (Fin N') ℤ), IsAntisymmetric N' B → ∀ K,
      MiscPf1213.F2Stmt B K ∧ MiscPf1213.H0Stmt B K)
    (hA : IsAntisymmetric N A) :
    det (N - 1) (minor A j i)
        = pfaffian (N - 1) (minor A j j) * pfaffian (N - 1) (minor A i i) ∧
      adjugate N A = pfaffianColumn N A * (pfaffianColumn N A)ᵀ := by
  classical
  subst hN
  have hminor (a b : Fin (n + 1)) :
      minor A a b = A.submatrix (Fin.succAbove a) (Fin.succAbove b) := rfl
  have hrange (a : Fin (n + 1)) :
      Set.range (Fin.succAbove a) = ↑((Finset.univ.erase a : Finset (Fin (n+1)))) := by
    rw [Fin.range_succAbove]
    ext x
    simp
  have hcard (a : Fin (n + 1)) :
      ((Finset.univ.erase a : Finset (Fin (n+1)))).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp
  have hpf (a : Fin (n + 1)) :
      MiscPf1213.pfS A (Finset.univ.erase a) = pfaffian n (minor A a a) := by
    rw [← MiscPf1213.pfS_of_strictMono A (Fin.succAbove a) (Fin.strictMono_succAbove a)
      (Finset.univ.erase a) (hcard a) (hrange a), ← hminor]
  have hOdd' : Odd (n + 1) := hOdd
  have hEven : Even n := by
    rcases hOdd' with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  have hdet_off (i' j' : Fin (n + 1)) (hij' : i' ≠ j') :
      det n (minor A j' i') = pfaffian n (minor A j' j') * pfaffian n (minor A i' i') := by
    have h := (hMaster (n + 1) A hA (n + 1)).1 (Finset.univ : Finset (Fin (n + 1))) j' i'
      (Finset.mem_univ j') (Finset.mem_univ i') hij'.symm
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hOdd')
      (by rw [Finset.card_univ, Fintype.card_fin])
      (Fin.succAbove j') (Fin.succAbove i')
      (Fin.strictMono_succAbove j') (Fin.strictMono_succAbove i')
      (hrange j') (hrange i')
    unfold MiscPf1213.DSub at h
    rw [← hminor j' i', ← det_eq_mathlib n (minor A j' i'), hpf j', hpf i'] at h
    exact h
  have hdet_diag (k : Fin (n + 1)) :
      det n (minor A k k) = (pfaffian n (minor A k k)) ^ 2 := by
    have h := (hMaster (n + 1) A hA (n + 1)).2 (Finset.univ.erase k : Finset (Fin (n + 1)))
      (hcard k) hEven
      (by rw [hcard]; omega)
      (Fin.succAbove k) (Fin.strictMono_succAbove k) (hrange k)
    unfold MiscPf1213.DSub at h
    rw [← hminor k k, ← det_eq_mathlib n (minor A k k), hpf k] at h
    exact h
  constructor
  · by_cases hij : i = j
    · subst hij
      show det n (minor A i i) = pfaffian n (minor A i i) * pfaffian n (minor A i i)
      rw [hdet_diag i]
      ring
    · exact hdet_off i j hij
  · ext a b
    rw [adjugate_entry, Matrix.mul_apply, Fin.sum_univ_one]
    show (-1 : ℤ) ^ ((b : ℕ) + (a : ℕ)) * det n (minor A b a)
        = pfaffianColumn (n + 1) A a 0 * (pfaffianColumn (n + 1) A)ᵀ 0 b
    simp only [pfaffianColumn, Matrix.transpose_apply]
    show (-1 : ℤ) ^ ((b : ℕ) + (a : ℕ)) * det n (minor A b a)
        = (-1 : ℤ) ^ (a : ℕ) * pfaffian n (minor A a a) *
          ((-1 : ℤ) ^ (b : ℕ) * pfaffian n (minor A b b))
    by_cases hab : a = b
    · subst hab
      rw [hdet_diag a, pow_add]
      ring
    · have hD := hdet_off a b hab
      rw [hD, pow_add]
      ring

/-- 13. Example: for `(2m-1)`-square antisymmetric `A` and all indices `i, j` in range
(no `i ≠ j` hypothesis, as in the book), `det (A(j|i)) = pf (A(j|j)) · pf (A(i|i))`
(unsigned; for `i = j` both sides are `pf (A(i|i))²`). Equivalently,
`(-1)^{j+i} det (A(j|i)) = (-1)^i pf (A(i|i)) · (-1)^j pf (A(j|j))`, hence
`adj A = X Xᵀ` for `X = pfaffianColumn A`. -/
theorem adjugate_antisymmetric_odd (m : ℕ) (A : Matrix (Fin (2 * m - 1)) (Fin (2 * m - 1)) ℤ)
    (hA : IsAntisymmetric (2 * m - 1) A) (i j : Fin (2 * m - 1)) :
    det (2 * m - 1 - 1) (minor A j i)
        = pfaffian (2 * m - 1 - 1) (minor A j j) * pfaffian (2 * m - 1 - 1) (minor A i i) ∧
      adjugate (2 * m - 1) A = pfaffianColumn (2 * m - 1) A * (pfaffianColumn (2 * m - 1) A)ᵀ := by
  exact item13_core (2 * m - 2) (by have := i.isLt; omega) ⟨m - 1, by have := i.isLt; omega⟩
    A i j (fun N' B hB K => (MiscPf1213.master N' B hB K).2) hA

namespace PfAff14Aux

private noncomputable def Pm {n : ℕ} (v : Fin n → Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => v j i

private noncomputable def Mm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → Fin n → ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  (Pm v)ᵀ * B * (Pm v)

private lemma Pm_antisym_Mm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : IsAntisymmetric n B)
    (v : Fin n → Fin n → ℤ) : IsAntisymmetric n (Mm B v) := by
  rw [isAntisymmetric_iff] at hB ⊢
  simp only [Mm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hB]
  noncomm_ring

private lemma Mm_entry {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → Fin n → ℤ) (a b : Fin n) :
    Mm B v a b = ∑ k : Fin n, (∑ l : Fin n, v a l * B l k) * v b k := by
  simp only [Mm, Pm, Matrix.mul_apply, Matrix.transpose_apply]

private lemma Mm_off_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → Fin n → ℤ)
    (q : Fin n) (w : Fin n → ℤ) (i j : Fin n) (hi : i ≠ q) (hj : j ≠ q) :
    Mm B (Function.update v q w) i j = Mm B v i j := by
  rw [Mm_entry, Mm_entry]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [Function.update_of_ne hi]
  rw [Function.update_of_ne hj]

private lemma Mm_q_col {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → Fin n → ℤ)
    (q : Fin n) (w : Fin n → ℤ) (i : Fin n) (hi : i ≠ q) :
    Mm B (Function.update v q w) i q = ∑ k : Fin n, (∑ l : Fin n, v i l * B l k) * w k := by
  rw [Mm_entry]
  apply Finset.sum_congr rfl
  intro k _
  rw [Function.update_of_ne hi, Function.update_self]

private lemma pf_Mm_linear {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : IsAntisymmetric n B)
    (v : Fin n → Fin n → ℤ) (q : Fin n) (u w : Fin n → ℤ) (s t : ℤ) :
    pfaffian n (Mm B (Function.update v q (s • u + t • w))) =
      s * pfaffian n (Mm B (Function.update v q u)) +
        t * pfaffian n (Mm B (Function.update v q w)) := by
  have hC := Pm_antisym_Mm B hB (Function.update v q (s • u + t • w))
  have hA := Pm_antisym_Mm B hB (Function.update v q u)
  have hB' := Pm_antisym_Mm B hB (Function.update v q w)
  apply pfaffian_multilinear_row_column n (Mm B (Function.update v q u)) (Mm B (Function.update v q w)) (Mm B (Function.update v q (s • u + t • w))) hA hB' hC q s t
  · intro i j hi hj
    constructor
    · rw [Mm_off_eq B v q (s • u + t • w) i j hi hj, Mm_off_eq B v q u i j hi hj]
    · rw [Mm_off_eq B v q u i j hi hj, Mm_off_eq B v q w i j hi hj]
  · intro i
    by_cases hi : i = q
    · rw [hi]
      refine ⟨?_, ?_⟩ <;> simp only [hC.1 q, hA.1 q, hB'.1 q, mul_zero, add_zero]
    · have hCq := Mm_q_col B v q (s • u + t • w) i hi
      have hAq := Mm_q_col B v q u i hi
      have hBq := Mm_q_col B v q w i hi
      have hcol1 : Mm B (Function.update v q (s • u + t • w)) i q =
          s * Mm B (Function.update v q u) i q + t * Mm B (Function.update v q w) i q := by
        rw [hCq, hAq, hBq]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      constructor
      · exact hcol1
      · have hc' : Mm B (Function.update v q (s • u + t • w)) q i =
            -Mm B (Function.update v q (s • u + t • w)) i q := by linarith [hC.2 q i]
        have ha' : Mm B (Function.update v q u) q i = -Mm B (Function.update v q u) i q := by
          linarith [hA.2 q i]
        have hb' : Mm B (Function.update v q w) q i = -Mm B (Function.update v q w) i q := by
          linarith [hB'.2 q i]
        rw [hc', ha', hb', hcol1]
        ring


private lemma Mm_eq_cols_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : IsAntisymmetric n B)
    (v : Fin n → Fin n → ℤ) (i j : Fin n) (hv : v i = v j) (hij : i ≠ j) :
    pfaffian n (Mm B v) = 0 := by
  apply pfaffian_eq_zero_of_equal_columns n (Mm B v) (Pm_antisym_Mm B hB v) i j hij
  intro k
  rw [Mm_entry, Mm_entry]
  rw [hv]

private lemma pfaffian_congr_mat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : IsAntisymmetric n B)
    (P : Matrix (Fin n) (Fin n) ℤ) :
    pfaffian n (Pᵀ * B * P) = P.det * pfaffian n B := by
  let f : (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ :=
    { toFun := fun v => pfaffian n (Mm B v)
      map_update_add' := by
        intro inst v q x y
        have hinst : inst = instDecidableEqFin n := Subsingleton.elim _ _
        rw [hinst]
        have h := pf_Mm_linear B hB v q x y 1 1
        simpa using h
      map_update_smul' := by
        intro inst v q c x
        have hinst : inst = instDecidableEqFin n := Subsingleton.elim _ _
        rw [hinst]
        have h := pf_Mm_linear B hB v q x x c 0
        simpa using h
      map_eq_zero_of_eq' := by
        intro v i j hv hij
        exact Mm_eq_cols_zero B hB v i j hv hij }
  have heq := AlternatingMap.eq_smul_basis_det (Pi.basisFun ℤ (Fin n)) f
  have hv := congrArg (fun g : (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ => g (fun j i => P i j)) heq
  dsimp only at hv
  have hMp : Mm B (fun j i => P i j) = Pᵀ * B * P := by
    have hP_of : Pm (fun j i => P i j) = P := rfl
    rw [Mm, hP_of]
  have hePf : (Pi.basisFun ℤ (Fin n)).toMatrix (fun j i => P i j) = P := by
    ext i j
    simp [Basis.toMatrix_apply, Pi.basisFun_apply]
  have hfe' : pfaffian n (Mm B ⇑(Pi.basisFun ℤ (Fin n))) = pfaffian n B := by
    rw [Mm]
    have h1 : Pm ⇑(Pi.basisFun ℤ (Fin n)) = 1 := by
      ext i j
      simp [Pm, Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    rw [h1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  change pfaffian n (Mm B (fun j i => P i j)) =
      pfaffian n (Mm B ⇑(Pi.basisFun ℤ (Fin n))) *
        (Pi.basisFun ℤ (Fin n)).det (fun j i => P i j) at hv
  rw [hMp, hfe', Basis.det_apply, hePf] at hv
  rw [mul_comm]
  exact hv

private noncomputable def pfR {R : Type*} [CommRing R] : (n : ℕ) → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | 1, _ => 0
  | 2, A => A 0 1
  | n + 3, A =>
    ∑ j : Fin (n + 3),
      if h : (j : ℕ) = 0 then 0
      else (-1 : R) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j *
        pfR (n + 1) (A.submatrix (Det.Det.Pfsign.delEmbI (⟨0, by omega⟩ : Fin (n + 3)) j)
          (Det.Det.Pfsign.delEmbI (⟨0, by omega⟩ : Fin (n + 3)) j))
termination_by n _ => n
decreasing_by omega

private lemma pfR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) : pfR n (A.map ⇑f) = f (pfR n A) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n with
    | 0 => simp only [pfR, map_one]
    | 1 => simp only [pfR, map_zero]
    | 2 => rw [pfR, pfR]; rfl
    | n' + 3 =>
      rw [pfR, pfR, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : (j : ℕ) = 0
      · simp only [hj, dif_pos, map_zero]
      · simp only [dif_neg hj, map_mul, map_pow, map_neg, map_one]
        have hsub : (A.map ⇑f).submatrix (Det.Det.Pfsign.delEmbI (⟨0, by omega⟩ : Fin (n' + 3)) j)
              (Det.Det.Pfsign.delEmbI (⟨0, by omega⟩ : Fin (n' + 3)) j) =
            (A.submatrix (Det.Det.Pfsign.delEmbI (⟨0, by omega⟩ : Fin (n' + 3)) j)
              (Det.Det.Pfsign.delEmbI (⟨0, by omega⟩ : Fin (n' + 3)) j)).map ⇑f := rfl
        rw [hsub, ← IH (n' + 1) (by omega)]
        simp only [Matrix.map_apply]

private lemma pfR_eq_pfaffian (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : pfR n A = pfaffian n A := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n with
    | 0 => rw [pfaffian.eq_1, pfR]
    | 1 => rw [pfaffian.eq_2, pfR]
    | 2 => rw [pfaffian.eq_3, pfR]
    | n' + 3 =>
      rw [pfaffian.eq_4, pfR]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h0 : (j : ℕ) = 0
      · simp only [h0, dif_pos]
      · simp only [dif_neg h0]
        rw [← IH (n' + 1) (by omega), Det.Det.Pfsign.deleteIJ_eq_submatrix_gen]


private lemma adj_antisym (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ) (hA : IsAntisymmetric (m + m) A) :
    IsAntisymmetric (m + m) (adjugate (m + m) A) := by
  rcases m with _ | m'
  · rw [isAntisymmetric_iff]
    ext i
    exact Fin.elim0 i
  · rw [isAntisymmetric_iff]
    have hpow : (-1 : ℤ) ^ ((m' + 1) + (m' + 1) - 1) = -1 := by
      have h : (m' + 1) + (m' + 1) - 1 = 2 * m' + 1 := by omega
      rw [h, pow_add, pow_mul]
      norm_num
    have h1 := adjugate_neg_eq_smul ((m' + 1) + (m' + 1)) (-A)
    rw [neg_neg, hpow, neg_one_smul] at h1
    change (Matrix.adjugate A)ᵀ = -Matrix.adjugate A
    rw [Matrix.adjugate_transpose, (isAntisymmetric_iff A).mp hA]
    exact h1

private lemma prod_identity (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : IsAntisymmetric (m + m) A) :
    Aᵀ * adjugate (m + m) A * A = (-A.det) • A := by
  rw [Matrix.mul_assoc, mul_adjugate (m + m) A, (isAntisymmetric_iff A).mp hA]
  simp only [Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_one, neg_smul, smul_neg]

private lemma part2_of_det_ne (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : IsAntisymmetric (m + m) A) (hd : A.det ≠ 0) :
    pfaffian (m + m) (adjugate (m + m) A) =
      (-1) ^ m * (A.det) ^ (m - 1) * pfaffian (m + m) A := by
  by_cases hm0 : m = 0
  · subst m
    have hA1 : A.det = 1 := by simp
    simp [pfaffian.eq_1, hA1]
  · have hadj := adj_antisym m A hA
    have hcongr := pfaffian_congr_mat (adjugate (m + m) A) hadj A
    have hprod := prod_identity m A hA
    have hd_eq : A.det * pfaffian (m + m) (adjugate (m + m) A) =
        (-A.det) ^ m * pfaffian (m + m) A := by
      rw [← hcongr, hprod, (pfaffian_smul m A hA (-A.det)).1]
    have hneg : (-A.det) ^ m = (-1 : ℤ) ^ m * A.det ^ m := by
      rw [show (-A.det) = (-1 : ℤ) * A.det by ring, mul_pow]
    have hpow : A.det * A.det ^ (m - 1) = A.det ^ m := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hneg] at hd_eq
    apply mul_left_cancel₀ hd
    calc A.det * pfaffian (m + m) (adjugate (m + m) A) =
          (-1 : ℤ) ^ m * A.det ^ m * pfaffian (m + m) A := hd_eq
      _ = (-1 : ℤ) ^ m * (A.det * A.det ^ (m - 1)) * pfaffian (m + m) A := by rw [hpow]
      _ = A.det * ((-1 : ℤ) ^ m * A.det ^ (m - 1) * pfaffian (m + m) A) := by ring


private noncomputable def ApolyM (m : ℕ) (A J : Matrix (Fin (m+m)) (Fin (m+m)) ℤ) :
    Matrix (Fin (m+m)) (Fin (m+m)) (Polynomial ℤ) :=
  A.map (Polynomial.C : ℤ → Polynomial ℤ) + (Polynomial.X : Polynomial ℤ) • J.map (Polynomial.C : ℤ → Polynomial ℤ)

private def Mt (m : ℕ) (A J : Matrix (Fin (m+m)) (Fin (m+m)) ℤ) (t : ℤ) :
    Matrix (Fin (m+m)) (Fin (m+m)) ℤ := fun i j => A i j + t * J i j

private lemma Mt_anti {m : ℕ} (A J : Matrix (Fin (m+m)) (Fin (m+m)) ℤ)
    (hA : IsAntisymmetric (m+m) A) (hJ : IsAntisymmetric (m+m) J) (t : ℤ) :
    IsAntisymmetric (m+m) (Mt m A J t) := by
  refine ⟨?_, ?_⟩
  · intro i
    simp only [Mt, hA.1 i, hJ.1 i, mul_zero, add_zero]
  · intro i j
    have h1 := hA.2 i j
    have h2 := hJ.2 i j
    simp only [Mt]
    linear_combination h1 + t * h2

private lemma map_eval_Mt {m : ℕ} (A J : Matrix (Fin (m+m)) (Fin (m+m)) ℤ) (t : ℤ) :
    (ApolyM m A J).map ⇑(Polynomial.evalRingHom t) = Mt m A J t := by
  ext i j
  simp only [ApolyM, Mt, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change Polynomial.eval t _ = _
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]

private lemma pfR_bridge_adj {m : ℕ} (A J : Matrix (Fin (m+m)) (Fin (m+m)) ℤ) (t : ℤ) :
    (pfR (m + m) (Matrix.adjugate (ApolyM m A J))).eval t =
        pfaffian (m + m) (adjugate (m + m) (Mt m A J t)) := by
  have hmap := map_eval_Mt A J t
  have hpf := pfR_map (Polynomial.evalRingHom t) (m + m) (Matrix.adjugate (ApolyM m A J))
  have hAdj : (Matrix.adjugate (ApolyM m A J)).map ⇑(Polynomial.evalRingHom t) =
      adjugate (m + m) (Mt m A J t) := by
    have hra := RingHom.map_adjugate (Polynomial.evalRingHom t) (ApolyM m A J)
    have h1 : (Polynomial.evalRingHom t).mapMatrix (Matrix.adjugate (ApolyM m A J)) =
        (Matrix.adjugate (ApolyM m A J)).map ⇑(Polynomial.evalRingHom t) := rfl
    have h2 : (Polynomial.evalRingHom t).mapMatrix (ApolyM m A J) =
        (ApolyM m A J).map ⇑(Polynomial.evalRingHom t) := rfl
    rw [h1, h2, hmap] at hra
    exact hra
  calc (pfR (m + m) (Matrix.adjugate (ApolyM m A J))).eval t =
        pfR (m + m) ((Matrix.adjugate (ApolyM m A J)).map ⇑(Polynomial.evalRingHom t)) := hpf.symm
    _ = pfR (m + m) (adjugate (m + m) (Mt m A J t)) := by rw [hAdj]
    _ = pfaffian (m + m) (adjugate (m + m) (Mt m A J t)) := pfR_eq_pfaffian (m + m) _

private lemma pfR_bridge_self {m : ℕ} (A J : Matrix (Fin (m+m)) (Fin (m+m)) ℤ) (t : ℤ) :
    (pfR (m + m) (ApolyM m A J)).eval t = pfaffian (m + m) (Mt m A J t) := by
  have hpf := pfR_map (Polynomial.evalRingHom t) (m + m) (ApolyM m A J)
  have hmap := map_eval_Mt A J t
  calc (pfR (m + m) (ApolyM m A J)).eval t =
        pfR (m + m) ((ApolyM m A J).map ⇑(Polynomial.evalRingHom t)) := hpf.symm
    _ = pfR (m + m) (Mt m A J t) := by rw [hmap]
    _ = pfaffian (m + m) (Mt m A J t) := pfR_eq_pfaffian (m + m) _

private lemma det_bridge_self {m : ℕ} (A J : Matrix (Fin (m+m)) (Fin (m+m)) ℤ) (t : ℤ) :
    (ApolyM m A J).det.eval t = (Mt m A J t).det := by
  have hmap := map_eval_Mt A J t
  have hrd := RingHom.map_det (Polynomial.evalRingHom t) (ApolyM m A J)
  have h1 : (Polynomial.evalRingHom t).mapMatrix (ApolyM m A J) =
      (ApolyM m A J).map ⇑(Polynomial.evalRingHom t) := rfl
  rw [h1, hmap] at hrd
  exact hrd

private lemma ApolyM_coeff_det (m : ℕ) (A J : Matrix (Fin (m+m)) (Fin (m+m)) ℤ) :
    (ApolyM m A J).det.coeff (m + m) = J.det := by
  have hf : ∀ (i j : Fin (m + m)), (ApolyM m A J i j).natDegree ≤ 1 := by
    intro i j
    simp only [ApolyM, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    compute_degree
  have hc1 : ∀ (i j : Fin (m + m)), (ApolyM m A J i j).coeff 1 = J i j := by
    intro i j
    simp only [ApolyM, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Polynomial.coeff_add, Polynomial.coeff_C]
    have hx : ((Polynomial.X : Polynomial ℤ) * Polynomial.C (J i j)).coeff 1 = J i j := by
      simp
    rw [hx]
    simp
  have hcs : ∀ (α : Type) [DecidableEq α] (s : Finset α) (f : α → Polynomial ℤ),
      (∑ i ∈ s, f i).coeff (m + m) = ∑ i ∈ s, (f i).coeff (m + m) := by
    intro α inst s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]
  rw [Matrix.det_apply']
  rw [hcs (Equiv.Perm (Fin (m + m))) Finset.univ (fun σ : Equiv.Perm (Fin (m + m)) =>
    (↑↑(Equiv.Perm.sign σ) : Polynomial ℤ) * ∏ i, ApolyM m A J (σ i) i), Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  have hcprod := Polynomial.coeff_prod_of_natDegree_le Finset.univ
    (fun i => ApolyM m A J (σ i) i) 1 (by
      intro p hp
      exact hf _ _)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.mul_one] at hcprod
  have hcC : (↑↑(Equiv.Perm.sign σ) : Polynomial ℤ) = Polynomial.C (↑(Equiv.Perm.sign σ) : ℤ) := by
    simp
  rw [hcC, Polynomial.coeff_C_mul, hcprod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact hc1 _ _

private lemma part2_all (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : IsAntisymmetric (m + m) A) :
    pfaffian (m + m) (adjugate (m + m) A) =
      (-1) ^ m * (det (m + m) A) ^ (m - 1) * pfaffian (m + m) A := by
  by_cases hm0 : m = 0
  · subst m
    simp [pfaffian.eq_1, det_eq_mathlib]
  · have hJ : IsAntisymmetric (m + m) (K m) := isAntisymmetric_K m
    have hK_eq : K m = symplecticEmbedding (1 : Matrix (Fin m) (Fin m) ℤ) := by
      rw [symplecticEmbedding, K, Matrix.transpose_one]
    have hKdet : (K m).det = 1 := by
      have h1 := Det.Det.Pfsign.det_symplecticEmbedding (1 : Matrix (Fin m) (Fin m) ℤ)
      rw [← hK_eq] at h1
      have h2 : detRec m (1 : Matrix (Fin m) (Fin m) ℤ) = 1 := by
        rw [det_eq_mathlib, Matrix.det_one]
      have h3 : detRec (m + m) (K m) = 1 := by
        have hh : detRec (m + m) (K m) = detRec m (1 : Matrix (Fin m) (Fin m) ℤ) * detRec m (1 : Matrix (Fin m) (Fin m) ℤ) := h1
        rw [h2, mul_one] at hh
        exact hh
      rw [det_eq_mathlib] at h3
      exact h3
    have hdet_poly_ne : (ApolyM m A (K m)).det ≠ 0 := by
      intro h0
      have hc := congrArg (fun p => p.coeff (m + m)) h0
      dsimp only at hc
      rw [ApolyM_coeff_det, hKdet] at hc
      simp at hc
    have hfin : {x : ℤ | (ApolyM m A (K m)).det.eval x = 0}.Finite := by
      have h : {x : ℤ | (ApolyM m A (K m)).det.eval x = 0} =
          (((ApolyM m A (K m)).det.roots.toFinset) : Set ℤ) := by
        ext x
        simp [Polynomial.mem_roots', hdet_poly_ne, Polynomial.IsRoot]
      rw [h]
      exact Finset.finite_toSet _
    have hinf : {x : ℤ | (ApolyM m A (K m)).det.eval x ≠ 0}.Infinite := by
      have hc : {x : ℤ | (ApolyM m A (K m)).det.eval x ≠ 0} =
          ({x : ℤ | (ApolyM m A (K m)).det.eval x = 0})ᶜ := by
        ext x
        simp
      rw [hc]
      exact hfin.infinite_compl
    have hsubset : {x : ℤ | (ApolyM m A (K m)).det.eval x ≠ 0} ⊆
        {x : ℤ | (pfR (m + m) (Matrix.adjugate (ApolyM m A (K m)))).eval x =
          (Polynomial.C ((-1 : ℤ) ^ m) * ((ApolyM m A (K m)).det) ^ (m - 1) *
            pfR (m + m) (ApolyM m A (K m))).eval x} := by
      intro t ht
      have hdt : (ApolyM m A (K m)).det.eval t ≠ 0 := ht
      rw [det_bridge_self] at hdt
      have hMt_anti := Mt_anti A (K m) hA hJ t
      have hne := part2_of_det_ne m (Mt m A (K m) t) hMt_anti hdt
      change (pfR (m + m) (Matrix.adjugate (ApolyM m A (K m)))).eval t =
        (Polynomial.C ((-1 : ℤ) ^ m) * ((ApolyM m A (K m)).det) ^ (m - 1) *
          pfR (m + m) (ApolyM m A (K m))).eval t
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
      have b1 := pfR_bridge_adj A (K m) t
      have b2 := pfR_bridge_self A (K m) t
      have b3 := det_bridge_self A (K m) t
      calc (pfR (m + m) (Matrix.adjugate (ApolyM m A (K m)))).eval t =
            pfaffian (m + m) (adjugate (m + m) (Mt m A (K m) t)) := b1
        _ = (-1) ^ m * (Mt m A (K m) t).det ^ (m - 1) *
              pfaffian (m + m) (Mt m A (K m) t) := hne
        _ = (-1 : ℤ) ^ m * ((ApolyM m A (K m)).det.eval t) ^ (m - 1) *
              (pfR (m + m) (ApolyM m A (K m))).eval t := by rw [b2, b3]
    have hEq := Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono hsubset hinf)
    have h0 := congrArg (fun p => Polynomial.eval 0 p) hEq
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at h0
    have b1 := pfR_bridge_adj A (K m) 0
    have b2 := pfR_bridge_self A (K m) 0
    have b3 := det_bridge_self A (K m) 0
    have hM0 : Mt m A (K m) 0 = A := by
      ext i j
      simp [Mt]
    rw [hM0] at b1 b2 b3
    rw [b1, b2, b3] at h0
    have hdet : det (m + m) A = A.det := det_eq_mathlib (m + m) A
    rw [hdet]
    exact h0

end PfAff14Aux

/-- 14. Example: for `2m`-square antisymmetric `A`,
`pf (Aᵀ adj(A) A) = pf (adj A) det A` and
`pf (adj A) = (-1)^m (det A)^{m-1} pf A`. -/
theorem pfaffian_adjugate (m : ℕ) (A : Matrix (Fin (m + m)) (Fin (m + m)) ℤ)
    (hA : IsAntisymmetric (m + m) A) :
    pfaffian (m + m) (Aᵀ * adjugate (m + m) A * A)
        = pfaffian (m + m) (adjugate (m + m) A) * det (m + m) A ∧
      pfaffian (m + m) (adjugate (m + m) A)
        = (-1) ^ m * (det (m + m) A) ^ (m - 1) * pfaffian (m + m) A := by
  constructor
  · have hadj := PfAff14Aux.adj_antisym m A hA
    have hcongr := PfAff14Aux.pfaffian_congr_mat (adjugate (m + m) A) hadj A
    have hdet : det (m + m) A = A.det := det_eq_mathlib (m + m) A
    rw [hdet, hcongr, mul_comm]
  · exact PfAff14Aux.part2_all m A hA

/-! ## Derivations and the trace -/

/-- An operation `D` on the rationals is a derivation when it is additive and
satisfies the product rule (the book's rule, over `ℚ`).

Note: every such `D` on `ℚ` is zero, since `ℚ` is generated by `1` as a ring
(`D 1 = 0` and `D` is `ℤ`-linear, so `D` vanishes on `ℚ`); this is proved as
`derivation_rat_eq_zero` below. Over a general commutative ring `R`, nonzero
derivations exist (for example `Polynomial.derivative` on `Polynomial ℚ`).
Items 15 and 16 below are therefore stated and proved over an arbitrary
commutative ring for `DerivFixAux.IsDerivationOn`, with concrete `Polynomial.derivative`
corollaries giving non-vacuous witnesses. -/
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


namespace DerivFixAux

/-- A ring derivation on a commutative ring `R`. -/
def IsDerivationOn {R : Type*} [CommRing R] (D : R → R) : Prop :=
  (∀ x y, D (x + y) = D x + D y) ∧ ∀ x y, D (x * y) = D x * y + x * D y

section DerivationLemmas
variable {R : Type*} [CommRing R] {D : R → R}

private lemma D_zero (hD : IsDerivationOn D) : D 0 = 0 := by
  have h := hD.1 0 0
  rw [add_zero] at h
  linear_combination -h

private lemma D_one (hD : IsDerivationOn D) : D 1 = 0 := by
  have h := hD.2 1 1
  simp only [one_mul, mul_one] at h
  linear_combination -h

private lemma D_neg (hD : IsDerivationOn D) (x : R) : D (-x) = -D x := by
  have h := hD.1 x (-x)
  rw [add_neg_cancel, D_zero hD] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma D_sub (hD : IsDerivationOn D) (x y : R) : D (x - y) = D x - D y := by
  rw [sub_eq_add_neg, hD.1, D_neg hD, ← sub_eq_add_neg]

private lemma D_natCast (hD : IsDerivationOn D) (k : ℕ) : D (k : R) = 0 := by
  induction k with
  | zero => simpa using D_zero hD
  | succ k ih =>
      rw [Nat.cast_succ, hD.1, ih, D_one hD, add_zero]

private lemma D_intCast (hD : IsDerivationOn D) (z : ℤ) : D (z : R) = 0 := by
  rcases z with k | k
  · simpa using D_natCast hD k
  · have h : ((Int.negSucc k : ℤ) : R) = -(((k + 1 : ℕ)) : R) := by
      push_cast
      ring
    rw [h, D_neg hD, D_natCast hD, neg_zero]

private lemma D_neg_one_pow (hD : IsDerivationOn D) (k : ℕ) : D ((-1 : R) ^ k) = 0 := by
  induction k with
  | zero => simpa using D_one hD
  | succ k ih =>
      rw [pow_succ, hD.2, ih, D_neg hD, D_one hD, neg_zero]
      simp

private lemma D_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (hD : IsDerivationOn D) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D_zero hD
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, hD.1, ih, Finset.sum_insert ha]

private lemma D_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (hD : IsDerivationOn D) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) * ∏ j ∈ s.erase i, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D_one hD
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, hD.2, ih, Finset.sum_insert ha]
      have herase : (insert a s).erase a = s := Finset.erase_insert ha
      rw [herase]
      have h2 : ∑ i ∈ s, D (f i) * ∏ j ∈ (insert a s).erase i, f j =
          f a * ∑ i ∈ s, D (f i) * ∏ j ∈ s.erase i, f j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hia : a ≠ i := fun h => ha (h ▸ hi)
        have hset : (insert a s).erase i = insert a (s.erase i) := by
          ext x
          by_cases hxa : x = a <;> by_cases hxi : x = i <;> simp_all
        rw [hset, Finset.prod_insert (by simp [ha, Ne.symm hia])]
        ring
      rw [h2]

end DerivationLemmas

private lemma D_col_form {R : Type*} [CommRing R] (D : R → R) (hD : IsDerivationOn D)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    D (Matrix.det A) =
      ∑ ℓ : Fin n, (A.updateCol ℓ (fun i => D (A i ℓ))).det := by
  classical
  have hprod : ∀ (ℓ : Fin n) (σ : Equiv.Perm (Fin n)),
      (∏ i, (A.updateCol ℓ (fun k => D (A k ℓ))) (σ i) i) =
        D (A (σ ℓ) ℓ) * ∏ j ∈ (Finset.univ : Finset (Fin n)).erase ℓ, A (σ j) j := by
    intro ℓ σ
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun i => (A.updateCol ℓ (fun k => D (A k ℓ))) (σ i) i) (Finset.mem_univ ℓ)]
    congr 1
    · simp [Matrix.updateCol_apply]
    · apply Finset.prod_congr rfl
      intro j hj
      have hj' : j ≠ ℓ := (Finset.mem_erase.mp hj).1
      simp [Matrix.updateCol_apply, hj']
  calc D A.det = ∑ σ : Equiv.Perm (Fin n), D (((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A (σ i) i) := by
        rw [Matrix.det_apply', D_sum (Finset.univ : Finset (Equiv.Perm (Fin n))) _ hD]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ ℓ : Fin n,
          ((Equiv.Perm.sign σ : ℤ) : R) * (D (A (σ ℓ) ℓ) *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase ℓ, A (σ j) j) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [hD.2, D_prod (Finset.univ : Finset (Fin n)) _ hD,
          D_intCast hD (Equiv.Perm.sign σ : ℤ), zero_mul, zero_add, Finset.mul_sum]
    _ = ∑ ℓ : Fin n, ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : R) * (D (A (σ ℓ) ℓ) *
            ∏ j ∈ (Finset.univ : Finset (Fin n)).erase ℓ, A (σ j) j) := Finset.sum_comm
    _ = ∑ ℓ : Fin n, (A.updateCol ℓ (fun i => D (A i ℓ))).det := by
        apply Finset.sum_congr rfl
        intro ℓ _
        rw [Matrix.det_apply']
        apply Finset.sum_congr rfl
        intro σ _
        rw [hprod ℓ σ]

private theorem deriv_det_trace {R : Type*} [CommRing R] (D : R → R) (hD : IsDerivationOn D)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    D (Matrix.det A) = (Matrix.adjugate A * A.map D).trace := by
  classical
  rw [D_col_form D hD n A, Matrix.trace]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]

private def rho (i j : ℕ) : ℕ := if i < j then 0 else 1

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

private def minor2 {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i j : Fin (m + 2)) :
    Matrix (Fin m) (Fin m) R :=
  A.submatrix (delIdx i j) (delIdx i j)

noncomputable def pfAux {R : Type*} [CommRing R] : (n : ℕ) → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | 1, _ => 0
  | 2, A => A 0 1
  | n + 3, A =>
    ∑ j : Fin (n + 3),
      if (j : ℕ) = 0 then 0
      else (-1 : R) ^ ((j : ℕ) + 1) * A ⟨0, by omega⟩ j * pfAux (n + 1) (minor2 A ⟨0, by omega⟩ j)
termination_by n _ => n
decreasing_by omega

private lemma pfAux_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    pfAux 2 A = A 0 1 := by rw [pfAux]

private lemma pfAux_three {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    pfAux 3 A = 0 := by
  rw [pfAux]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : (j : ℕ) = 0
  · rw [if_pos hj]
  · rw [if_neg hj]
    have h1 : pfAux 1 (minor2 A ⟨0, by omega⟩ j) = 0 := by rw [pfAux]
    rw [h1]
    ring

private def IsAnti {R : Type*} [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i, A i i = 0) ∧ ∀ i j, A i j + A j i = 0

private lemma isAnti_submatrix {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : IsAnti n A) (f : Fin m → Fin n) :
    IsAnti m (A.submatrix f f) :=
  ⟨fun i => hA.1 (f i), fun i j => hA.2 (f i) (f j)⟩

private lemma isAnti_minor2 {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (hA : IsAnti (m + 2) A) (i j : Fin (m + 2)) :
    IsAnti m (minor2 A i j) :=
  isAnti_submatrix A hA (delIdx i j)

private noncomputable def itT {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (r u : Fin (m + 2)) : R :=
  if r = u then 0
  else (-1 : R) ^ (r.val + u.val + rho r.val u.val + 1) * B r u * pfAux m (minor2 B r u)

private lemma row0_itT {R : Type*} [CommRing R] {m : ℕ} (B : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (_hB : IsAnti (m + 2) B) :
    pfAux (m + 2) B = ∑ j : Fin (m + 2), itT B (0 : Fin (m + 2)) j := by
  match m with
  | 0 =>
      have h2 : pfAux (0 + 2) B = B 0 1 := pfAux_two B
      rw [h2, Fin.sum_univ_two]
      have h00 : itT B (0 : Fin 2) 0 = 0 := by simp [itT]
      have h01 : itT B (0 : Fin 2) 1 = B 0 1 := by
        unfold itT
        rw [if_neg (by decide : (0 : Fin 2) ≠ 1)]
        rw [pfAux]
        norm_num [rho]
      rw [h00, h01]
      ring
  | 1 =>
      have h3 : pfAux (1 + 2) B = 0 := pfAux_three B
      rw [h3]
      symm
      apply Finset.sum_eq_zero
      intro j _
      unfold itT
      by_cases h : (0 : Fin 3) = j
      · rw [if_pos h]
      · rw [if_neg h]
        rw [pfAux]
        ring
  | k + 2 =>
      rw [pfAux]
      apply Finset.sum_congr rfl
      intro j _
      unfold itT
      by_cases hj : j.val = 0
      · have hj0 : (0 : Fin (k + 4)) = j := Fin.ext hj.symm
        rw [if_pos hj, if_pos hj0]
      · have hk0 : (0 : Fin (k + 4)) ≠ j := fun he => hj (by rw [← he]; rfl)
        rw [if_neg hj, if_neg hk0]
        have hrho : rho (0 : ℕ) j.val = 0 := by
          unfold rho
          rw [if_pos (by omega : 0 < j.val)]
        have hz : ((0 : Fin (k + 4)) : ℕ) = 0 := rfl
        rw [hz, hrho]
        simp only [Nat.zero_add, Nat.add_zero]
        rfl

private lemma delIdx_zero_of_ne {m : ℕ} [NeZero m] (i j : Fin (m + 2)) (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (hij : i ≠ j) : delIdx i j (0 : Fin m) = (0 : Fin (m + 2)) := by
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

private lemma rho_zero_of_ne {u : ℕ} (hu : u ≠ 0) : rho 0 u = 0 := by
  unfold rho
  rw [if_pos (by omega : 0 < u)]

private def sKD {M : ℕ} : Finset (Fin (M + 4)) :=
  Finset.univ.filter (fun k => k ≠ 0)

private def sLD {M : ℕ} : Finset (Fin (M + 4) × (Fin (M + 2) × Fin (M + 2))) :=
  Finset.univ.filter (fun p => p.1 ≠ 0 ∧ p.2.1.val < p.2.2.val)

private def sRD {M : ℕ} : Finset (Fin (M + 4) × (Fin (M + 4) × Fin (M + 2))) :=
  Finset.univ.filter (fun q => q.1 ≠ 0 ∧ q.1.val < q.2.1.val ∧ q.2.2 ≠ 0)

private lemma mem_sKD {M : ℕ} (k : Fin (M + 4)) : k ∈ sKD ↔ k ≠ 0 := by simp [sKD]
private lemma mem_sLD {M : ℕ} (p : Fin (M + 4) × (Fin (M + 2) × Fin (M + 2))) :
    p ∈ sLD ↔ p.1 ≠ 0 ∧ p.2.1.val < p.2.2.val := by simp [sLD]
private lemma mem_sRD {M : ℕ} (q : Fin (M + 4) × (Fin (M + 4) × Fin (M + 2))) :
    q ∈ sRD ↔ q.1 ≠ 0 ∧ q.1.val < q.2.1.val ∧ q.2.2 ≠ 0 := by simp [sRD]

private lemma invFun_delIdx {m : ℕ} [NeZero m] {i j : Fin (m + 2)} (hij : i ≠ j) {x : Fin (m + 2)}
    (hxi : x ≠ i) (hxj : x ≠ j) :
    delIdx i j (Function.invFun (delIdx i j) x) = x := by
  have hmem : ∃ a, delIdx i j a = x := by
    rw [← Set.mem_range, delIdx_range i j hij]
    exact ⟨hxi, hxj⟩
  exact Function.invFun_eq hmem

private noncomputable def phiDeriv {M : ℕ} (p : Fin (M + 4) × (Fin (M + 2) × Fin (M + 2))) :
    Fin (M + 4) × (Fin (M + 4) × Fin (M + 2)) :=
  (delIdx 0 p.1 p.2.1,
    (delIdx 0 p.1 p.2.2,
      Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1))

private noncomputable def psiDeriv {M : ℕ} (q : Fin (M + 4) × (Fin (M + 4) × Fin (M + 2))) :
    Fin (M + 4) × (Fin (M + 2) × Fin (M + 2)) :=
  (delIdx q.1 q.2.1 q.2.2,
    (Function.invFun (delIdx 0 (delIdx q.1 q.2.1 q.2.2)) q.1,
      Function.invFun (delIdx 0 (delIdx q.1 q.2.1 q.2.2)) q.2.1))

private lemma phiDeriv_mem {M : ℕ} (p : Fin (M + 4) × (Fin (M + 2) × Fin (M + 2))) (hp : p ∈ sLD) :
    phiDeriv p ∈ sRD := by
  obtain ⟨hk0, hab⟩ := (mem_sLD p).mp hp
  have h0k : (0 : Fin (M + 4)) ≠ p.1 := Ne.symm hk0
  have hi0 : delIdx 0 p.1 p.2.1 ≠ (0 : Fin (M + 4)) := delIdx_ne_left 0 p.1 h0k p.2.1
  have hj0 : delIdx 0 p.1 p.2.2 ≠ (0 : Fin (M + 4)) := delIdx_ne_left 0 p.1 h0k p.2.2
  have hij : delIdx 0 p.1 p.2.1 ≠ delIdx 0 p.1 p.2.2 := by
    intro h
    have h' := delIdx_injective 0 p.1 h
    rw [h'] at hab
    omega
  have hiltj : delIdx 0 p.1 p.2.1 < delIdx 0 p.1 p.2.2 :=
    (delIdx_strictMono 0 p.1) (Fin.lt_def.mpr hab)
  have hl : delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)
      (Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1) = p.1 :=
    invFun_delIdx hij (delIdx_ne_right 0 p.1 h0k p.2.1).symm
      (delIdx_ne_right 0 p.1 h0k p.2.2).symm
  rw [mem_sRD]
  simp only [phiDeriv]
  refine ⟨hi0, Fin.lt_def.mp hiltj, ?_⟩
  intro hl0
  rw [hl0, delIdx_zero_of_ne _ _ hi0 hj0 hij] at hl
  exact hk0 hl.symm

private lemma psiDeriv_mem {M : ℕ} (q : Fin (M + 4) × (Fin (M + 4) × Fin (M + 2))) (hq : q ∈ sRD) :
    psiDeriv q ∈ sLD := by
  obtain ⟨hi0, hijv, hl0⟩ := (mem_sRD q).mp hq
  have hij : q.1 ≠ q.2.1 := fun h => by have hv := congrArg Fin.val h; omega
  have hj0 : q.2.1 ≠ (0 : Fin (M + 4)) := by
    intro h
    have hjv : q.2.1.val = 0 := by rw [h]; rfl
    omega
  have hk0 : delIdx q.1 q.2.1 q.2.2 ≠ (0 : Fin (M + 4)) := by
    intro h
    apply hl0
    apply delIdx_injective q.1 q.2.1
    rw [delIdx_zero_of_ne q.1 q.2.1 hi0 hj0 hij]
    exact h
  have ha : delIdx 0 (delIdx q.1 q.2.1 q.2.2)
      (Function.invFun (delIdx 0 (delIdx q.1 q.2.1 q.2.2)) q.1) = q.1 :=
    invFun_delIdx hk0.symm hi0 (delIdx_ne_left q.1 q.2.1 hij q.2.2).symm
  have hb : delIdx 0 (delIdx q.1 q.2.1 q.2.2)
      (Function.invFun (delIdx 0 (delIdx q.1 q.2.1 q.2.2)) q.2.1) = q.2.1 :=
    invFun_delIdx hk0.symm hj0 (delIdx_ne_right q.1 q.2.1 hij q.2.2).symm
  rw [mem_sLD]
  simp only [psiDeriv]
  refine ⟨hk0, ?_⟩
  have hlt : (Function.invFun (delIdx 0 (delIdx q.1 q.2.1 q.2.2)) q.1) <
      (Function.invFun (delIdx 0 (delIdx q.1 q.2.1 q.2.2)) q.2.1) := by
    apply (delIdx_strictMono 0 (delIdx q.1 q.2.1 q.2.2)).lt_iff_lt.mp
    rw [ha, hb]
    exact Fin.lt_def.mpr hijv
  exact Fin.lt_def.mp hlt

private lemma psi_phi_deriv {M : ℕ} (p : Fin (M + 4) × (Fin (M + 2) × Fin (M + 2))) (hp : p ∈ sLD) :
    psiDeriv (phiDeriv p) = p := by
  have hk0 : p.1 ≠ (0 : Fin (M + 4)) := ((mem_sLD p).mp hp).1
  have h0k : (0 : Fin (M + 4)) ≠ p.1 := Ne.symm hk0
  have hab := ((mem_sLD p).mp hp).2
  have hi0 : delIdx 0 p.1 p.2.1 ≠ (0 : Fin (M + 4)) := delIdx_ne_left 0 p.1 h0k p.2.1
  have hij : delIdx 0 p.1 p.2.1 ≠ delIdx 0 p.1 p.2.2 := by
    intro h
    have h' := delIdx_injective 0 p.1 h
    rw [h'] at hab
    omega
  have hl : delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)
      (Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1) = p.1 :=
    invFun_delIdx hij (delIdx_ne_right 0 p.1 h0k p.2.1).symm
      (delIdx_ne_right 0 p.1 h0k p.2.2).symm
  simp only [psiDeriv, phiDeriv]
  rw [hl]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact Function.leftInverse_invFun (delIdx_injective 0 p.1) p.2.1
    · exact Function.leftInverse_invFun (delIdx_injective 0 p.1) p.2.2

private lemma phi_psi_deriv {M : ℕ} (q : Fin (M + 4) × (Fin (M + 4) × Fin (M + 2))) (hq : q ∈ sRD) :
    phiDeriv (psiDeriv q) = q := by
  obtain ⟨hi0, hijv, hl0⟩ := (mem_sRD q).mp hq
  have hij : q.1 ≠ q.2.1 := fun h => by have hv := congrArg Fin.val h; omega
  have hj0 : q.2.1 ≠ (0 : Fin (M + 4)) := by
    intro h
    have hjv : q.2.1.val = 0 := by rw [h]; rfl
    omega
  have hk0 : delIdx q.1 q.2.1 q.2.2 ≠ (0 : Fin (M + 4)) := by
    intro h
    apply hl0
    apply delIdx_injective q.1 q.2.1
    rw [delIdx_zero_of_ne q.1 q.2.1 hi0 hj0 hij]
    exact h
  have ha : delIdx 0 (delIdx q.1 q.2.1 q.2.2)
      (Function.invFun (delIdx 0 (delIdx q.1 q.2.1 q.2.2)) q.1) = q.1 :=
    invFun_delIdx hk0.symm hi0 (delIdx_ne_left q.1 q.2.1 hij q.2.2).symm
  have hb : delIdx 0 (delIdx q.1 q.2.1 q.2.2)
      (Function.invFun (delIdx 0 (delIdx q.1 q.2.1 q.2.2)) q.2.1) = q.2.1 :=
    invFun_delIdx hk0.symm hj0 (delIdx_ne_right q.1 q.2.1 hij q.2.2).symm
  simp only [psiDeriv, phiDeriv]
  rw [ha, hb]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact Function.leftInverse_invFun (delIdx_injective q.1 q.2.1) q.2.2

private lemma neg_one_pow_eq_mod {R : Type*} [CommRing R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  rcases Nat.even_or_odd a with he | ho
  · have he2 : Even b := Nat.even_iff.mpr (by rw [Nat.even_iff] at he; omega)
    rw [he.neg_one_pow, he2.neg_one_pow]
  · have ho2 : Odd b := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
    rw [ho.neg_one_pow, ho2.neg_one_pow]

private noncomputable def bSummand {R : Type*} [CommRing R] (D : R → R) {m : ℕ}
    (B : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i j : Fin (m + 2)) : R :=
  if (i : ℕ) < (j : ℕ) then
    (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * D (B i j) * pfAux m (minor2 B i j)
  else 0

private noncomputable def derivSum {R : Type*} [CommRing R] (D : R → R) {m : ℕ}
    (B : Matrix (Fin (m + 2)) (Fin (m + 2)) R) : R :=
  ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), bSummand D B i j

private noncomputable def derivLf {R : Type*} [CommRing R] (D : R → R) {M : ℕ}
    (A : Matrix (Fin (M + 4)) (Fin (M + 4)) R)
    (p : Fin (M + 4) × (Fin (M + 2) × Fin (M + 2))) : R :=
  (-1 : R) ^ (p.1.val + 1) * A 0 p.1 * bSummand D (minor2 A 0 p.1) p.2.1 p.2.2

private noncomputable def derivRf {R : Type*} [CommRing R] (D : R → R) {M : ℕ}
    (A : Matrix (Fin (M + 4)) (Fin (M + 4)) R)
    (q : Fin (M + 4) × (Fin (M + 4) × Fin (M + 2))) : R :=
  (-1 : R) ^ (q.1.val + q.2.1.val + 1) * D (A q.1 q.2.1) *
    itT (minor2 A q.1 q.2.1) (0 : Fin (M + 2)) q.2.2

set_option maxHeartbeats 800000 in
private lemma derivLf_phi_eq_derivRf {R : Type*} [CommRing R] (D : R → R) {M : ℕ}
    (A : Matrix (Fin (M + 4)) (Fin (M + 4)) R)
    (p : Fin (M + 4) × (Fin (M + 2) × Fin (M + 2))) (hp : p ∈ sLD) :
    derivLf D A p = derivRf D A (phiDeriv p) := by
  obtain ⟨hk0, hab⟩ := (mem_sLD p).mp hp
  have h0k : (0 : Fin (M + 4)) ≠ p.1 := Ne.symm hk0
  have hi0 : delIdx 0 p.1 p.2.1 ≠ (0 : Fin (M + 4)) := delIdx_ne_left 0 p.1 h0k p.2.1
  have hj0 : delIdx 0 p.1 p.2.2 ≠ (0 : Fin (M + 4)) := delIdx_ne_left 0 p.1 h0k p.2.2
  have hij : delIdx 0 p.1 p.2.1 ≠ delIdx 0 p.1 p.2.2 := by
    intro h
    have h' := delIdx_injective 0 p.1 h
    rw [h'] at hab
    omega
  have hl : delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)
      (Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1) = p.1 :=
    invFun_delIdx hij (delIdx_ne_right 0 p.1 h0k p.2.1).symm
      (delIdx_ne_right 0 p.1 h0k p.2.2).symm
  have hl0 : Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1 ≠ (0 : Fin (M + 2)) := by
    intro hl0
    rw [hl0, delIdx_zero_of_ne _ _ hi0 hj0 hij] at hl
    exact hk0 hl.symm
  have h0l : (0 : Fin (M + 2)) ≠ Function.invFun (delIdx (delIdx 0 p.1 p.2.1)
      (delIdx 0 p.1 p.2.2)) p.1 := Ne.symm hl0
  have hl0v : (Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1).val ≠ 0 := by
    intro h
    exact hl0 (Fin.ext (by simp [h]))
  have hrho : rho (0 : ℕ) (Function.invFun (delIdx (delIdx 0 p.1 p.2.1)
      (delIdx 0 p.1 p.2.2)) p.1).val = 0 := rho_zero_of_ne hl0v
  have hentryL : (minor2 A 0 p.1) p.2.1 p.2.2 =
      A (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2) := by
    simp [minor2, Matrix.submatrix_apply]
  have hentryR : (minor2 A (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) 0
      (Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1) = A 0 p.1 := by
    rw [minor2, Matrix.submatrix_apply, delIdx_zero_of_ne _ _ hi0 hj0 hij, hl]
  have hmin : minor2 (minor2 A 0 p.1) p.2.1 p.2.2 =
      minor2 (minor2 A (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) 0
        (Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1) := by
    simp only [minor2, Matrix.submatrix_submatrix]
    have hfeq : (delIdx 0 p.1 ∘ delIdx p.2.1 p.2.2) =
        (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2) ∘
          delIdx (0 : Fin (M + 2)) (Function.invFun (delIdx (delIdx 0 p.1 p.2.1)
            (delIdx 0 p.1 p.2.2)) p.1)) := by
      apply (StrictMono.range_inj
        ((delIdx_strictMono 0 p.1).comp (delIdx_strictMono p.2.1 p.2.2))
        ((delIdx_strictMono (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)).comp
          (delIdx_strictMono (0 : Fin (M + 2)) (Function.invFun (delIdx (delIdx 0 p.1 p.2.1)
            (delIdx 0 p.1 p.2.2)) p.1)))).mp
      change Set.range (fun a => delIdx 0 p.1 (delIdx p.2.1 p.2.2 a)) =
        Set.range (fun a => delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)
          (delIdx (0 : Fin (M + 2)) (Function.invFun (delIdx (delIdx 0 p.1 p.2.1)
            (delIdx 0 p.1 p.2.2)) p.1) a))
      rw [compRange 0 p.1 p.2.1 p.2.2 h0k (fun h => by rw [h] at hab; omega),
        compRange (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2) (0 : Fin (M + 2)) _ hij h0l]
      rw [delIdx_zero_of_ne _ _ hi0 hj0 hij, hl]
      ext x
      simp only [Set.mem_setOf_eq]
      tauto
    rw [hfeq]
  have h1 := delIdxVal (0 : Fin (M + 4)) p.1 h0k p.2.1
  have h2 := delIdxVal (0 : Fin (M + 4)) p.1 h0k p.2.2
  have h3 := delIdxVal (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2) hij
    (Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1)
  rw [hl] at h3
  have h04 : ((0 : Fin (M + 4)) : ℕ) = 0 := rfl
  rw [h04] at h1 h2
  have hik : delIdx 0 p.1 p.2.1 ≠ p.1 := delIdx_ne_right 0 p.1 h0k p.2.1
  have hjk : delIdx 0 p.1 p.2.2 ≠ p.1 := delIdx_ne_right 0 p.1 h0k p.2.2
  have hmod : ((p.1.val + 1) + (p.2.1.val + p.2.2.val + 1)) % 2 =
      (((delIdx 0 p.1 p.2.1).val + (delIdx 0 p.1 p.2.2).val + 1) +
        ((Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1).val + 1)) % 2 := by
    split_ifs at h1 h2 h3 <;> omega
  have hE : (-1 : R) ^ ((p.1.val + 1) + (p.2.1.val + p.2.2.val + 1)) =
      (-1 : R) ^ (((delIdx 0 p.1 p.2.1).val + (delIdx 0 p.1 p.2.2).val + 1) +
        ((Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1).val + 1)) :=
    neg_one_pow_eq_mod hmod
  have hpows : (-1 : R) ^ (p.1.val + 1) * (-1 : R) ^ (p.2.1.val + p.2.2.val + 1) =
      (-1 : R) ^ ((delIdx 0 p.1 p.2.1).val + (delIdx 0 p.1 p.2.2).val + 1) *
        (-1 : R) ^ ((Function.invFun (delIdx (delIdx 0 p.1 p.2.1)
          (delIdx 0 p.1 p.2.2)) p.1).val + 1) := by
    rw [← pow_add, ← pow_add]
    exact hE
  unfold derivLf derivRf bSummand
  rw [if_pos hab]
  simp only [phiDeriv, itT, if_neg h0l, Fin.val_zero]
  rw [hentryL, hentryR, hmin]
  simp only [Nat.zero_add, Nat.add_zero, hrho]
  generalize pfAux M (minor2 (minor2 A (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) 0
    (Function.invFun (delIdx (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) p.1)) = P
  linear_combination (A 0 p.1 * D (A (delIdx 0 p.1 p.2.1) (delIdx 0 p.1 p.2.2)) * P) * hpows

set_option maxHeartbeats 800000 in
private lemma deriv_step {R : Type*} [CommRing R] (D : R → R) (hD : IsDerivationOn D) (M : ℕ)
    (A : Matrix (Fin (M + 4)) (Fin (M + 4)) R) (hA : IsAnti (M + 4) A)
    (ih : ∀ (B : Matrix (Fin (M + 2)) (Fin (M + 2)) R), IsAnti (M + 2) B →
      D (pfAux (M + 2) B) = derivSum D B) :
    D (pfAux (M + 4) A) = derivSum D A := by
  classical
  have hsK : ∀ (f : Fin (M + 4) → R), (∑ k, f k) = f 0 + ∑ k ∈ sKD, f k := by
    intro f
    have huniv : (Finset.univ : Finset (Fin (M + 4))) = insert 0 sKD := by
      ext k
      simp only [sKD, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and]
      by_cases h0 : k = 0 <;> tauto
    have h1 : (0 : Fin (M + 4)) ∉ sKD := by rw [mem_sKD]; exact not_not.mpr rfl
    rw [huniv, Finset.sum_insert h1]
  have hL0 : itT A (0 : Fin (M + 4)) 0 = 0 := by simp [itT]
  have hDterm : ∀ k ∈ sKD, D (itT A (0 : Fin (M + 4)) k) =
      (-1 : R) ^ (k.val + 1) * D (A 0 k) * pfAux (M + 2) (minor2 A 0 k) +
      (-1 : R) ^ (k.val + 1) * A 0 k * D (pfAux (M + 2) (minor2 A 0 k)) := by
    intro k hk
    have hk0 : k ≠ 0 := (mem_sKD k).mp hk
    have hkval : k.val ≠ 0 := by
      intro h
      exact hk0 (Fin.ext (by simp [h]))
    have hrho : rho (0 : ℕ) k.val = 0 := rho_zero_of_ne hkval
    have hit : itT A (0 : Fin (M + 4)) k =
        (-1 : R) ^ (k.val + 1) * A 0 k * pfAux (M + 2) (minor2 A 0 k) := by
      unfold itT
      rw [if_neg (Ne.symm hk0)]
      simp only [Fin.val_zero]
      rw [hrho]
      simp only [Nat.zero_add, Nat.add_zero]
    rw [hit, hD.2 ((-1 : R) ^ (k.val + 1) * A 0 k) (pfAux (M + 2) (minor2 A 0 k)),
      hD.2 ((-1 : R) ^ (k.val + 1)) (A 0 k), D_neg_one_pow hD]
    ring
  have hDpf : D (pfAux (M + 4) A) =
      (∑ k ∈ sKD, (-1 : R) ^ (k.val + 1) * D (A 0 k) * pfAux (M + 2) (minor2 A 0 k)) +
      (∑ k ∈ sKD, (-1 : R) ^ (k.val + 1) * A 0 k * D (pfAux (M + 2) (minor2 A 0 k))) := by
    rw [row0_itT A hA, D_sum (Finset.univ : Finset (Fin (M + 4))) _ hD, hsK, hL0, D_zero hD, zero_add,
      Finset.sum_congr rfl hDterm, Finset.sum_add_distrib]
  have hb00 : bSummand D A (0 : Fin (M + 4)) 0 = 0 := by simp [bSummand]
  have hT1 : (∑ k ∈ sKD, (-1 : R) ^ (k.val + 1) * D (A 0 k) * pfAux (M + 2) (minor2 A 0 k)) =
      ∑ j : Fin (M + 4), bSummand D A 0 j := by
    rw [hsK (fun j => bSummand D A 0 j), hb00, zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : k ≠ 0 := (mem_sKD k).mp hk
    have hkpos : (0 : ℕ) < k.val := by
      have : k.val ≠ 0 := by intro h; exact hk0 (Fin.ext (by simp [h]))
      omega
    unfold bSummand
    rw [if_pos (show (0 : Fin (M + 4)).val < k.val by simpa using hkpos)]
    simp only [Fin.val_zero, Nat.zero_add]
  have hS2expand : (∑ k ∈ sKD, (-1 : R) ^ (k.val + 1) * A 0 k * D (pfAux (M + 2) (minor2 A 0 k))) =
      ∑ k ∈ sKD, ∑ a : Fin (M + 2), ∑ b : Fin (M + 2), derivLf D A (k, (a, b)) := by
    apply Finset.sum_congr rfl
    intro k _
    have hih := ih (minor2 A 0 k) (isAnti_minor2 A hA 0 k)
    rw [derivSum] at hih
    simp only [derivLf]
    rw [hih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  have hprodL : (∑ k ∈ sKD, ∑ a : Fin (M + 2), ∑ b : Fin (M + 2), derivLf D A (k, (a, b))) =
      ∑ p ∈ sKD ×ˢ ((Finset.univ : Finset (Fin (M + 2))) ×ˢ (Finset.univ : Finset (Fin (M + 2)))),
        derivLf D A p := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_product]
  have hsubL : sLD ⊆ sKD ×ˢ
      ((Finset.univ : Finset (Fin (M + 2))) ×ˢ (Finset.univ : Finset (Fin (M + 2)))) := by
    intro p hp
    obtain ⟨hk0, hab⟩ := (mem_sLD p).mp hp
    exact Finset.mem_product.mpr ⟨mem_sKD p.1 |>.mpr hk0, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  have hLdouble : (∑ p ∈ sKD ×ˢ
      ((Finset.univ : Finset (Fin (M + 2))) ×ˢ (Finset.univ : Finset (Fin (M + 2)))), derivLf D A p) =
      ∑ p ∈ sLD, derivLf D A p := by
    symm
    apply Finset.sum_subset hsubL
    intro p hp hnp
    have hp1 : p.1 ≠ 0 := (mem_sKD p.1).mp (Finset.mem_product.mp hp).1
    have hnab : ¬ p.2.1.val < p.2.2.val := by
      intro hab
      exact hnp ((mem_sLD p).mpr ⟨hp1, hab⟩)
    simp only [derivLf, bSummand, if_neg hnab, mul_zero]
  have hbij : ∑ p ∈ sLD, derivLf D A p = ∑ q ∈ sRD, derivRf D A q := by
    apply Finset.sum_bij' (fun p _ => phiDeriv p) (fun q _ => psiDeriv q)
    · exact fun p hp => phiDeriv_mem p hp
    · exact fun q hq => psiDeriv_mem q hq
    · exact fun p hp => psi_phi_deriv p hp
    · exact fun q hq => phi_psi_deriv q hq
    · exact fun p hp => derivLf_phi_eq_derivRf D A p hp
  have hRf_row : ∀ (i j : Fin (M + 4)), i.val < j.val →
      bSummand D A i j = ∑ l : Fin (M + 2), derivRf D A (i, (j, l)) := by
    intro i j hij
    unfold bSummand
    rw [if_pos hij]
    simp only [derivRf]
    rw [row0_itT (minor2 A i j) (isAnti_minor2 A hA i j)]
    rw [Finset.mul_sum]
  let gR : Fin (M + 4) × (Fin (M + 4) × Fin (M + 2)) → R := fun q =>
    if q.1.val < q.2.1.val then derivRf D A q else 0
  have hgR_sR : ∀ q ∈ sRD, gR q = derivRf D A q := by
    intro q hq
    have hlt : q.1.val < q.2.1.val := ((mem_sRD q).mp hq).2.1
    simp only [gR, if_pos hlt]
  have hgR_prod : (∑ i ∈ sKD, ∑ j : Fin (M + 4), bSummand D A i j) =
      ∑ q ∈ sKD ×ˢ ((Finset.univ : Finset (Fin (M + 4))) ×ˢ
        (Finset.univ : Finset (Fin (M + 2)))), gR q := by
    have hpg : ∑ q ∈ sKD ×ˢ ((Finset.univ : Finset (Fin (M + 4))) ×ˢ
        (Finset.univ : Finset (Fin (M + 2)))), gR q =
        ∑ i ∈ sKD, ∑ j : Fin (M + 4), ∑ l : Fin (M + 2), gR (i, (j, l)) := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_product]
    rw [hpg]
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := (mem_sKD i).mp hi
    apply Finset.sum_congr rfl
    intro j _
    by_cases hlt : i.val < j.val
    · rw [hRf_row i j hlt]
      apply Finset.sum_congr rfl
      intro l _
      simp only [gR, if_pos hlt]
    · unfold bSummand
      rw [if_neg hlt]
      symm
      apply Finset.sum_eq_zero
      intro l _
      simp only [gR, if_neg hlt]
  have hsubR : sRD ⊆ sKD ×ˢ ((Finset.univ : Finset (Fin (M + 4))) ×ˢ
      (Finset.univ : Finset (Fin (M + 2)))) := by
    intro q hq
    have h := (mem_sRD q).mp hq
    exact Finset.mem_product.mpr ⟨mem_sKD q.1 |>.mpr h.1, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  have hgR_sum : (∑ q ∈ sKD ×ˢ ((Finset.univ : Finset (Fin (M + 4))) ×ˢ
      (Finset.univ : Finset (Fin (M + 2)))), gR q) = ∑ q ∈ sRD, derivRf D A q := by
    calc ∑ q ∈ sKD ×ˢ ((Finset.univ : Finset (Fin (M + 4))) ×ˢ
          (Finset.univ : Finset (Fin (M + 2)))), gR q = ∑ q ∈ sRD, gR q := by
          symm
          apply Finset.sum_subset hsubR
          intro q hq hnp
          have hq1 : q.1 ≠ 0 := (mem_sKD q.1).mp (Finset.mem_product.mp hq).1
          by_cases hlt : q.1.val < q.2.1.val
          · have hl0 : q.2.2 = (0 : Fin (M + 2)) := by
              by_contra hl
              exact hnp ((mem_sRD q).mpr ⟨hq1, hlt, hl⟩)
            simp [gR, hlt, hl0, derivRf, itT]
          · simp only [gR, if_neg hlt]
      _ = ∑ q ∈ sRD, derivRf D A q := Finset.sum_congr rfl hgR_sR
  rw [hDpf, hT1, hS2expand, hprodL, hLdouble, hbij, ← hgR_sum, ← hgR_prod, derivSum,
    hsK (fun i => ∑ j : Fin (M + 4), bSummand D A i j)]

private def delIdxAny {n : ℕ} (i j : Fin n) : Fin (n - 2) → Fin n :=
  match n with
  | 0 => fun a => Fin.elim0 a
  | 1 => fun a => Fin.elim0 a
  | _ + 2 => delIdx i j

/-- `minorN A i j` is `A` with rows and columns `i` and `j` deleted (remaining indices in
increasing order), of size `n - 2`. -/
def minorN {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : Matrix (Fin (n - 2)) (Fin (n - 2)) R :=
  A.submatrix (delIdxAny i j) (delIdxAny i j)

private lemma minorN_eq_minor2 {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i j : Fin (m + 2)) :
    minorN A i j = minor2 A i j := rfl

private theorem deriv_pfaffian_aux {R : Type*} [CommRing R] (D : R → R) (hD : IsDerivationOn D) :
    ∀ (m : ℕ) (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R), IsAnti (m + 2) A →
      D (pfAux (m + 2) A) = derivSum D A := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro A hA
    match m with
    | 0 =>
      have h2 : pfAux (0 + 2) A = A 0 1 := pfAux_two A
      rw [h2]
      change D (A 0 1) = ∑ i : Fin 2, ∑ j : Fin 2, bSummand D A i j
      simp only [Fin.sum_univ_two]
      have h00 : bSummand D A (0 : Fin 2) 0 = 0 := by simp [bSummand]
      have h10 : bSummand D A (1 : Fin 2) 0 = 0 := by simp [bSummand]
      have h11 : bSummand D A (1 : Fin 2) 1 = 0 := by simp [bSummand]
      have h01 : bSummand D A (0 : Fin 2) 1 = D (A 0 1) := by
        unfold bSummand
        rw [if_pos (show ((0 : Fin 2) : ℕ) < ((1 : Fin 2) : ℕ) by decide)]
        rw [pfAux]
        simp only [Fin.val_zero, Fin.val_one, Nat.zero_add]
        ring
      rw [h00, h10, h11, h01]
      ring
    | 1 =>
      have h3 : pfAux (1 + 2) A = 0 := pfAux_three A
      rw [h3, D_zero hD]
      symm
      unfold derivSum
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      unfold bSummand
      by_cases h : (i : ℕ) < (j : ℕ)
      · rw [if_pos h]
        have hp1 : pfAux 1 (minor2 A i j) = 0 := by rw [pfAux]
        rw [hp1]
        ring
      · rw [if_neg h]
    | M + 2 =>
        exact deriv_step D hD M A hA (by
          intro B hB
          exact IH M (by omega) B hB)

end DerivFixAux

section DerivFixPublic

open DerivFixAux

/-- 15. Theorem: for any commutative ring `R`, any derivation `D` on `R` (additive and
satisfying the Leibniz product rule, `DerivFixAux.IsDerivationOn`), and any `n`-square matrix `A`
over `R`, `D (det A) = tr (adj A · D_c(A))`, where `D_c` applies `D` entrywise
(`A.map D`). Unlike `IsDerivation` over `ℚ` (where every derivation vanishes), over a general
commutative ring `D` need not be zero. The column-replacement form
`D (det A) = ∑ ℓ, det (A.updateCol ℓ (fun i => D (A i ℓ)))` is proved right below. -/
theorem deriv_det {R : Type*} [CommRing R] (D : R → R) (hD : IsDerivationOn D)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    D (Matrix.det A) = (Matrix.adjugate A * A.map D).trace :=
  deriv_det_trace D hD n A

/-- Column-replacement form of item 15: `D (det A) = ∑_{ℓ} det (D_ℓ A)`, where `D_ℓ A` is `A` with
column `ℓ` replaced by `D` applied entrywise (0-based index `ℓ` corresponds to book's 1-based `ℓ + 1`). -/
theorem deriv_det_cols {R : Type*} [CommRing R] (D : R → R) (hD : IsDerivationOn D)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    D (Matrix.det A) =
      ∑ ℓ : Fin n, (A.updateCol ℓ (fun i => D (A i ℓ))).det :=
  D_col_form D hD n A

/-- 16. Theorem: for any commutative ring `R`, any derivation `D` on `R` and any antisymmetric
`n`-square matrix `A` over `R`, `D (pf A) = ∑_{1 ≤ i < j ≤ n} (-1)^{i+j-1} D([A]_{i,j}) pf(A({i,j}|{i,j}))`.
Written with 0-based indices `i, j : Fin n`, the sum is over `i < j` with coefficient
`(-1)^{i+j+1}` (equal to the book's 1-based `(-1)^{i+j-1}`) and minor `DerivFixAux.minorN A i j`
deleting rows and columns `i, j`; `pf` is the recursive Pfaffian `DerivFixAux.pfAux` (identical to
the recursion for `pfR`). No parity hypothesis is needed: for odd `n` both sides vanish. -/
theorem deriv_pfaffian {R : Type*} [CommRing R] (D : R → R) (hD : IsDerivationOn D)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A j i = -A i j) :
    D (pfAux n A) = ∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) < (j : ℕ) then
        (-1 : R) ^ ((i : ℕ) + (j : ℕ) + 1) * D (A i j) *
          pfAux (n - 2) (minorN A i j)
      else 0 := by
  classical
  match n with
  | 0 =>
      rw [show pfAux 0 A = 1 from by rw [pfAux], D_one hD]
      simp
  | 1 =>
      rw [show pfAux 1 A = 0 from by rw [pfAux], D_zero hD]
      symm
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      have h : ¬ (i : ℕ) < (j : ℕ) := by have hi := i.isLt; omega
      rw [if_neg h]
  | m + 2 =>
      have hA : IsAnti (m + 2) A :=
        ⟨hdiag, fun i j => by rw [hskew i j]; ring⟩
      have h := deriv_pfaffian_aux D hD m A hA
      rw [derivSum] at h
      exact h

/-- Concrete non-vacuity witness for Item 15: `D = Polynomial.derivative` (`d/dx` over `ℚ`). -/
theorem deriv_det_polynomial (n : ℕ) (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)) :
    (Polynomial.derivative : Polynomial ℚ → Polynomial ℚ) (Matrix.det A) =
      (Matrix.adjugate A * A.map (Polynomial.derivative : Polynomial ℚ → Polynomial ℚ)).trace := by
  apply deriv_det (Polynomial.derivative : Polynomial ℚ → Polynomial ℚ)
  exact ⟨fun x y => Polynomial.derivative_add, fun x y => Polynomial.derivative_mul⟩

/-- Concrete `d/dx` column-replacement form for Item 15. -/
theorem deriv_det_cols_polynomial (n : ℕ) (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)) :
    (Polynomial.derivative : Polynomial ℚ → Polynomial ℚ) (Matrix.det A) =
      ∑ ℓ : Fin n, (A.updateCol ℓ (fun i => Polynomial.derivative (A i ℓ))).det := by
  apply deriv_det_cols (Polynomial.derivative : Polynomial ℚ → Polynomial ℚ)
  exact ⟨fun x y => Polynomial.derivative_add, fun x y => Polynomial.derivative_mul⟩

/-- Concrete non-vacuity witness for Item 16: `D = Polynomial.derivative` on skew-symmetric
polynomial matrices (2 is invertible in `Polynomial ℚ`, so diagonal entries vanish). -/
theorem deriv_pfaffian_polynomial (n : ℕ) (A : Matrix (Fin n) (Fin n) (Polynomial ℚ))
    (hskew : ∀ i j, A j i = -A i j) :
    (Polynomial.derivative : Polynomial ℚ → Polynomial ℚ) (pfAux n A) = ∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) < (j : ℕ) then
        (-1 : Polynomial ℚ) ^ ((i : ℕ) + (j : ℕ) + 1) *
          (Polynomial.derivative : Polynomial ℚ → Polynomial ℚ) (A i j) *
          pfAux (n - 2) (minorN A i j)
      else 0 := by
  have hdiag : ∀ i, A i i = 0 := by
    intro i
    have h := hskew i i
    have h2 : A i i + A i i = 0 := by linear_combination h
    have hmul : (2 : Polynomial ℚ) * A i i = 0 := by rw [two_mul]; exact h2
    rcases mul_eq_zero.mp hmul with h2z | hx
    · exact absurd h2z (by norm_num)
    · exact hx
  apply deriv_pfaffian (Polynomial.derivative : Polynomial ℚ → Polynomial ℚ) _ n A hdiag hskew
  exact ⟨fun x y => Polynomial.derivative_add, fun x y => Polynomial.derivative_mul⟩

end DerivFixPublic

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

/-- Item 17 (continued): for `n ≥ 2` there are `n`-square `A`, `B` with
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

/-- 18. Example: for `n ≥ 1` and an `n`-square matrix `A` over `ℚ` (the book's number
field), there exists a **nonzero** `n`-square matrix `B` with
`A B = det(A) · Iₙ = B A`.

If `det A ≠ 0`, take `B = adj A`, which is nonzero because `A (adj A) = det(A) Iₙ ≠ 0`.
If `det A = 0`, take nonzero right- and left-kernel vectors `u`, `v` (`A u = 0`,
`vᵀ A = 0`) and set `B = u vᵀ`: then `B ≠ 0` and `A B = B A = 0 = det(A) Iₙ`. -/
theorem exists_mul_eq_det_smul (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℚ) :
    ∃ B : Matrix (Fin n) (Fin n) ℚ,
      B ≠ 0 ∧ A * B = Matrix.det A • 1 ∧ B * A = Matrix.det A • 1 := by
  by_cases hdet : Matrix.det A = 0
  · obtain ⟨u, hu, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨v, hv, hvA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    refine ⟨Matrix.vecMulVec u v, ?_, ?_, ?_⟩
    · intro hB
      have hui : ∃ i, u i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hu (funext h)
      have hvi : ∃ j, v j ≠ 0 := by
        by_contra h
        push_neg at h
        exact hv (funext h)
      obtain ⟨i, hi⟩ := hui
      obtain ⟨j, hj⟩ := hvi
      have hBij : Matrix.vecMulVec u v i j = 0 := by rw [hB]; rfl
      rw [Matrix.vecMulVec_apply] at hBij
      exact mul_ne_zero hi hj hBij
    · ext i j
      rw [hdet, zero_smul, Matrix.zero_apply, Matrix.mul_apply]
      have hcol : ∑ k, A i k * u k = 0 := congrFun hAu i
      simp only [Matrix.vecMulVec_apply, ← mul_assoc]
      rw [← Finset.sum_mul, hcol, zero_mul]
    · ext i j
      rw [hdet, zero_smul, Matrix.zero_apply, Matrix.mul_apply]
      have hrow : ∑ k, v k * A k j = 0 := congrFun hvA j
      simp only [Matrix.vecMulVec_apply, mul_assoc]
      rw [← Finset.mul_sum, hrow, mul_zero]
  · refine ⟨A.adjugate, ?_, ?_, ?_⟩
    · intro hB
      have h1 : Matrix.det A • (1 : Matrix (Fin n) (Fin n) ℚ) = 0 := by
        rw [← Matrix.mul_adjugate A, hB, Matrix.mul_zero]
      have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M ⟨0, by omega⟩ ⟨0, by omega⟩) h1
      simp [Matrix.one_apply] at h00
      exact hdet h00
    · rw [Matrix.mul_adjugate]
    · rw [Matrix.adjugate_mul]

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

/- Helper: entry matrix decomposition for single entries. -/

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


private noncomputable def qMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun k l => (if (k:ℕ) = (l:ℕ) then 1 else 0) - (if (k:ℕ) = (l:ℕ) + 1 then 1 else 0)
    + (if (k:ℕ) = 0 ∧ (l:ℕ) + 1 = n then Complex.I else 0)

set_option maxHeartbeats 800000 in
private lemma contractMatrix_eq_qMatrix (n : ℕ) (hn : 2 ≤ n) :
    (contractMatrix n) = qMatrix n := by
  have hsum1 : ∀ (F : Fin n → ℂ) (a : Fin n),
      (∀ j, j ≠ a → F j = 0) → ∑ j, F j = F a := by
    intro F a hF
    calc ∑ j : Fin n, F j = ∑ j ∈ ({a} : Finset (Fin n)), F j :=
          (Finset.sum_subset (Finset.subset_univ _) (by
            intro x _ hx
            simp only [Finset.mem_singleton] at hx
            exact hF x hx)).symm
      _ = F a := Finset.sum_singleton _ _
  have hsum2 : ∀ (F : Fin n → ℂ) (a b : Fin n), a ≠ b →
      (∀ j, j ≠ a → j ≠ b → F j = 0) → ∑ j, F j = F a + F b := by
    intro F a b hab hF
    rw [← Finset.sum_pair hab]
    exact (Finset.sum_subset (Finset.subset_univ _) (by
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hF x hx.1 hx.2)).symm
  -- Step 1: first block product (indices 0 .. m-1)
  have hB1 : ∀ m, m ≤ n - 1 → (((List.range m).map (stepMatrix n)).prod) =
      fun k l : Fin n => (if (k:ℕ) = (l:ℕ) then 1 else 0)
        - (if (k:ℕ) = (l:ℕ) + 1 ∧ (l:ℕ) < m then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      funext k l
      rw [List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply]
      by_cases h : (k:ℕ) = (l:ℕ)
      · have h' : k = l := Fin.ext h
        simp [h, h']
      · have h' : ¬ k = l := fun hh => h (congrArg Fin.val hh)
        simp [h, h']
    | succ m ih =>
      intro hm
      have hm' : m ≤ n - 1 := by omega
      rw [List.range_succ, List.map_append, List.prod_append, ih hm']
      rw [show (List.map (stepMatrix n) [m]) = [stepMatrix n m] from rfl]
      rw [List.prod_cons, List.prod_nil, mul_one]
      set P : Matrix (Fin n) (Fin n) ℂ :=
        fun k l => (if (k:ℕ) = (l:ℕ) then 1 else 0)
          - (if (k:ℕ) = (l:ℕ) + 1 ∧ (l:ℕ) < m then 1 else 0) with hP
      have hPkl : ∀ a b : Fin n, P a b = (if (a:ℕ) = (b:ℕ) then 1 else 0)
          - (if (a:ℕ) = (b:ℕ) + 1 ∧ (b:ℕ) < m then 1 else 0) := fun a b => by rw [hP]
      have hsm : ∀ a b : Fin n, stepMatrix n m a b =
          (if (a:ℕ) = (b:ℕ) then 1 else 0) - (if (a:ℕ) = m + 1 ∧ (b:ℕ) = m then 1 else 0) := by
        intro a b
        have h : stepMatrix n m a b =
            (if (a:ℕ) = m + 1 ∧ (b:ℕ) = m then (-1:ℂ) else if a = b then 1 else 0) := by
          unfold stepMatrix
          rw [if_pos (by omega : m + 1 < n)]
        rw [h]
        by_cases hsub : (a:ℕ) = m + 1 ∧ (b:ℕ) = m
        · have hab : (a:ℕ) ≠ (b:ℕ) := by omega
          have hab' : ¬ a = b := fun hh => hab (congrArg Fin.val hh)
          simp only [if_pos hsub, if_neg hab, if_neg hab']
          ring
        · by_cases hab : (a:ℕ) = (b:ℕ)
          · have hab' : a = b := Fin.ext hab
            simp only [if_neg hsub, if_pos hab', if_pos hab]
            ring
          · have hab' : ¬ a = b := fun hh => hab (congrArg Fin.val hh)
            simp only [if_neg hsub, if_neg hab', if_neg hab]
            ring
      funext k l
      rw [Matrix.mul_apply]
      by_cases hlm : (l:ℕ) = m + 1
      · have hsum : ∑ j : Fin n, P k j * stepMatrix n m j l
            = P k l * stepMatrix n m l l := by
          apply hsum1
          intro j hj
          have h1 : (j:ℕ) ≠ (l:ℕ) := fun h => hj (Fin.ext h)
          have h2 : (j:ℕ) ≠ m + 1 := by omega
          rw [hsm]
          have hsub : ¬ ((j:ℕ) = m + 1 ∧ (l:ℕ) = m) := fun hh => h2 hh.1
          simp only [if_neg h1, if_neg hsub, sub_zero, mul_zero]
        rw [hsum, hPkl, hsm]
        have h1 : ¬ ((l:ℕ) = m + 1 ∧ (l:ℕ) = m) := by omega
        simp only [if_pos rfl, if_neg h1, sub_zero, mul_one]
        split_ifs <;> first | (exfalso; omega) | ring
      · set b : Fin n := ⟨m + 1, by omega⟩ with hb_def
        have hb : (b:ℕ) = m + 1 := rfl
        have hne : l ≠ b := by
          intro h
          exact hlm (congrArg Fin.val h)
        have hsum : ∑ j : Fin n, P k j * stepMatrix n m j l
            = P k l * stepMatrix n m l l + P k b * stepMatrix n m b l := by
          apply hsum2 _ l b hne
          intro j hj1 hj2
          have h1 : (j:ℕ) ≠ (l:ℕ) := fun h => hj1 (Fin.ext h)
          have h2 : (j:ℕ) ≠ m + 1 := fun h => hj2 (Fin.ext (by rw [h, hb]))
          rw [hsm]
          have hsub : ¬ ((j:ℕ) = m + 1 ∧ (l:ℕ) = m) := fun hh => h2 hh.1
          simp only [if_neg h1, if_neg hsub, sub_zero, mul_zero]
        rw [hsum, hPkl, hPkl, hsm, hsm]
        simp only [hb, if_pos rfl]
        have hf : ¬ ((m:ℕ) + 1 < m) := by omega
        have hf2 : ¬ ((l:ℕ) = m + 1 ∧ (l:ℕ) = m) := by omega
        simp only [if_pos rfl, if_neg hf, if_neg hf2, true_and, and_true, and_false, if_false, sub_zero, mul_one]
        split_ifs <;> first | (exfalso; omega) | ring
  -- Step 2: middle block product
  have hMid : ∀ m, m ≤ n - 1 →
      ((List.range m).map (fun v => stepMatrix n (v + n))).prod =
      fun k l : Fin n => (if (k:ℕ) = (l:ℕ) then 1 else 0)
        + (if (k:ℕ) < m ∧ (l:ℕ) + 1 = n then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      funext k l
      rw [List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply]
      by_cases h : (k:ℕ) = (l:ℕ)
      · have h' : k = l := Fin.ext h
        simp [h, h']
      · have h' : ¬ k = l := fun hh => h (congrArg Fin.val hh)
        simp [h, h']
    | succ m ih =>
      intro hm
      have hm' : m ≤ n - 1 := by omega
      rw [List.range_succ, List.map_append, List.prod_append, ih hm']
      rw [show (List.map (fun v => stepMatrix n (v + n)) [m]) = [stepMatrix n (m + n)] from rfl]
      rw [List.prod_cons, List.prod_nil, mul_one]
      set P : Matrix (Fin n) (Fin n) ℂ :=
        fun k l => (if (k:ℕ) = (l:ℕ) then 1 else 0)
          + (if (k:ℕ) < m ∧ (l:ℕ) + 1 = n then 1 else 0) with hP
      have hPkl : ∀ a b : Fin n, P a b = (if (a:ℕ) = (b:ℕ) then 1 else 0)
          + (if (a:ℕ) < m ∧ (b:ℕ) + 1 = n then 1 else 0) := fun a b => by rw [hP]
      have hsm : ∀ a b : Fin n, stepMatrix n (m + n) a b =
          (if (a:ℕ) = (b:ℕ) then 1 else 0) + (if (a:ℕ) = m ∧ (b:ℕ) + 1 = n then 1 else 0) := by
        intro a b
        have h1 : ¬ (m + n + 1 < n) := by omega
        have h2 : ¬ (m + n + 1 = n) := by omega
        have h3 : m + n + 1 < 2 * n := by omega
        have h : stepMatrix n (m + n) a b =
            (if (a:ℕ) = m + n - n ∧ (b:ℕ) + 1 = n then (1:ℂ) else if a = b then 1 else 0) := by
          unfold stepMatrix
          rw [if_neg h1, if_neg h2, if_pos h3]
        rw [h]
        have hmn : m + n - n = m := by omega
        simp only [hmn]
        by_cases hsub : (a:ℕ) = m ∧ (b:ℕ) + 1 = n
        · have hab : (a:ℕ) ≠ (b:ℕ) := by omega
          have hab' : ¬ a = b := fun hh => hab (congrArg Fin.val hh)
          simp only [if_pos hsub, if_neg hab, if_neg hab']
          ring
        · by_cases hab : (a:ℕ) = (b:ℕ)
          · have hab' : a = b := Fin.ext hab
            simp only [if_neg hsub, if_pos hab', if_pos hab]
            ring
          · have hab' : ¬ a = b := fun hh => hab (congrArg Fin.val hh)
            simp only [if_neg hsub, if_neg hab', if_neg hab]
            ring
      funext k l
      rw [Matrix.mul_apply]
      -- column l of stepMatrix n (m+n) has support {l, ⟨m, _⟩}
      by_cases hlm : (l:ℕ) = m
      · have hsum : ∑ j : Fin n, P k j * stepMatrix n (m + n) j l
            = P k l * stepMatrix n (m + n) l l := by
          apply hsum1
          intro j hj
          have h1 : (j:ℕ) ≠ (l:ℕ) := fun h => hj (Fin.ext h)
          have h2 : (j:ℕ) ≠ m := by omega
          rw [hsm]
          have hsub : ¬ ((j:ℕ) = m ∧ (l:ℕ) + 1 = n) := fun hh => h2 hh.1
          simp only [if_neg h1, if_neg hsub, add_zero, mul_zero]
        rw [hsum, hPkl, hsm]
        have h1 : ¬ ((m:ℕ) + 1 = m) := by omega
        have h2 : ¬ ((m:ℕ) < m) := by omega
        simp only [if_pos rfl, if_neg h1, if_neg h2, add_zero, one_mul]
        split_ifs <;> first | (exfalso; omega) | ring
      · set b : Fin n := ⟨m, by omega⟩ with hb_def
        have hb : (b:ℕ) = m := rfl
        have hne : l ≠ b := by
          intro h
          exact hlm (congrArg Fin.val h)
        have hsum : ∑ j : Fin n, P k j * stepMatrix n (m + n) j l
            = P k l * stepMatrix n (m + n) l l + P k b * stepMatrix n (m + n) b l := by
          apply hsum2 _ l b hne
          intro j hj1 hj2
          have h1 : (j:ℕ) ≠ (l:ℕ) := fun h => hj1 (Fin.ext h)
          have h2 : (j:ℕ) ≠ m := fun h => hj2 (Fin.ext (by rw [h, hb]))
          rw [hsm]
          have hsub : ¬ ((j:ℕ) = m ∧ (l:ℕ) + 1 = n) := fun hh => h2 hh.1
          simp only [if_neg h1, if_neg hsub, add_zero, mul_zero]
        rw [hsum, hPkl, hPkl, hsm, hsm]
        simp only [hb, if_pos rfl]
        have hfalse : ¬ ((m:ℕ) = m + 1 ∧ (l:ℕ) + 1 = n) := by omega
        simp only [if_neg hfalse, true_and, and_true, add_zero]
        split_ifs <;> first | (exfalso; omega) | ring
  -- Clean B1 at m = n - 1
  have hB1c : (((List.range (n-1)).map (stepMatrix n)).prod) =
      fun k l : Fin n => (if (k:ℕ) = (l:ℕ) then 1 else 0) - (if (k:ℕ) = (l:ℕ) + 1 then 1 else 0) := by
    funext k l
    rw [hB1 (n - 1) le_rfl]
    have hiff : ((k:ℕ) = (l:ℕ) + 1 ∧ (l:ℕ) < n - 1) ↔ ((k:ℕ) = (l:ℕ) + 1) := by
      have hk := k.isLt
      omega
    simp only [hiff]
  set B1 := ((List.range (n-1)).map (stepMatrix n)).prod with hB1def
  have hB1e : ∀ k l : Fin n, B1 k l =
      (if (k:ℕ) = (l:ℕ) then 1 else 0) - (if (k:ℕ) = (l:ℕ) + 1 then 1 else 0) := by
    intro k l
    rw [hB1c]
  have hMidc : ((List.range (n-1)).map (fun v => stepMatrix n (v + n))).prod =
      fun k l : Fin n => (if (k:ℕ) = (l:ℕ) then 1 else 0)
        + (if (k:ℕ) < n - 1 ∧ (l:ℕ) + 1 = n then 1 else 0) := hMid (n - 1) le_rfl
  -- D1 diagonal entries
  have hD1 : ∀ a b : Fin n, stepMatrix n (n - 1) a b =
      if a = b then (if (a:ℕ) + 1 = n then 1 - Complex.I else 1) else 0 := by
    intro a b
    unfold stepMatrix
    rw [if_neg (by omega : ¬ n - 1 + 1 < n), if_pos (by omega : n - 1 + 1 = n)]
  -- D2 diagonal entries
  have hD2 : ∀ a b : Fin n, stepMatrix n (2 * n - 1) a b =
      if a = b then (if (a:ℕ) + 1 = n then Complex.I else 1) else 0 := by
    intro a b
    unfold stepMatrix
    rw [if_neg (by omega : ¬ 2 * n - 1 + 1 < n), if_neg (by omega : ¬ 2 * n - 1 + 1 = n),
      if_neg (by omega : ¬ 2 * n - 1 + 1 < 2 * n)]
  have hlist : List.range (2 * n) =
      List.range (n - 1) ++ ([n - 1] ++ ((List.range (n - 1)).map (fun v => v + n) ++ [2 * n - 1])) := by
    have hfun : (fun x => (n - 1) + (1 + x)) = (fun v => v + n) := by
      funext x
      omega
    have hn0 : (n - 1) + 0 = n - 1 := by omega
    have hlast : (n - 1) + (1 + (n - 1)) = 2 * n - 1 := by omega
    have hlast2 : n - 1 + (1 + (n - 1 + 1)) - 1 = 2 * n - 1 := by omega
    have e1 : 2 * n = (n - 1) + (1 + ((n - 1) + 1)) := by omega
    have hr1 : List.range 1 = [0] := rfl
    rw [e1, List.range_add, List.range_add, hr1, List.range_succ (n := n - 1)]
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_singleton, List.append_assoc,
      hfun, hn0, hlast, hlast2]
  set X : Matrix (Fin n) (Fin n) ℂ := ((List.range (n-1)).map (fun v => stepMatrix n (v + n))).prod *
      stepMatrix n (2 * n - 1) with hXdef
  clear_value X
  have hXe : ∀ k l : Fin n, X k l =
      if (l:ℕ) + 1 = n then Complex.I else (if (k:ℕ) = (l:ℕ) then 1 else 0) := by
    intro k l
    rw [hXdef, Matrix.mul_apply]
    have hsum : ∑ j : Fin n,
        ((List.range (n-1)).map (fun v => stepMatrix n (v + n))).prod k j * stepMatrix n (2 * n - 1) j l
        = ((List.range (n-1)).map (fun v => stepMatrix n (v + n))).prod k l * stepMatrix n (2 * n - 1) l l := by
      apply hsum1
      intro j hj
      rw [hD2, if_neg hj]
      ring
    rw [hsum, hD2, hMidc]
    have hDl : (if l = l then (if (l:ℕ) + 1 = n then Complex.I else 1) else 0)
        = (if (l:ℕ) + 1 = n then Complex.I else 1) := by simp
    rw [hDl]
    dsimp only
    clear hB1c hMidc hXdef hB1 hMid hD1 hD2 hB1e hsum1 hsum2 hsum
    rcases eq_or_ne ((l:ℕ) + 1) n with hl | hl
    · rcases eq_or_ne ((k:ℕ)) ((l:ℕ)) with hkl | hkl
      · have hlt : ¬ (k:ℕ) < n - 1 := by omega
        have hcond : ¬ ((k:ℕ) < n - 1 ∧ (l:ℕ) + 1 = n) := fun hh => hlt hh.1
        simp only [if_pos hl, if_pos hkl, if_neg hcond, add_zero, one_mul]
      · have hlt : (k:ℕ) < n - 1 := by omega
        have hcond : (k:ℕ) < n - 1 ∧ (l:ℕ) + 1 = n := ⟨hlt, hl⟩
        simp only [if_pos hl, if_neg hkl, if_pos hcond, zero_add, one_mul]
    · simp [hl]
  set Y : Matrix (Fin n) (Fin n) ℂ := stepMatrix n (n - 1) * X with hYdef
  clear_value Y
  have hYe : ∀ k l : Fin n, Y k l =
      if (l:ℕ) + 1 = n then
        (if (k:ℕ) + 1 = n then (1 - Complex.I) * Complex.I else Complex.I)
      else (if (k:ℕ) = (l:ℕ) then 1 else 0) := by
    intro k l
    rw [hYdef, Matrix.mul_apply]
    have hsum : ∑ j : Fin n, stepMatrix n (n - 1) k j * X j l
        = stepMatrix n (n - 1) k k * X k l := by
      apply hsum1
      intro j hj
      rw [hD1, if_neg (fun h => hj h.symm)]
      ring
    rw [hsum, hD1, if_pos (rfl : k = k), hXe]
    by_cases hl : (l:ℕ) + 1 = n
    · simp [hl]
    · by_cases hkl : (k:ℕ) = (l:ℕ)
      · have hk1 : ¬ (k:ℕ) + 1 = n := by omega
        simp [hl, hkl, hk1]
      · simp [hl, hkl]
  have hQeq : (contractMatrix n) = B1 * Y := by
    rw [hYdef, hXdef, hB1def, contractMatrix, hlist]
    simp only [List.map_append, List.map_map, List.map_singleton, List.map_cons, List.map_nil,
      Function.comp_def, List.prod_append, List.prod_singleton, List.prod_cons, List.prod_nil,
      one_mul, mul_one, mul_assoc]
  rw [hQeq]
  funext k l
  rw [Matrix.mul_apply]
  have hk := k.isLt
  by_cases hl : (l:ℕ) + 1 = n
  · have hYl : ∀ j : Fin n, Y j l =
        if (j:ℕ) + 1 = n then (1 - Complex.I) * Complex.I else Complex.I := by
      intro j
      rw [hYe, if_pos hl]
    simp_rw [hYl]
    by_cases hk0 : (k:ℕ) = 0
    · trans B1 k k * (if (k:ℕ) + 1 = n then (1 - Complex.I) * Complex.I else Complex.I)
      · apply hsum1
        intro j hj
        have h1 : (k:ℕ) ≠ (j:ℕ) := by omega
        have h2 : ¬ ((k:ℕ) = (j:ℕ) + 1) := by omega
        simp [hB1e, h1, h2]
      · have hBk : B1 k k = 1 := by
          rw [hB1e, if_pos (rfl : (k:ℕ) = (k:ℕ)), if_neg (by omega : ¬ (k:ℕ) = (k:ℕ) + 1)]
          ring
        rw [hBk, one_mul, if_neg (by omega : ¬ (k:ℕ) + 1 = n)]
        have hkl : (k:ℕ) ≠ (l:ℕ) := by omega
        have hkl1 : ¬ ((k:ℕ) = (l:ℕ) + 1) := by omega
        have hc : (k:ℕ) = 0 ∧ (l:ℕ) + 1 = n := ⟨hk0, hl⟩
        simp only [qMatrix, if_neg hkl, if_neg hkl1, if_pos hc]
        ring
    · set p : Fin n := ⟨(k:ℕ) - 1, by omega⟩ with hp_def
      have hp : (p:ℕ) = (k:ℕ) - 1 := rfl
      have hkp : k ≠ p := by
        intro h
        have h' := congrArg Fin.val h
        rw [hp] at h'
        omega
      trans B1 k k * (if (k:ℕ) + 1 = n then (1 - Complex.I) * Complex.I else Complex.I)
          + B1 k p * (if (p:ℕ) + 1 = n then (1 - Complex.I) * Complex.I else Complex.I)
      · apply hsum2 _ k p hkp
        intro j hj1 hj2
        have h1 : (k:ℕ) ≠ (j:ℕ) := fun h => hj1 (Fin.ext (by omega))
        have h2 : ¬ ((k:ℕ) = (j:ℕ) + 1) := fun h => hj2 (Fin.ext (by rw [hp]; omega))
        have hBkj : B1 k j = 0 := by
          rw [hB1e, if_neg h1, if_neg h2]
          ring
        rw [hBkj, zero_mul]
      · have hBk : B1 k k = 1 := by
          rw [hB1e, if_pos (rfl : (k:ℕ) = (k:ℕ)), if_neg (by omega : ¬ (k:ℕ) = (k:ℕ) + 1)]
          ring
        have hBp : B1 k p = -1 := by
          rw [hB1e, if_neg (by omega : ¬ (k:ℕ) = (p:ℕ)),
            if_pos (by rw [hp]; omega : (k:ℕ) = (p:ℕ) + 1)]
          ring
        rw [hBk, hBp, hp, one_mul, neg_one_mul, if_neg (by omega : ¬ ((k:ℕ) - 1) + 1 = n)]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have hkl1 : ¬ ((k:ℕ) = (l:ℕ) + 1) := by omega
        by_cases hkk : (k:ℕ) + 1 = n
        · have hkl2 : k = l := by apply Fin.ext; omega
          have hkl : (k:ℕ) = (l:ℕ) := congrArg Fin.val hkl2
          have hc : ¬ ((k:ℕ) = 0 ∧ (l:ℕ) + 1 = n) := by rintro ⟨hh, _⟩; omega
          rw [if_pos hkk]
          simp only [qMatrix, if_pos hkl, if_neg hkl1, if_neg hc]
          linear_combination -hI
        · have hkl : (k:ℕ) ≠ (l:ℕ) := by omega
          have hc : ¬ ((k:ℕ) = 0 ∧ (l:ℕ) + 1 = n) := by rintro ⟨hh, _⟩; omega
          rw [if_neg hkk]
          simp only [qMatrix, if_neg hkl, if_neg hkl1, if_neg hc]
          ring
  · have hYnl : ∀ j : Fin n, Y j l = (if (j:ℕ) = (l:ℕ) then (1:ℂ) else 0) := by
      intro j
      rw [hYe, if_neg hl]
    simp_rw [hYnl]
    trans B1 k l * (if (l:ℕ) = (l:ℕ) then (1:ℂ) else 0)
    · apply hsum1
      intro j hj
      have h1 : ¬ ((j:ℕ) = (l:ℕ)) := fun h => hj (Fin.ext h)
      rw [if_neg h1]
      ring
    · rw [hB1e]
      have h2 : (l:ℕ) = (l:ℕ) := rfl
      rw [if_pos h2, mul_one]
      have hc : ¬ ((k:ℕ) = 0 ∧ (l:ℕ) + 1 = n) := fun hh => hl hh.2
      simp only [qMatrix, if_neg hc, add_zero]

set_option maxHeartbeats 800000 in
private lemma hMatrix_det_ne_zero (n : ℕ) (hn : 3 ≤ n) :
    (hMatrix n).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  have hsum_erase2 : ∀ (f : Fin n → ℝ) (k a b : Fin n), a ≠ b → a ≠ k → b ≠ k →
      (∀ j, j ≠ k → j ≠ a → j ≠ b → f j = 0) →
      ∑ j ∈ Finset.univ.erase k, f j = f a + f b := by
    intro f k a b hab hak hbk hzero
    have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ.erase k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rcases hx with h | h <;> subst h <;> assumption
    calc ∑ j ∈ Finset.univ.erase k, f j = ∑ j ∈ ({a, b} : Finset (Fin n)), f j :=
          (Finset.sum_subset hsub (by
            intro x hx hxs
            have hxk : x ≠ k := by simpa using hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxs
            exact hzero x hxk hxs.1 hxs.2)).symm
      _ = f a + f b := Finset.sum_pair hab
  have hH_entry : ∀ k l : Fin n, hMatrix n k l =
      if (k:ℕ) = (l:ℕ) then
        (if (k:ℕ) + 1 < n then -2 * ((k : ℂ) + 1) - Complex.I * (2 * ((k : ℕ) + 1) + 2)
         else -2 * (n : ℂ) + Complex.I * 2)
      else if ((k : ℕ) = 0 ∧ (l : ℕ) + 1 = n) ∨ ((l : ℕ) = 0 ∧ (k : ℕ) + 1 = n) then
        1 - Complex.I
      else if (k : ℕ) + 1 = (l : ℕ) ∨ (l : ℕ) + 1 = (k : ℕ) then
        ((max (k : ℕ) (l : ℕ)) + 1 : ℂ) + Complex.I * ((max (k : ℕ) (l : ℕ)) + 1)
      else 0 := by
    intro k l
    simp only [hMatrix, Fin.ext_iff]
  have hnorm_c : ∀ c : ℕ, ‖((c : ℂ)) + Complex.I * ((c : ℂ))‖ = Real.sqrt 2 * (c : ℝ) := by
    intro c
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : (((c : ℂ)) + Complex.I * ((c : ℂ))).re = (c : ℝ) := by simp
    have him : (((c : ℂ)) + Complex.I * ((c : ℂ))).im = (c : ℝ) := by simp
    rw [hre, him]
    have hc : (0:ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    calc Real.sqrt ((c : ℝ) ^ 2 + (c : ℝ) ^ 2) = Real.sqrt (2 * (c : ℝ) ^ 2) := by congr 1; ring
      _ = Real.sqrt 2 * Real.sqrt ((c : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (c : ℝ) := by rw [Real.sqrt_sq hc]
  have hnorm_corn : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  intro k
  have hk := k.isLt
  have hn' : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  by_cases hk0 : (k:ℕ) = 0
  · -- Row 0
    set a : Fin n := (⟨1, by omega⟩ : Fin n) with ha_def
    set b : Fin n := (⟨n - 1, by omega⟩ : Fin n) with hb_def
    have ha : (a:ℕ) = 1 := rfl
    have hb : (b:ℕ) = n - 1 := rfl
    have hab : a ≠ b := by
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_mk] at h'
      omega
    have hak : a ≠ k := by intro h; have h' := congrArg Fin.val h; simp only [Fin.val_mk] at h'; omega
    have hbk : b ≠ k := by intro h; have h' := congrArg Fin.val h; simp only [Fin.val_mk] at h'; omega
    rw [hsum_erase2 _ k a b hab hak hbk (by
      intro j hjk hja hjb
      rw [hH_entry]
      simp only [if_neg (by omega : ¬ (k:ℕ) = (j:ℕ))]
      have hja' : ¬ ((k:ℕ) = 0 ∧ (j:ℕ) + 1 = n) := by rintro ⟨_, hh⟩; omega
      have hjb' : ¬ ((j:ℕ) = 0 ∧ (k:ℕ) + 1 = n) := by omega
      have hcorn : ¬ (((k:ℕ) = 0 ∧ (j:ℕ) + 1 = n) ∨ ((j:ℕ) = 0 ∧ (k:ℕ) + 1 = n)) :=
        fun h => Or.elim h hja' hjb'
      simp only [if_neg hcorn]
      have hneigh : ¬ ((k:ℕ) + 1 = (j:ℕ) ∨ (j:ℕ) + 1 = (k:ℕ)) := by
        rintro (h | h)
        · omega
        · apply hja
          apply Fin.ext
          have : (a:ℕ) = 1 := rfl
          omega
      rw [if_neg hneigh, norm_zero])]
    have hval_a : hMatrix n k a = ((2:ℕ) : ℂ) + Complex.I * ((2:ℕ) : ℂ) := by
      rw [hH_entry]
      simp only [if_neg (by omega : ¬ (k:ℕ) = (a:ℕ))]
      have hc : ¬ (((k:ℕ) = 0 ∧ (a:ℕ) + 1 = n) ∨ ((a:ℕ) = 0 ∧ (k:ℕ) + 1 = n)) := by
        rintro (⟨_, hh⟩ | ⟨hh, _⟩)
        · omega
        · omega
      rw [if_neg hc, if_pos (by left; omega : (k:ℕ) + 1 = (a:ℕ) ∨ (a:ℕ) + 1 = (k:ℕ))]
      have hm : max (k:ℕ) (a:ℕ) = 1 := by omega
      rw [hm]
      push_cast
      ring
    have hval_b : hMatrix n k b = 1 - Complex.I := by
      rw [hH_entry]
      rw [if_neg (by omega : ¬ (k:ℕ) = (b:ℕ))]
      have hc : ((k:ℕ) = 0 ∧ (b:ℕ) + 1 = n) ∨ ((b:ℕ) = 0 ∧ (k:ℕ) + 1 = n) := by
        left
        refine ⟨hk0, ?_⟩
        have : (b:ℕ) = n - 1 := rfl
        omega
      rw [if_pos hc]
    rw [hval_a, hnorm_c, hval_b, hnorm_corn]
    have hdiag : ‖hMatrix n k k‖ = Real.sqrt 20 := by
      rw [hH_entry, if_pos (rfl : (k:ℕ) = (k:ℕ)), if_pos (by omega : (k:ℕ) + 1 < n)]
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [Complex.mul_re, Complex.mul_im, hk0]
      congr 1
      norm_num
    rw [hdiag]
    apply Real.lt_sqrt_of_sq_lt
    have hsqrt2_sq : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
    push_cast
    nlinarith [hsqrt2_sq]
  · by_cases hkl : (k:ℕ) + 1 = n
    · -- Last row
      set a : Fin n := (⟨0, by omega⟩ : Fin n) with ha_def
      set b : Fin n := (⟨n - 2, by omega⟩ : Fin n) with hb_def
      have ha : (a:ℕ) = 0 := rfl
      have hb : (b:ℕ) = n - 2 := rfl
      have hab : a ≠ b := by
        intro h
        have h' := congrArg Fin.val h
        simp only [Fin.val_mk] at h'
        omega
      have hak : a ≠ k := by intro h; have h' := congrArg Fin.val h; simp only [Fin.val_mk] at h'; omega
      have hbk : b ≠ k := by intro h; have h' := congrArg Fin.val h; simp only [Fin.val_mk] at h'; omega
      rw [hsum_erase2 _ k a b hab hak hbk (by
        intro j hjk hja hjb
        rw [hH_entry]
        simp only [if_neg (by omega : ¬ (k:ℕ) = (j:ℕ))]
        have hja' : (j:ℕ) ≠ 0 := by intro hh; apply hja; apply Fin.ext; omega
        have hjb' : (j:ℕ) ≠ n - 2 := by intro hh; apply hjb; apply Fin.ext; omega
        have hc : ¬ (((k:ℕ) = 0 ∧ (j:ℕ) + 1 = n) ∨ ((j:ℕ) = 0 ∧ (k:ℕ) + 1 = n)) := by
          rintro (⟨hh, _⟩ | ⟨hh, _⟩)
          · omega
          · exact hja' hh
        rw [if_neg hc]
        have hneigh : ¬ ((k:ℕ) + 1 = (j:ℕ) ∨ (j:ℕ) + 1 = (k:ℕ)) := by
          rintro (h | h)
          · omega
          · exact hjb' (by omega)
        rw [if_neg hneigh, norm_zero])]
      have hval_a : hMatrix n k a = 1 - Complex.I := by
        rw [hH_entry, if_neg (by omega : ¬ (k:ℕ) = (a:ℕ))]
        have hc : ((k:ℕ) = 0 ∧ (a:ℕ) + 1 = n) ∨ ((a:ℕ) = 0 ∧ (k:ℕ) + 1 = n) := by
          right
          refine ⟨rfl, hkl⟩
        rw [if_pos hc]
      have hval_b : hMatrix n k b = ((n : ℕ) : ℂ) + Complex.I * ((n : ℕ) : ℂ) := by
        rw [hH_entry, if_neg (by omega : ¬ (k:ℕ) = (b:ℕ))]
        have hc : ¬ (((k:ℕ) = 0 ∧ (b:ℕ) + 1 = n) ∨ ((b:ℕ) = 0 ∧ (k:ℕ) + 1 = n)) := by
          rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> omega
        rw [if_neg hc, if_pos (by right; have hbv : (b:ℕ) = n - 2 := rfl; omega : (k:ℕ) + 1 = (b:ℕ) ∨ (b:ℕ) + 1 = (k:ℕ))]
        have hm : max (k:ℕ) (b:ℕ) = n - 1 := by omega
        have hmn : (n - 1 : ℕ) + 1 = n := by omega
        rw [hm]
        push_cast
        have hc' : ((n : ℕ) : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
          have := congrArg (fun m : ℕ => (m : ℂ)) hmn
          push_cast at this
          exact this.symm
        rw [hc']
      rw [hval_a, hnorm_corn, hval_b, hnorm_c]
      have hdiag : ‖hMatrix n k k‖ = Real.sqrt (4 * (n:ℝ)^2 + 4) := by
        rw [hH_entry, if_pos (rfl : (k:ℕ) = (k:ℕ)), if_neg (by omega : ¬ (k:ℕ) + 1 < n)]
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp [Complex.mul_re, Complex.mul_im]
        congr 1
        ring
      rw [hdiag]
      apply Real.lt_sqrt_of_sq_lt
      have hsqrt2_sq : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
      push_cast
      nlinarith [hsqrt2_sq, sq_nonneg ((n:ℝ) - 1)]
    · -- Middle row
      have hkpos : 0 < (k:ℕ) := by omega
      set a : Fin n := (⟨(k:ℕ) - 1, by omega⟩ : Fin n) with ha_def
      set b : Fin n := (⟨(k:ℕ) + 1, by omega⟩ : Fin n) with hb_def
      have ha : (a:ℕ) = (k:ℕ) - 1 := rfl
      have hb : (b:ℕ) = (k:ℕ) + 1 := rfl
      have hab : a ≠ b := by
        intro h
        have h' := congrArg Fin.val h
        rw [ha, hb] at h'
        omega
      have hak : a ≠ k := by intro h; have h' := congrArg Fin.val h; rw [ha] at h'; omega
      have hbk : b ≠ k := by intro h; have h' := congrArg Fin.val h; rw [hb] at h'; omega
      rw [hsum_erase2 _ k a b hab hak hbk (by
        intro j hjk hja hjb
        rw [hH_entry, if_neg (by omega : ¬ (k:ℕ) = (j:ℕ))]
        have hja' : (j:ℕ) ≠ (k:ℕ) - 1 := by intro hh; apply hja; apply Fin.ext; rw [ha]; exact hh
        have hjb' : (j:ℕ) ≠ (k:ℕ) + 1 := by intro hh; apply hjb; apply Fin.ext; rw [hb]; exact hh
        have hc : ¬ (((k:ℕ) = 0 ∧ (j:ℕ) + 1 = n) ∨ ((j:ℕ) = 0 ∧ (k:ℕ) + 1 = n)) := by
          rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> omega
        rw [if_neg hc]
        have hneigh : ¬ ((k:ℕ) + 1 = (j:ℕ) ∨ (j:ℕ) + 1 = (k:ℕ)) := by
          rintro (h | h)
          · exact hjb' (by omega)
          · exact hja' (by omega)
        rw [if_neg hneigh, norm_zero])]
      have hval_a : hMatrix n k a = (((k:ℕ) + 1 : ℕ) : ℂ) + Complex.I * (((k:ℕ) + 1 : ℕ) : ℂ) := by
        rw [hH_entry, if_neg (by omega : ¬ (k:ℕ) = (a:ℕ))]
        have hc : ¬ (((k:ℕ) = 0 ∧ (a:ℕ) + 1 = n) ∨ ((a:ℕ) = 0 ∧ (k:ℕ) + 1 = n)) := by
          rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> omega
        rw [if_neg hc, if_pos (by right; omega : (k:ℕ) + 1 = (a:ℕ) ∨ (a:ℕ) + 1 = (k:ℕ))]
        have hm : max (k:ℕ) (a:ℕ) = (k:ℕ) := by omega
        rw [hm]
        push_cast
        ring
      have hval_b : hMatrix n k b = (((k:ℕ) + 2 : ℕ) : ℂ) + Complex.I * (((k:ℕ) + 2 : ℕ) : ℂ) := by
        rw [hH_entry, if_neg (by omega : ¬ (k:ℕ) = (b:ℕ))]
        have hc : ¬ (((k:ℕ) = 0 ∧ (b:ℕ) + 1 = n) ∨ ((b:ℕ) = 0 ∧ (k:ℕ) + 1 = n)) := by
          rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> omega
        rw [if_neg hc, if_pos (by left; omega : (k:ℕ) + 1 = (b:ℕ) ∨ (b:ℕ) + 1 = (k:ℕ))]
        have hm : max (k:ℕ) (b:ℕ) = (k:ℕ) + 1 := by omega
        rw [hm]
        push_cast
        ring
      rw [hval_a, hval_b]
      rw [hnorm_c ((k:ℕ) + 1), hnorm_c ((k:ℕ) + 2)]
      have hdiag : ‖hMatrix n k k‖ = Real.sqrt (4 * (((k:ℕ):ℝ) + 1)^2 + (2*(((k:ℕ):ℝ)+1)+2)^2) := by
        rw [hH_entry, if_pos (rfl : (k:ℕ) = (k:ℕ)), if_pos (by omega : (k:ℕ) + 1 < n)]
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        simp [Complex.mul_re, Complex.mul_im]
        congr 1
        ring
      rw [hdiag]
      apply Real.lt_sqrt_of_sq_lt
      have hsqrt2_sq : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
      have hk0' : (0:ℝ) ≤ ((k:ℕ):ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith [hsqrt2_sq]

set_option maxHeartbeats 1600000 in
/-- Item 19 (continued): `Qᵀ A Q = H` for `n ≥ 3`. -/
theorem hermitianMatrix_congruence (n : ℕ) (hn : 3 ≤ n) :
    (contractMatrix n)ᵀ * hermitianMatrix n * contractMatrix n = hMatrix n := by
  have hsum2 : ∀ (F : Fin n → ℂ) (a b : Fin n), a ≠ b →
      (∀ j, j ≠ a → j ≠ b → F j = 0) → ∑ j, F j = F a + F b := by
    intro F a b hab hF
    rw [← Finset.sum_pair hab]
    exact (Finset.sum_subset (Finset.subset_univ _) (by
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hF x hx.1 hx.2)).symm
  have hQ : contractMatrix n = qMatrix n := contractMatrix_eq_qMatrix n (by omega)
  have hQdiag : ∀ k : Fin n, qMatrix n k k = 1 := by
    intro k
    unfold qMatrix
    split_ifs <;> first | (exfalso; omega) | ring
  have hQsub : ∀ k b : Fin n, (b:ℕ) = (k:ℕ) + 1 → qMatrix n b k = -1 := by
    intro k b hb
    unfold qMatrix
    split_ifs <;> first | (exfalso; omega) | ring
  have hQcorner : ∀ k : Fin n, (k:ℕ) + 1 = n → qMatrix n (⟨0, by omega⟩ : Fin n) k = Complex.I := by
    intro k hk
    change ((if (0:ℕ) = (k:ℕ) then (1:ℂ) else 0) - (if (0:ℕ) = (k:ℕ) + 1 then 1 else 0))
      + (if (0:ℕ) = 0 ∧ (k:ℕ) + 1 = n then Complex.I else 0) = Complex.I
    have h1 : (0:ℕ) ≠ (k:ℕ) := by omega
    have h2 : ¬ ((0:ℕ) = (k:ℕ) + 1) := by omega
    have hc : (0:ℕ) = 0 ∧ (k:ℕ) + 1 = n := ⟨rfl, hk⟩
    rw [if_neg h1, if_neg h2, if_pos hc]
    ring
  have hLQ : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (k l : Fin n) (hk : (k:ℕ) + 1 < n),
      ((qMatrix n)ᵀ * M) k l = M k l - M ⟨k + 1, hk⟩ l := by
    intro M k l hk
    rw [Matrix.mul_apply]
    set b : Fin n := ⟨k + 1, hk⟩ with hb_def
    have hb : (b:ℕ) = (k:ℕ) + 1 := rfl
    have hkb : k ≠ b := by
      intro h
      have h' := congrArg Fin.val h
      rw [hb] at h'
      omega
    trans qMatrix n k k * M k l + qMatrix n b k * M b l
    · apply hsum2 _ k b hkb
      intro j hj1 hj2
      have h1 : (j:ℕ) ≠ (k:ℕ) := fun h => hj1 (Fin.ext h)
      have h2 : (j:ℕ) ≠ (b:ℕ) := fun h => hj2 (Fin.ext (by omega))
      rw [Matrix.transpose_apply]
      unfold qMatrix
      have hc : ¬ ((j:ℕ) = 0 ∧ (k:ℕ) + 1 = n) := by rintro ⟨_, hh⟩; omega
      have hsub : ¬ ((j:ℕ) = (k:ℕ) + 1) := by rw [← hb]; exact h2
      simp only [if_neg h1, if_neg hsub, if_neg hc]
      ring
    · rw [hQdiag, hQsub k b hb]
      ring
  have hLl : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (k l : Fin n) (hk : (k:ℕ) + 1 = n),
      ((qMatrix n)ᵀ * M) k l = M k l + Complex.I * M ⟨0, by omega⟩ l := by
    intro M k l hk
    rw [Matrix.mul_apply]
    set z : Fin n := (⟨0, by omega⟩ : Fin n) with hz_def
    have hz : (z:ℕ) = 0 := rfl
    have hzk : z ≠ k := by
      intro h
      have h' := congrArg Fin.val h
      rw [hz] at h'
      omega
    trans qMatrix n k k * M k l + qMatrix n z k * M z l
    · apply hsum2 _ k z hzk.symm
      intro j hj1 hj2
      have h1 : (j:ℕ) ≠ (k:ℕ) := fun h => hj1 (Fin.ext h)
      have h2z : (j:ℕ) ≠ (z:ℕ) := fun h => hj2 (Fin.ext h)
      rw [hz] at h2z
      rw [Matrix.transpose_apply]
      unfold qMatrix
      have hsub : ¬ ((j:ℕ) = (k:ℕ) + 1) := by omega
      have hc : ¬ ((j:ℕ) = 0 ∧ (k:ℕ) + 1 = n) := fun hh => h2z hh.1
      simp only [if_neg h1, if_neg hsub, if_neg hc]
      ring
    · have hzq : qMatrix n z k = Complex.I := by rw [hz_def]; exact hQcorner k hk
      rw [hQdiag, hzq]
      change 1 * M k l + Complex.I * M (⟨0, by omega⟩ : Fin n) l = _
      ring
  have hBn : ∀ (r c : Fin n) (hc : (c:ℕ) + 1 < n),
      (hermitianMatrix n * qMatrix n) r c =
        hermitianMatrix n r c - hermitianMatrix n r ⟨c + 1, hc⟩ := by
    intro r c hc
    rw [Matrix.mul_apply]
    set b : Fin n := ⟨c + 1, hc⟩ with hb_def
    have hb : (b:ℕ) = (c:ℕ) + 1 := rfl
    have hcb : c ≠ b := by
      intro h
      have h' := congrArg Fin.val h
      rw [hb] at h'
      omega
    trans hermitianMatrix n r c * qMatrix n c c + hermitianMatrix n r b * qMatrix n b c
    · apply hsum2 _ c b hcb
      intro j hj1 hj2
      have h1 : (j:ℕ) ≠ (c:ℕ) := fun h => hj1 (Fin.ext h)
      have h2 : (j:ℕ) ≠ (b:ℕ) := fun h => hj2 (Fin.ext h)
      unfold qMatrix
      have hsub : ¬ ((j:ℕ) = (c:ℕ) + 1) := by rw [← hb]; exact h2
      have hcorn : ¬ ((j:ℕ) = 0 ∧ (c:ℕ) + 1 = n) := by rintro ⟨_, hh⟩; omega
      simp only [if_neg h1, if_neg hsub, if_neg hcorn]
      ring
    · rw [hQdiag, hQsub c b hb]
      ring
  have hBl : ∀ (r l : Fin n) (hl : (l:ℕ) + 1 = n),
      (hermitianMatrix n * qMatrix n) r l =
        hermitianMatrix n r l + hermitianMatrix n r ⟨0, by omega⟩ * Complex.I := by
    intro r l hl
    rw [Matrix.mul_apply]
    set z : Fin n := (⟨0, by omega⟩ : Fin n) with hz_def
    have hz : (z:ℕ) = 0 := rfl
    have hlz : l ≠ z := by
      intro h
      have h' := congrArg Fin.val h
      rw [hz] at h'
      omega
    trans hermitianMatrix n r l * qMatrix n l l + hermitianMatrix n r z * qMatrix n z l
    · apply hsum2 _ l z hlz
      intro j hj1 hj2
      have h1 : (j:ℕ) ≠ (l:ℕ) := fun h => hj1 (Fin.ext h)
      have h2z : (j:ℕ) ≠ (z:ℕ) := fun h => hj2 (Fin.ext h)
      rw [hz] at h2z
      unfold qMatrix
      have hsub : ¬ ((j:ℕ) = (l:ℕ) + 1) := by omega
      have hcorn : ¬ ((j:ℕ) = 0 ∧ (l:ℕ) + 1 = n) := fun hh => h2z hh.1
      simp only [if_neg h1, if_neg hsub, if_neg hcorn]
      ring
    · have hzq : qMatrix n z l = Complex.I := by rw [hz_def]; exact hQcorner l hl
      rw [hQdiag, hzq]
      ring
  have hA : ∀ a b : Fin n, hermitianMatrix n a b =
      if (a:ℕ) = (b:ℕ) then (0:ℂ)
      else if (a:ℕ) < (b:ℕ) then ((a:ℕ) + 1 : ℂ) + Complex.I * ((b:ℕ) + 1 : ℂ)
      else ((b:ℕ) + 1 : ℂ) + Complex.I * ((a:ℕ) + 1 : ℂ) := by
    intro a b
    unfold hermitianMatrix
    simp only [Fin.ext_iff]
  have hmaxsimp : ∀ a b : Fin n, max (a:ℕ) (b:ℕ) = if (a:ℕ) < (b:ℕ) then (b:ℕ) else (a:ℕ) := by
    intro a b
    split_ifs with h
    · exact max_eq_right (by omega)
    · exact max_eq_left (by omega)
  rw [hQ]
  ext k l
  rw [Matrix.mul_assoc]
  have hk := k.isLt
  have hl := l.isLt
  rcases eq_or_ne ((k:ℕ) + 1) n with hkeq | hkne
  · rw [hLl _ k l hkeq]
    rcases eq_or_ne ((l:ℕ) + 1) n with hle | hln
    · rw [hBl k l hle, hBl ⟨0, by omega⟩ l hle]
      simp only [hA, hMatrix, Fin.val_mk, Fin.ext_iff, hmaxsimp]
      split_ifs <;> (first | (exfalso; omega) | skip) <;> (try rcases ‹_ ∨ _› with ⟨ha, hb⟩ | ⟨ha, hb⟩) <;> (first | (exfalso; omega) | skip) <;> (try apply Complex.ext) <;> (try simp) <;> (try simp only [← Nat.cast_inj (R := ℝ), Nat.cast_add, Nat.cast_one, Nat.cast_zero] at *) <;> linarith
    · have hllt : (l:ℕ) + 1 < n := by omega
      rw [hBn k l hllt, hBn ⟨0, by omega⟩ l hllt]
      simp only [hA, hMatrix, Fin.val_mk, Fin.ext_iff, hmaxsimp]
      split_ifs <;> (first | (exfalso; omega) | skip) <;> (try rcases ‹_ ∨ _› with ⟨ha, hb⟩ | ⟨ha, hb⟩) <;> (first | (exfalso; omega) | skip) <;> (try apply Complex.ext) <;> (try simp) <;> (try simp only [← Nat.cast_inj (R := ℝ), Nat.cast_add, Nat.cast_one, Nat.cast_zero] at *) <;> linarith
  · have hklt : (k:ℕ) + 1 < n := by omega
    rw [hLQ _ k l hklt]
    rcases eq_or_ne ((l:ℕ) + 1) n with hle | hln
    · rw [hBl k l hle, hBl ⟨k + 1, hklt⟩ l hle]
      simp only [hA, hMatrix, Fin.val_mk, Fin.ext_iff, hmaxsimp]
      split_ifs <;> (first | (exfalso; omega) | skip) <;> (try rcases ‹_ ∨ _› with ⟨ha, hb⟩ | ⟨ha, hb⟩) <;> (first | (exfalso; omega) | skip) <;> (try apply Complex.ext) <;> (try simp) <;> (try simp only [← Nat.cast_inj (R := ℝ), Nat.cast_add, Nat.cast_one, Nat.cast_zero] at *) <;> linarith
    · have hllt : (l:ℕ) + 1 < n := by omega
      rw [hBn k l hllt, hBn ⟨k + 1, hklt⟩ l hllt]
      simp only [hA, hMatrix, Fin.val_mk, Fin.ext_iff, hmaxsimp]
      split_ifs <;> (first | (exfalso; omega) | skip) <;> (try rcases ‹_ ∨ _› with ⟨ha, hb⟩ | ⟨ha, hb⟩) <;> (first | (exfalso; omega) | skip) <;> (try apply Complex.ext) <;> (try simp) <;> (try simp only [← Nat.cast_inj (R := ℝ), Nat.cast_add, Nat.cast_one, Nat.cast_zero] at *) <;> linarith

/-- 19. Example: `A` is symmetric (`Aᵀ = A`), `det Q = 1 + i`, and `det A ≠ 0` for `n ≥ 2`
(the book's hypothesis is `n ≥ 2`).
For `det A ≠ 0`: `n = 2` is checked by direct computation (`3 - 4i ≠ 0`), and `n ≥ 3`
follows via `hermitianMatrix_congruence` (`Qᵀ A Q = H`) and strict diagonal
dominance of `H` (giving `det H ≠ 0`), together with `det Q = 1 + i ≠ 0`. -/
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
    by_cases h2 : n = 2
    · subst h2
      rw [Matrix.det_fin_two]
      simp [hermitianMatrix]
      norm_num [Complex.ext_iff]
    · have hn3 : 3 ≤ n := by omega
      intro hA
      have hH := hMatrix_det_ne_zero n hn3
      apply hH
      rw [← hermitianMatrix_congruence n hn3, Matrix.det_mul, Matrix.det_mul, hA]
      ring
/-- Item 19 (continued): `det (hermitianMatrix 2) = 3 - 4i`. -/
theorem hermitianMatrix_det_two : (hermitianMatrix 2).det = 3 - Complex.I * 4 := by
  rw [Matrix.det_fin_two]
  simp [hermitianMatrix]
  norm_num [Complex.ext_iff]

/-- Item 19 (continued): `det (hermitianMatrix 3) = -50 - 10i`. -/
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

/-- Item 20 (continued): for `n = 2`, `Δ(a,b,c) = b² - 4ac`. -/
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

/-- Item 20 (continued): `Δ(b,c) = 1` for a linear polynomial. -/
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

section ResultantMulAux

open Matrix Polynomial

noncomputable def rmCoeffOf {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) (k : ℤ) : R :=
  if 0 ≤ k ∧ k ≤ (n : ℤ) then a k.toNat else 0

noncomputable def rmSyl {R : Type*} [CommRing R] (n m : ℕ) (a b : ℕ → R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  fun i j => if (j : ℕ) < m then rmCoeffOf a n ((i : ℤ) - (j : ℤ))
    else rmCoeffOf b m ((i : ℤ) - ((j : ℤ) - m))

noncomputable def rmRes {R : Type*} [CommRing R] (n m : ℕ) (a b : ℕ → R) : R :=
  (rmSyl n m a b).det

noncomputable def rmPolyMul {R : Type*} [CommRing R] (a b : ℕ → R) : ℕ → R :=
  fun k => ∑ i ∈ Finset.range (k + 1), a i * b (k - i)

noncomputable def rmPoly {R : Type*} [CommRing R] (d : ℕ) (u : ℕ → R) : Polynomial R :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (u k) * Polynomial.X ^ k

section Bridge
variable {K : Type*} [Field K]

private lemma rmPoly_coeff (d : ℕ) (u : ℕ → K) (n : ℕ) :
    (rmPoly d u).coeff n = if n ≤ d then u n else 0 := by
  rw [rmPoly, Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n ≤ d
  · rw [if_pos hn, Finset.sum_eq_single n]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg (by omega : n ≠ k)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega : n < d + 1)) h
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg]
    intro h
    have := Finset.mem_range.mp hk
    omega

private lemma rmPoly_natDegree_le (d : ℕ) (u : ℕ → K) : (rmPoly d u).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [rmPoly_coeff, if_neg (by omega)]

private lemma rmPoly_mul (p q : ℕ) (a b : ℕ → K)
    (ha : ∀ k, p < k → a k = 0) (hb : ∀ k, q < k → b k = 0) :
    rmPoly (p + q) (rmPolyMul a b) = rmPoly p a * rmPoly q b := by
  ext n
  rw [rmPoly_coeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hca : ∀ i, (rmPoly p a).coeff i = a i := by
    intro i
    rw [rmPoly_coeff]
    by_cases h : i ≤ p
    · rw [if_pos h]
    · rw [if_neg h, ha i (by omega)]
  have hcb : ∀ j, (rmPoly q b).coeff j = b j := by
    intro j
    rw [rmPoly_coeff]
    by_cases h : j ≤ q
    · rw [if_pos h]
    · rw [if_neg h, hb j (by omega)]
  simp_rw [hca, hcb, rmPolyMul]
  by_cases hn : n ≤ p + q
  · rw [if_pos hn]
  · rw [if_neg hn]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hin := Finset.mem_range.mp hi
    by_cases hip : p < i
    · rw [ha i hip, zero_mul]
    · have hnq : q < n - i := by omega
      rw [hb (n - i) hnq, mul_zero]

/-- Monic polynomial built from `c` when `c r ≠ 0`. -/
noncomputable def rmD (r : ℕ) (c : ℕ → K) : Polynomial K :=
  Polynomial.C ((c r)⁻¹) * rmPoly r c

private lemma rmPoly_eq_C_mul_D (r : ℕ) (c : ℕ → K) (hcr : c r ≠ 0) :
    rmPoly r c = Polynomial.C (c r) * rmD r c := by
  rw [rmD, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hcr, Polynomial.C_1, one_mul]

private lemma rmD_monic (r : ℕ) (c : ℕ → K) (hcr : c r ≠ 0) : (rmD r c).Monic := by
  rw [rmD]
  apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
  have hdeg : (rmPoly r c).natDegree = r := by
    apply Nat.le_antisymm (rmPoly_natDegree_le r c)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [rmPoly_coeff, if_pos le_rfl]
    exact hcr
  rw [Polynomial.leadingCoeff, hdeg, rmPoly_coeff, if_pos le_rfl, inv_mul_cancel₀ hcr]

private lemma rmD_natDegree (r : ℕ) (c : ℕ → K) (hcr : c r ≠ 0) :
    (rmD r c).natDegree = r := by
  have hC := rmPoly_eq_C_mul_D r c hcr
  have h1 : (rmPoly r c).natDegree ≤ r := rmPoly_natDegree_le r c
  have h2 : r ≤ (rmPoly r c).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [rmPoly_coeff, if_pos le_rfl]
    exact hcr
  have hnat : (rmPoly r c).natDegree = r := by omega
  rw [rmD, Polynomial.natDegree_C_mul (inv_ne_zero hcr), hnat]

/-- Companion-like matrix: column `j` is coefficients of `X^(j+1) %ₘ D`. -/
noncomputable def rmY (r : ℕ) (c : ℕ → K) : Matrix (Fin r) (Fin r) K :=
  fun i j => (Polynomial.X ^ ((j : ℕ) + 1) %ₘ rmD r c).coeff i

noncomputable def rmToPoly (r : ℕ) (v : Fin r → K) : Polynomial K :=
  ∑ i : Fin r, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)

private lemma rmToPoly_coeff_lt (r : ℕ) (v : Fin r → K) (k : Fin r) :
    (rmToPoly r v).coeff (k : ℕ) = v k := by
  rw [rmToPoly, Polynomial.finset_sum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro i _ hik
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by
      intro h
      apply hik
      exact Fin.ext (by omega))]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma rmToPoly_coeff_ge (r : ℕ) (v : Fin r → K) (n : ℕ) (hn : r ≤ n) :
    (rmToPoly r v).coeff n = 0 := by
  rw [rmToPoly, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by have := i.isLt; omega)]

private lemma rmToPoly_eq_of_natDegree_lt (r : ℕ) (g : Polynomial K) (hg : g.natDegree < r) :
    rmToPoly r (fun j => g.coeff j) = g := by
  ext n
  by_cases hn : n < r
  · have h := rmToPoly_coeff_lt r (fun j => g.coeff j) ⟨n, hn⟩
    exact h
  · rw [rmToPoly_coeff_ge r _ n (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma rm_modByMonic_eq_of_natDegree_lt (r : ℕ) (D : Polynomial K)
    (hDm : D.Monic) (hDdeg : D.natDegree = r) (g : Polynomial K) (hg : g.natDegree < r) :
    g %ₘ D = g := by
  rw [Polynomial.modByMonic_eq_self_iff hDm]
  by_cases hg0 : g = 0
  · subst hg0
    rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hDm.ne_zero, hDdeg]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hg0, Polynomial.degree_eq_natDegree hDm.ne_zero, hDdeg]
    exact WithBot.coe_lt_coe.mpr hg

private lemma rmD_ne_one (r : ℕ) (c : ℕ → K) (hr : 1 ≤ r) (hcr : c r ≠ 0) :
    rmD r c ≠ 1 := by
  intro h
  have hdeg := rmD_natDegree r c hcr
  rw [h] at hdeg
  simp at hdeg
  omega

private lemma rmY_mulVec (r : ℕ) (c : ℕ → K) (g : Polynomial K) (hg : g.natDegree < r) :
    rmY r c *ᵥ (fun j : Fin r => g.coeff j) =
      fun k : Fin r => ((Polynomial.X * g) %ₘ rmD r c).coeff k := by
  funext k
  have hgsum : g = ∑ j : Fin r, Polynomial.C (g.coeff j) * Polynomial.X ^ (j : ℕ) :=
    (rmToPoly_eq_of_natDegree_lt r g hg).symm
  have hXg' : Polynomial.X * g = ∑ j : Fin r, g.coeff j • (Polynomial.X ^ ((j : ℕ) + 1)) := by
    conv_lhs => rw [hgsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.smul_eq_C_mul]
    ring
  have hXg : (Polynomial.X * g) %ₘ rmD r c =
      ∑ j : Fin r, g.coeff j • (Polynomial.X ^ ((j : ℕ) + 1) %ₘ rmD r c) := by
    rw [hXg']
    rw [show (∑ j : Fin r, g.coeff j • (Polynomial.X ^ ((j : ℕ) + 1))) %ₘ rmD r c
        = Polynomial.modByMonicHom (rmD r c) (∑ j : Fin r, g.coeff j • (Polynomial.X ^ ((j : ℕ) + 1))) from rfl]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (Polynomial.modByMonicHom (rmD r c)).map_smul _ _ |>.trans rfl
  show (∑ j : Fin r, rmY r c k j * g.coeff j) = ((Polynomial.X * g) %ₘ rmD r c).coeff k
  rw [hXg, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.coeff_smul]
  show rmY r c k j * g.coeff j = g.coeff j * _
  rw [mul_comm]
  rfl

private lemma rmYPowVec (r : ℕ) (c : ℕ → K) (hr : 1 ≤ r) (hcr : c r ≠ 0)
    (k : ℕ) (j : Fin r) :
    (rmY r c ^ k) *ᵥ (fun i : Fin r => if i = j then 1 else 0) =
      fun i : Fin r => ((Polynomial.X ^ (k + (j : ℕ))) %ₘ rmD r c).coeff i := by
  have hDm := rmD_monic r c hcr
  have hDdeg := rmD_natDegree r c hcr
  have hD1 := rmD_ne_one r c hr hcr
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, zero_add]
    funext i
    rw [rm_modByMonic_eq_of_natDegree_lt r (rmD r c) hDm hDdeg _
      (by rw [Polynomial.natDegree_X_pow]; exact j.isLt), Polynomial.coeff_X_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : (j : ℕ) ≠ (i : ℕ) := by
        intro h
        exact hij (Fin.ext h.symm)
      rw [if_neg (show (i : ℕ) ≠ (j : ℕ) by omega), if_neg hij]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    have hdeg : ((Polynomial.X ^ (k + (j : ℕ))) %ₘ rmD r c).natDegree < r := by
      have h := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ (k + (j : ℕ))) hDm hD1
      rwa [hDdeg] at h
    rw [rmY_mulVec r c ((Polynomial.X ^ (k + (j : ℕ))) %ₘ rmD r c) hdeg]
    funext i
    congr 1
    apply Polynomial.modByMonic_eq_of_dvd_sub hDm
    have hdiv := Polynomial.modByMonic_add_div (Polynomial.X ^ (k + (j : ℕ))) hDm
    rw [show k + 1 + (j : ℕ) = (k + (j : ℕ)) + 1 by omega, pow_succ]
    use -(Polynomial.X * ((Polynomial.X ^ (k + (j : ℕ))) /ₘ rmD r c))
    linear_combination Polynomial.X * hdiv

noncomputable def rmH (p r : ℕ) (a c : ℕ → K) : Matrix (Fin r) (Fin r) K :=
  fun k j => ((Polynomial.X ^ (j : ℕ) * rmPoly p a) %ₘ rmD r c).coeff k

private lemma rmHAeval_26 (p r : ℕ) (a c : ℕ → K) (hr : 1 ≤ r) (hcr : c r ≠ 0) :
    rmH p r a c = Polynomial.aeval (rmY r c) (rmPoly p a) := by
  have hDm := rmD_monic r c hcr
  have hae : Polynomial.aeval (rmY r c) (rmPoly p a)
      = ∑ n ∈ Finset.range (p + 1), (a n) • (rmY r c ^ n) := by
    rw [rmPoly, map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
  ext k j
  rw [hae, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul]
  have hYcol : ∀ n : ℕ, (rmY r c ^ n) k j =
      ((Polynomial.X ^ (n + (j : ℕ))) %ₘ rmD r c).coeff k := by
    intro n
    have h := congrFun (rmYPowVec r c hr hcr n j) k
    change (∑ x : Fin r, (rmY r c ^ n) k x * (if x = j then 1 else 0)) = _ at h
    have hL : (∑ x : Fin r, (rmY r c ^ n) k x * (if x = j then 1 else 0)) = (rmY r c ^ n) k j := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl, mul_one]
      · intro b _ hb
        rw [if_neg hb, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL] at h
    exact h
  rw [rmH]
  have hpoly : (Polynomial.X ^ (j : ℕ)) * rmPoly p a
      = ∑ n ∈ Finset.range (p + 1), (a n) • (Polynomial.X ^ (n + (j : ℕ))) := by
    rw [rmPoly, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Polynomial.smul_eq_C_mul, pow_add]
    ring
  rw [hpoly,
    show (∑ n ∈ Finset.range (p + 1), (a n) • (Polynomial.X ^ (n + (j : ℕ)))) %ₘ rmD r c
      = Polynomial.modByMonicHom (rmD r c) (∑ n ∈ Finset.range (p + 1), (a n) • (Polynomial.X ^ (n + (j : ℕ)))) from rfl,
    map_sum, Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro n _
  change ((a n • Polynomial.X ^ (n + (j : ℕ))) %ₘ rmD r c).coeff k = a n * (rmY r c ^ n) k j
  rw [Polynomial.smul_modByMonic, Polynomial.coeff_smul, hYcol, smul_eq_mul]

private lemma rmSyl_left_coeff (n m : ℕ) (a b : ℕ → K) (i j : ℕ) (hi : i < m + n) (hj : j < m) :
    (rmSyl n m a b) ⟨i, hi⟩ ⟨j, by omega⟩ =
      (Polynomial.X ^ j * rmPoly n a).coeff i := by
  rw [rmSyl, if_pos hj]
  simp only [rmCoeffOf, Polynomial.coeff_X_pow_mul', rmPoly_coeff]
  by_cases hji : j ≤ i
  · rw [if_pos hji]
    have hcast : ((i : ℤ) - (j : ℤ)).toNat = i - j := by omega
    by_cases hn : i - j ≤ n
    · rw [if_pos ⟨by omega, by omega⟩, hcast, if_pos hn]
    · rw [if_neg (show ¬(0 ≤ (i : ℤ) - (j : ℤ) ∧ (i : ℤ) - (j : ℤ) ≤ (n : ℤ)) by omega), if_neg hn]
  · rw [if_neg hji,
      if_neg (show ¬(0 ≤ (i : ℤ) - (j : ℤ) ∧ (i : ℤ) - (j : ℤ) ≤ (n : ℤ)) by omega)]

private lemma rmSyl_right_coeff (n m : ℕ) (a b : ℕ → K) (i l : ℕ) (hi : i < m + n) (hl : l < n) :
    (rmSyl n m a b) ⟨i, hi⟩ ⟨m + l, by omega⟩ =
      (Polynomial.X ^ l * rmPoly m b).coeff i := by
  rw [rmSyl, if_neg (show ¬(m + l < m) by omega)]
  simp only [rmCoeffOf, Polynomial.coeff_X_pow_mul', rmPoly_coeff]
  have heq : ((i : ℤ) - (((m + l : ℕ) : ℤ) - (m : ℤ))) = (i : ℤ) - (l : ℤ) := by push_cast; ring
  rw [heq]
  by_cases hli : l ≤ i
  · rw [if_pos hli]
    have hcast : ((i : ℤ) - (l : ℤ)).toNat = i - l := by omega
    by_cases hm : i - l ≤ m
    · rw [if_pos ⟨by omega, by omega⟩, hcast, if_pos hm]
    · rw [if_neg (show ¬(0 ≤ (i : ℤ) - (l : ℤ) ∧ (i : ℤ) - (l : ℤ) ≤ (m : ℤ)) by omega), if_neg hm]
  · rw [if_neg hli,
      if_neg (show ¬(0 ≤ (i : ℤ) - (l : ℤ) ∧ (i : ℤ) - (l : ℤ) ≤ (m : ℤ)) by omega)]

private lemma rm_sum_poly_coeff (p : ℕ) (Cp b : Polynomial K)
    (hb : ∀ l, p ≤ l → b.coeff l = 0) (n : ℕ) :
    (∑ l : Fin p, (Polynomial.X ^ (l : ℕ) * Cp).coeff n * b.coeff l) = (Cp * b).coeff n := by
  have hL : ∀ l : ℕ, ((Polynomial.X ^ l * Cp).coeff n * b.coeff l)
      = if l ≤ n then Cp.coeff (n - l) * b.coeff l else 0 := by
    intro l
    rw [Polynomial.coeff_X_pow_mul']
    by_cases h : l ≤ n
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, zero_mul]
  simp_rw [hL]
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ n then Cp.coeff (n - l) * b.coeff l else 0) p, mul_comm Cp b, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let f : ℕ → K := fun l => if l ≤ n then Cp.coeff (n - l) * b.coeff l else 0
  have hR : (∑ k ∈ Finset.range (n + 1), b.coeff k * Cp.coeff (n - k)) =
      ∑ k ∈ Finset.range (n + 1), f k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    dsimp [f]
    rw [if_pos hkn, mul_comm]
  rw [hR]
  have hM1 : ∑ l ∈ Finset.range p, f l = ∑ l ∈ Finset.range (max p (n + 1)), f l := by
    apply Finset.sum_subset (Finset.range_subset.mpr (le_max_left _ _))
    intro x _ hx
    have hpx : p ≤ x := by simpa [Finset.mem_range] using hx
    dsimp [f]
    simp [hb x hpx]
  have hM2 : ∑ k ∈ Finset.range (n + 1), f k = ∑ l ∈ Finset.range (max p (n + 1)), f l := by
    apply Finset.sum_subset (Finset.range_subset.mpr (le_max_right _ _))
    intro x _ hx
    have hnx : n < x := by simpa [Finset.mem_range] using hx
    dsimp [f]
    rw [if_neg (by omega)]
  exact hM1.trans hM2.symm

private lemma rmBridgeResult (p r : ℕ) (a c : ℕ → K) (hr : 1 ≤ r) (hcr : c r ≠ 0) :
    rmRes p r a c = (c r) ^ p * (Polynomial.aeval (rmY r c) (rmPoly p a)).det := by
  have hDm := rmD_monic r c hcr
  have hDdeg := rmD_natDegree r c hcr
  have hD1 := rmD_ne_one r c hr hcr
  let Cp := rmPoly r c
  let U : Matrix (Fin r) (Fin p) K := fun i l => (Polynomial.X ^ (l : ℕ) * Cp).coeff (i : ℕ)
  let V : Matrix (Fin p) (Fin p) K := fun s l => (Polynomial.X ^ (l : ℕ) * Cp).coeff (r + (s : ℕ))
  let B : Matrix (Fin p) (Fin r) K := fun l j =>
    (Polynomial.C ((c r)⁻¹) * ((Polynomial.X ^ (j : ℕ) * rmPoly p a) /ₘ rmD r c)).coeff l
  let P_block : Matrix (Fin r ⊕ Fin p) (Fin r ⊕ Fin p) K := Matrix.fromBlocks 1 U 0 V
  let Q_block : Matrix (Fin r ⊕ Fin p) (Fin r ⊕ Fin p) K := Matrix.fromBlocks (rmH p r a c) 0 B 1
  let S_block : Matrix (Fin r ⊕ Fin p) (Fin r ⊕ Fin p) K :=
    (rmSyl p r a c).submatrix finSumFinEquiv finSumFinEquiv
  have hbdeg : ∀ j : Fin r, ∀ l, p ≤ l →
      (Polynomial.C ((c r)⁻¹) * ((Polynomial.X ^ (j : ℕ) * rmPoly p a) /ₘ rmD r c)).coeff l = 0 := by
    intro j l hl
    rw [Polynomial.coeff_C_mul]
    by_cases hq : (Polynomial.X ^ (j : ℕ) * rmPoly p a) /ₘ rmD r c = 0
    · simp [hq]
    · have hnd : ((Polynomial.X ^ (j : ℕ) * rmPoly p a) /ₘ rmD r c).natDegree =
          (Polynomial.X ^ (j : ℕ) * rmPoly p a).natDegree - r := by
        rw [Polynomial.natDegree_divByMonic _ hDm, hDdeg]
      have hF : (Polynomial.X ^ (j : ℕ) * rmPoly p a).natDegree ≤ (j : ℕ) + p := by
        calc (Polynomial.X ^ (j : ℕ) * rmPoly p a).natDegree
            ≤ (Polynomial.X ^ (j : ℕ)).natDegree + (rmPoly p a).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (j : ℕ) + p := by
            rw [Polynomial.natDegree_X_pow]
            exact Nat.add_le_add_left (rmPoly_natDegree_le p a) _
      have hjlt : (j : ℕ) < r := j.isLt
      have hrF : r ≤ (Polynomial.X ^ (j : ℕ) * rmPoly p a).natDegree := by
        by_contra hcon
        push_neg at hcon
        apply hq
        apply (Polynomial.divByMonic_eq_zero_iff hDm).mpr
        rw [Polynomial.degree_eq_natDegree hDm.ne_zero]
        by_cases hF0 : (Polynomial.X ^ (j : ℕ) * rmPoly p a) = 0
        · rw [hF0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hF0, hDdeg]
          exact WithBot.coe_lt_coe.mpr hcon
      have hsub : (Polynomial.X ^ (j : ℕ) * rmPoly p a).natDegree - r ≤ (j : ℕ) + p - r :=
        Nat.sub_le_sub_right hF r
      have hlt : ((Polynomial.X ^ (j : ℕ) * rmPoly p a) /ₘ rmD r c).natDegree < l := by
        rw [hnd]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  have hprod : ∀ q : Polynomial K,
      Cp * (Polynomial.C ((c r)⁻¹) * q) = rmD r c * q := by
    intro q
    show rmPoly r c * (Polynomial.C ((c r)⁻¹) * q) = rmD r c * q
    rw [rmPoly_eq_C_mul_D r c hcr]
    calc Polynomial.C (c r) * rmD r c * (Polynomial.C ((c r)⁻¹) * q)
        = (Polynomial.C (c r) * Polynomial.C ((c r)⁻¹)) * (rmD r c * q) := by ring
      _ = rmD r c * q := by rw [← Polynomial.C_mul, mul_inv_cancel₀ hcr, Polynomial.C_1, one_mul]
  have hrem_zero : ∀ j : Fin r, ∀ s : Fin p,
      (((Polynomial.X ^ (j : ℕ) * rmPoly p a) %ₘ rmD r c)).coeff (r + (s : ℕ)) = 0 := by
    intro j s
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ (j : ℕ) * rmPoly p a) hDm hD1
    rw [hDdeg] at h
    omega
  have hPQ : P_block * Q_block = S_block := by
    change Matrix.fromBlocks 1 U 0 V * Matrix.fromBlocks (rmH p r a c) 0 B 1 = S_block
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext x y
    rcases x with i | s <;> rcases y with j | l
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply]
      have hsum : (∑ x_1 : Fin p, U i x_1 * B x_1 j)
          = (rmD r c * ((Polynomial.X ^ (j : ℕ) * rmPoly p a) /ₘ rmD r c)).coeff (i : ℕ) := by
        rw [← hprod]
        exact rm_sum_poly_coeff p Cp _ (hbdeg j) (i : ℕ)
      rw [hsum]
      have hmod := congrArg (fun g : Polynomial K => g.coeff (i : ℕ))
        (Polynomial.modByMonic_add_div (Polynomial.X ^ (j : ℕ) * rmPoly p a) hDm)
      simp only [Polynomial.coeff_add] at hmod
      have hS : S_block (Sum.inl i) (Sum.inl j) =
          ((Polynomial.X ^ (j : ℕ) * rmPoly p a).coeff (i : ℕ)) :=
        rmSyl_left_coeff p r a c (i : ℕ) (j : ℕ) (by omega) j.isLt
      rw [hS]
      exact hmod
    · rw [Matrix.fromBlocks_apply₁₂]
      exact (rmSyl_right_coeff p r a c (i : ℕ) (l : ℕ) (by omega) l.isLt).symm
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.mul_apply]
      have hsum : (∑ x_1 : Fin p, V s x_1 * B x_1 j)
          = (rmD r c * ((Polynomial.X ^ (j : ℕ) * rmPoly p a) /ₘ rmD r c)).coeff (r + (s : ℕ)) := by
        rw [← hprod]
        exact rm_sum_poly_coeff p Cp _ (hbdeg j) (r + (s : ℕ))
      have hmod := congrArg (fun g : Polynomial K => g.coeff (r + (s : ℕ)))
        (Polynomial.modByMonic_add_div (Polynomial.X ^ (j : ℕ) * rmPoly p a) hDm)
      simp only [Polynomial.coeff_add, hrem_zero j s, zero_add] at hmod
      have hS : S_block (Sum.inr s) (Sum.inl j) =
          ((Polynomial.X ^ (j : ℕ) * rmPoly p a).coeff (r + (s : ℕ))) :=
        rmSyl_left_coeff p r a c (r + (s : ℕ)) (j : ℕ) (by omega) j.isLt
      rw [hsum, hS]
      exact hmod
    · rw [Matrix.fromBlocks_apply₂₂]
      exact (rmSyl_right_coeff p r a c (r + (s : ℕ)) (l : ℕ) (by omega) l.isLt).symm
  have hVzero : ∀ s l : Fin p, l < s → V s l = 0 := by
    intro s l hls
    have h : (Polynomial.X ^ (l : ℕ) * Cp).coeff (r + (s : ℕ)) = 0 := by
      rw [Polynomial.coeff_X_pow_mul', if_pos (show (l : ℕ) ≤ r + (s : ℕ) by omega)]
      have hc : Cp.coeff (r + (s : ℕ) - (l : ℕ)) = 0 := by
        show (rmPoly r c).coeff (r + (s : ℕ) - (l : ℕ)) = 0
        rw [rmPoly_coeff, if_neg (show ¬(r + (s : ℕ) - (l : ℕ) ≤ r) by omega)]
      exact hc
    exact h
  have hVdiag : ∀ s : Fin p, V s s = c r := by
    intro s
    have h : (Polynomial.X ^ (s : ℕ) * Cp).coeff (r + (s : ℕ)) = c r := by
      rw [Polynomial.coeff_X_pow_mul', if_pos (show (s : ℕ) ≤ r + (s : ℕ) by omega),
        show r + (s : ℕ) - (s : ℕ) = r by omega]
      have hc : Cp.coeff r = c r := by
        show (rmPoly r c).coeff r = c r
        rw [rmPoly_coeff, if_pos le_rfl]
      exact hc
    exact h
  have hVtri : V.BlockTriangular id := by
    intro i j hij
    exact hVzero i j hij
  have hdetV : V.det = (c r) ^ p := by
    rw [Matrix.det_of_upperTriangular hVtri]
    simp [hVdiag]

  have hdetP : P_block.det = (c r) ^ p := by
    show (Matrix.fromBlocks 1 U 0 V).det = _
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, hdetV]
  have hdetQ : Q_block.det = (rmH p r a c).det := by
    show (Matrix.fromBlocks (rmH p r a c) 0 B 1).det = _
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hdetS : S_block.det = rmRes p r a c :=
    Matrix.det_submatrix_equiv_self finSumFinEquiv (rmSyl p r a c)
  calc rmRes p r a c = S_block.det := hdetS.symm
    _ = (P_block * Q_block).det := by rw [hPQ]
    _ = P_block.det * Q_block.det := Matrix.det_mul _ _
    _ = (c r) ^ p * (rmH p r a c).det := by rw [hdetP, hdetQ]
    _ = (c r) ^ p * (Polynomial.aeval (rmY r c) (rmPoly p a)).det := by
        rw [rmHAeval_26 p r a c hr hcr]

lemma rmFieldMulNe (p q r : ℕ) (hr : 1 ≤ r) (a b c : ℕ → K)
    (ha : ∀ k, p < k → a k = 0) (hb : ∀ k, q < k → b k = 0) (hcr : c r ≠ 0) :
    rmRes (p + q) r (rmPolyMul a b) c = rmRes p r a c * rmRes q r b c := by
  have hL := rmBridgeResult (p + q) r (rmPolyMul a b) c hr hcr
  have h1 := rmBridgeResult p r a c hr hcr
  have h2 := rmBridgeResult q r b c hr hcr
  rw [hL, h1, h2, rmPoly_mul p q a b ha hb, map_mul, Matrix.det_mul, pow_add]
  ring

end Bridge

section IntMap

lemma rmPolyMul_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ → R) :
    (fun k => φ (rmPolyMul a b k)) = rmPolyMul (fun k => φ (a k)) (fun k => φ (b k)) := by
  funext k
  simp [rmPolyMul, map_sum, map_mul]

lemma rmRes_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n m : ℕ) (a b : ℕ → R) :
    φ (rmRes n m a b) = rmRes n m (fun k => φ (a k)) (fun k => φ (b k)) := by
  have hM : (rmSyl n m a b).map φ = rmSyl n m (fun k => φ (a k)) (fun k => φ (b k)) := by
    ext i j
    simp only [Matrix.map_apply, rmSyl, rmCoeffOf]
    split_ifs <;> simp
  exact (φ.map_det (rmSyl n m a b)).trans (congrArg Matrix.det hM)

lemma rmIntMul (p q r : ℕ) (a b c : ℕ → ℤ) (hr : 1 ≤ r)
    (ha : ∀ k, p < k → a k = 0) (hb : ∀ k, q < k → b k = 0) :
    rmRes (p + q) r (rmPolyMul a b) c = rmRes p r a c * rmRes q r b c := by
  classical
  let aP : ℕ → Polynomial ℤ := fun k => Polynomial.C (a k)
  let bP : ℕ → Polynomial ℤ := fun k => Polynomial.C (b k)
  let cP : ℕ → Polynomial ℤ := fun k => if k = r then Polynomial.X else Polynomial.C (c k)
  let Ppoly : Polynomial ℤ :=
    rmRes (p + q) r (rmPolyMul aP bP) cP -
      rmRes p r aP cP * rmRes q r bP cP
  have hPpoly : Ppoly = rmRes (p + q) r (rmPolyMul aP bP) cP -
      rmRes p r aP cP * rmRes q r bP cP := rfl
  have hroot : ∀ t : ℤ, t ≠ 0 → Ppoly.eval t = 0 := by
    intro t ht
    have hφ : Polynomial.evalRingHom t Ppoly = 0 := by
      rw [hPpoly, map_sub, map_mul, rmRes_map, rmRes_map, rmRes_map]
      have hinner : (fun k => Polynomial.evalRingHom t (rmPolyMul aP bP k)) =
          rmPolyMul (fun k => Polynomial.evalRingHom t (aP k)) (fun k => Polynomial.evalRingHom t (bP k)) :=
        rmPolyMul_map (Polynomial.evalRingHom t) aP bP
      rw [hinner]
      have ha_eq : (fun k => Polynomial.evalRingHom t (aP k)) = a := by
        funext k
        show (Polynomial.C (a k) : Polynomial ℤ).eval t = a k
        simp
      have hb_eq : (fun k => Polynomial.evalRingHom t (bP k)) = b := by
        funext k
        show (Polynomial.C (b k) : Polynomial ℤ).eval t = b k
        simp
      have hc_eq : (fun k => Polynomial.evalRingHom t (cP k)) =
          (fun k => if k = r then t else c k) := by
        funext k
        show (if k = r then (Polynomial.X : Polynomial ℤ) else Polynomial.C (c k)).eval t = _
        split_ifs <;> simp
      rw [ha_eq, hb_eq, hc_eq]
      have hQ := rmFieldMulNe p q r hr
        (fun k => ((a k : ℤ) : ℚ)) (fun k => ((b k : ℤ) : ℚ))
        (fun k => (((if k = r then t else c k : ℤ)) : ℚ)) (by
          intro k hk; simp [ha k hk]) (by
          intro k hk; simp [hb k hk]) (by
          simp [ht])
      have hmapRes : ∀ (n m : ℕ) (u v : ℕ → ℤ), ((rmRes n m u v : ℤ) : ℚ) =
          rmRes n m (fun k => (u k : ℚ)) (fun k => (v k : ℚ)) := by
        intro n m u v
        exact rmRes_map (Int.castRingHom ℚ) n m u v
      have hmapMul : rmPolyMul (fun k => ((a k : ℤ) : ℚ)) (fun k => ((b k : ℤ) : ℚ)) =
          (fun k => ((rmPolyMul a b k : ℤ) : ℚ)) :=
        (rmPolyMul_map (Int.castRingHom ℚ) a b).symm
      rw [hmapMul] at hQ
      rw [← hmapRes (p + q) r (rmPolyMul a b) (fun k => if k = r then t else c k),
        ← hmapRes p r a (fun k => if k = r then t else c k),
        ← hmapRes q r b (fun k => if k = r then t else c k)] at hQ
      have hZ : rmRes (p + q) r (rmPolyMul a b) (fun k => if k = r then t else c k) =
          rmRes p r a (fun k => if k = r then t else c k) *
            rmRes q r b (fun k => if k = r then t else c k) := by
        exact_mod_cast hQ
      exact sub_eq_zero.mpr hZ
    exact hφ
  have hinf : Set.Infinite {t : ℤ | Ppoly.IsRoot t} := by
    apply Set.Infinite.mono (s := {t : ℤ | t ≠ 0})
    · intro t ht
      exact hroot t ht
    · exact (Set.finite_singleton (0 : ℤ)).infinite_compl
  have hzero : Ppoly = 0 := Polynomial.eq_zero_of_infinite_isRoot Ppoly hinf
  have hev : Polynomial.evalRingHom (c r) Ppoly = Polynomial.evalRingHom (c r) 0 := by
    rw [hzero]
  rw [hPpoly, map_sub, map_mul, rmRes_map, rmRes_map, rmRes_map] at hev
  have ha_e : (fun k => Polynomial.evalRingHom (c r) (aP k)) = a := by
    funext k; show (Polynomial.C (a k) : Polynomial ℤ).eval (c r) = a k; simp
  have hb_e : (fun k => Polynomial.evalRingHom (c r) (bP k)) = b := by
    funext k; show (Polynomial.C (b k) : Polynomial ℤ).eval (c r) = b k; simp
  have hc_e : (fun k => Polynomial.evalRingHom (c r) (cP k)) = c := by
    funext k
    show (if k = r then (Polynomial.X : Polynomial ℤ) else Polynomial.C (c k)).eval (c r) = c k
    split_ifs with hk <;> simp [hk]
  rw [ha_e, hb_e, hc_e] at hev
  have hinner : (fun k => Polynomial.evalRingHom (c r) (rmPolyMul aP bP k)) =
      rmPolyMul a b := by
    rw [rmPolyMul_map, ha_e, hb_e]
  rw [hinner] at hev
  simp only [map_zero] at hev
  exact sub_eq_zero.mp hev

end IntMap

end ResultantMulAux

/-- The resultant `resultant n 0 a c` is the `n × n` diagonal determinant of `c 0`. -/
private lemma resultant_second_formal_degree_zero (n : ℕ) (a c : ℕ → ℤ) :
    resultant n 0 a c = (c 0) ^ n := by
  rw [resultant]
  have hM : sylvester n 0 a c = Matrix.diagonal (fun _ : Fin (0 + n) => c 0) := by
    ext i j
    simp only [sylvester, Matrix.diagonal_apply]
    rw [if_neg (by omega : ¬ (j : ℕ) < 0)]
    rw [coeffOf_zero]
    have hsub : (i : ℤ) - ((j : ℤ) - ((0 : ℕ) : ℤ)) = (i : ℤ) - (j : ℤ) := by simp
    rw [hsub]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (i : ℤ) - (j : ℤ) ≠ 0 := by
        intro h
        apply hij
        apply Fin.ext
        omega
      simp [hij, hne]
  rw [hM, Matrix.det_diagonal]
  simp

/-- The resultant `resultant 0 m a b` is the `m × m` diagonal determinant of `a 0`. -/
private lemma resultant_first_formal_degree_zero (m : ℕ) (a b : ℕ → ℤ) :
    resultant 0 m a b = (a 0) ^ m := by
  rw [resultant]
  have hM : sylvester 0 m a b = Matrix.diagonal (fun _ : Fin (m + 0) => a 0) := by
    ext i j
    simp only [sylvester, Matrix.diagonal_apply]
    rw [if_pos (by have := j.isLt; omega : (j : ℕ) < m)]
    rw [coeffOf_zero]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : (i : ℤ) - (j : ℤ) ≠ 0 := by
        intro h
        apply hij
        apply Fin.ext
        omega
      simp [hij, hne]
  rw [hM, Matrix.det_diagonal]
  simp

/-- 21. Example: multiplicativity of the resultant in the first argument,
`det S(f₁f₂, g; p+q, r) = det S(f₁,g;p,r) · det S(f₂,g;q,r)`, under the book's bounds
`p + r ≥ 1` and `q + r ≥ 1` (so `r = 0` is allowed when `p ≥ 1` and `q ≥ 1`).

Proof: for `r ≥ 1`, over a field and for `c r ≠ 0`, the monic-normalized polynomial
`D` of `c` has a companion-type matrix `rmY` whose powers give polynomial remainders;
the Sylvester determinant factors through `aeval (rmY c)` and multiplicativity of
`rmPoly` under `polyMul` gives the multiplicativity identity, and the general integer
statement (including `c r = 0`) follows by polynomial specialization at infinitely
many nonzero integers. For `r = 0`, both sides are diagonal determinants and reduce
to `(c 0) ^ (p + q) = (c 0) ^ p * (c 0) ^ q`. -/
theorem resultant_mul (p q r : ℕ) (a b c : ℕ → ℤ) (hpr : 1 ≤ p + r) (hqr : 1 ≤ q + r)
    (ha : ∀ k, p < k → a k = 0) (hb : ∀ k, q < k → b k = 0) (hc : ∀ k, r < k → c k = 0) :
    resultant (p + q) r (polyMul a b) c = resultant p r a c * resultant q r b c := by
  by_cases hr : r = 0
  · subst hr
    rw [resultant_second_formal_degree_zero, resultant_second_formal_degree_zero,
      resultant_second_formal_degree_zero, pow_add]
  · exact rmIntMul p q r a b c (by omega) ha hb

private noncomputable def resPolyOf (N : ℕ) (a : ℕ → ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (a k) * Polynomial.X ^ (N - k)

private lemma eval_resPolyOf (N : ℕ) (a : ℕ → ℤ) (z : ℤ) :
    Polynomial.eval z (resPolyOf N a) = evalPoly N a z := by
  rw [evalPoly, resPolyOf, Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma coeff_resPolyOf (N : ℕ) (a : ℕ → ℤ) (j : ℕ) :
    (resPolyOf N a).coeff j = if j ≤ N then a (N - j) else 0 := by
  rw [resPolyOf, Polynomial.finset_sum_coeff]
  by_cases hj : j ≤ N
  · rw [if_pos hj, Finset.sum_eq_single (N - j)]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega : j = N - (N - j))]
    · intro b hb hbne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (by
        rw [Finset.mem_range] at hb
        omega)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by rw [Finset.mem_range] at hk; omega)]

private lemma resPolyOf_mul (p q : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ k, p < k → a k = 0) (hb : ∀ k, q < k → b k = 0) :
    resPolyOf (p + q) (polyMul a b) = resPolyOf p a * resPolyOf q b := by
  ext n
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun x : ℕ × ℕ => (resPolyOf p a).coeff x.1 * (resPolyOf q b).coeff x.2) n]
  simp only [Nat.succ_eq_add_one, coeff_resPolyOf]
  by_cases hn : n ≤ p + q
  · rw [if_pos hn]
    simp only [polyMul]
    set K := p + q - n with hK
    set S2 := (Finset.range (K + 1)).filter (fun i => i ≤ p ∧ K - i ≤ q) with hS2
    set S1 := (Finset.range (n + 1)).filter (fun j => j ≤ p ∧ n - j ≤ q) with hS1
    have hL : (∑ i ∈ Finset.range (K + 1), a i * b (K - i)) = ∑ i ∈ S2, a i * b (K - i) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hni
      rw [Finset.mem_range] at hi
      by_cases hip : i ≤ p
      · by_cases hKi : K - i ≤ q
        · exfalso
          apply hni
          rw [Finset.mem_filter, Finset.mem_range]
          omega
        · rw [hb _ (by omega), mul_zero]
      · rw [ha i (by omega), zero_mul]
    have hR : (∑ x ∈ Finset.range (n + 1),
          (if x ≤ p then a (p - x) else 0) * (if n - x ≤ q then b (q - (n - x)) else 0))
        = ∑ j ∈ S1, (if j ≤ p then a (p - j) else 0) * (if n - j ≤ q then b (q - (n - j)) else 0) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hnj
      rw [Finset.mem_range] at hj
      by_cases hjp : j ≤ p
      · by_cases hjq : n - j ≤ q
        · exfalso
          apply hnj
          rw [Finset.mem_filter, Finset.mem_range]
          omega
        · rw [if_pos hjp, if_neg hjq, mul_zero]
      · rw [if_neg hjp, zero_mul]
    rw [hL, hR]
    apply Finset.sum_nbij' (fun i => p - i) (fun j => p - j)
    · intro i hi
      rw [hS2, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hi1, hi2, hi3⟩ := hi
      rw [hS1, Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      rw [hS1, Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hj1, hj2, hj3⟩ := hj
      rw [hS2, Finset.mem_filter, Finset.mem_range]
      omega
    · intro i hi
      rw [hS2, Finset.mem_filter] at hi
      have := hi.2.1
      omega
    · intro j hj
      rw [hS1, Finset.mem_filter] at hj
      have := hj.2.1
      omega
    · intro i hi
      rw [hS2, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hi1, hi2, hi3⟩ := hi
      rw [if_pos (by omega : p - i ≤ p), if_pos (by omega : n - (p - i) ≤ q)]
      have h1 : p - (p - i) = i := by omega
      have h2 : q - (n - (p - i)) = K - i := by omega
      rw [h1, h2]
  · rw [if_neg hn]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjp : j ≤ p
    · rw [if_pos hjp, if_neg (by omega : ¬ n - j ≤ q), mul_zero]
    · rw [if_neg hjp, zero_mul]

private lemma evalPoly_polyMul (p q : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ k, p < k → a k = 0) (hb : ∀ k, q < k → b k = 0) (x : ℤ) :
    evalPoly (p + q) (polyMul a b) x = evalPoly p a x * evalPoly q b x := by
  have h := congrArg (Polynomial.eval x) (resPolyOf_mul p q a b ha hb)
  rw [Polynomial.eval_mul, eval_resPolyOf, eval_resPolyOf, eval_resPolyOf] at h
  exact h

private lemma polyDeriv_support (n : ℕ) (a : ℕ → ℤ) : ∀ k, n - 1 < k → polyDeriv n a k = 0 := by
  intro k hk
  rw [polyDeriv, if_neg (by omega : ¬ k < n)]

private lemma coeffOf_eq_of_evalPoly (N : ℕ) (p q : ℕ → ℤ)
    (h : ∀ x : ℤ, evalPoly N p x = evalPoly N q x) :
    coeffOf p N = coeffOf q N := by
  have hPQ : resPolyOf N p = resPolyOf N q := by
    apply Polynomial.funext
    intro z
    rw [eval_resPolyOf, eval_resPolyOf, h z]
  have hk : ∀ k, k ≤ N → p k = q k := by
    intro k hk
    have hc := congrArg (fun P : Polynomial ℤ => P.coeff (N - k)) hPQ
    dsimp only at hc
    rw [coeff_resPolyOf, coeff_resPolyOf] at hc
    rw [if_pos (by omega : N - k ≤ N), if_pos (by omega : N - k ≤ N)] at hc
    have hidx : N - (N - k) = k := by omega
    rwa [hidx] at hc
  funext K
  unfold coeffOf
  by_cases hK : 0 ≤ K ∧ K ≤ (N : ℤ)
  · rw [if_pos hK, if_pos hK]
    exact hk K.toNat (by omega)
  · rw [if_neg hK, if_neg hK]

private lemma resultant_eq_of_coeffOf_right (n m : ℕ) (a b1 b2 : ℕ → ℤ)
    (h : coeffOf b1 m = coeffOf b2 m) : resultant n m a b1 = resultant n m a b2 := by
  unfold resultant sylvester
  congr 1
  ext i j
  dsimp only
  split_ifs
  · rfl
  · rw [h]

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Multiplicativity of the resultant in the second argument, derived from
first-argument multiplicativity (`resultant_mul`) and `resultant_swap`. -/
private theorem resultant_mul_right_aux
    (n p q : ℕ) (A B1 B2 : ℕ → ℤ) (hn : 1 ≤ n)
    (hA : ∀ k, n < k → A k = 0) (hB1 : ∀ k, p < k → B1 k = 0) (hB2 : ∀ k, q < k → B2 k = 0) :
    resultant n (p + q) A (polyMul B1 B2) = resultant n p A B1 * resultant n q A B2 := by
  have hkey := (resultant_swap n (p + q) A (polyMul B1 B2)).2
  have hm := resultant_mul p q n B1 B2 A (by omega : 1 ≤ p + n) (by omega : 1 ≤ q + n) hB1 hB2 hA
  have hs1 := (resultant_swap n p A B1).2
  have hs2 := (resultant_swap n q A B2).2
  rw [hm] at hkey
  set S : ℤ := (-1 : ℤ) ^ ((p + q) * n) with hS
  have hprod : (-1 : ℤ) ^ (p * n) * (-1 : ℤ) ^ (q * n) = S := by
    rw [hS, ← pow_add]
    congr 1
    ring
  have hSS : S * S = 1 := neg_one_pow_mul_self _
  have hsc : S * ((-1 : ℤ) ^ (p * n) * (-1 : ℤ) ^ (q * n)) = 1 := by
    rw [hprod, hSS]
  calc resultant n (p + q) A (polyMul B1 B2)
      = S * (S * resultant n (p + q) A (polyMul B1 B2)) := by
        rw [← mul_assoc, hSS, one_mul]
    _ = S * (resultant p n B1 A * resultant q n B2 A) := by
        rw [← hkey]
    _ = (S * ((-1 : ℤ) ^ (p * n) * (-1 : ℤ) ^ (q * n))) *
          (resultant n p A B1 * resultant n q A B2) := by
        rw [hs1, hs2]
        ring
    _ = _ := by rw [hsc, one_mul]

/-- Second-argument multiplicativity of the resultant: under the book's bounds
`n + p ≥ 1` and `n + q ≥ 1`,
`det S(f, g₁g₂; n, p+q) = det S(f, g₁; n, p) · det S(f, g₂; n, q)`, i.e.
`resultant n (p + q) A (polyMul B1 B2) = resultant n p A B1 * resultant n q A B2`.
For `n ≥ 1` this follows from first-argument multiplicativity (`resultant_mul`) and
`resultant_swap`; for `n = 0` both sides reduce to `(A 0) ^ (p + q) = (A 0) ^ p * (A 0) ^ q`. -/
theorem resultant_mul_right
    (n p q : ℕ) (A B1 B2 : ℕ → ℤ) (hp : 1 ≤ n + p) (hq : 1 ≤ n + q)
    (hA : ∀ k, n < k → A k = 0) (hB1 : ∀ k, p < k → B1 k = 0) (hB2 : ∀ k, q < k → B2 k = 0) :
    resultant n (p + q) A (polyMul B1 B2) = resultant n p A B1 * resultant n q A B2 := by
  by_cases hn : n = 0
  · subst hn
    rw [resultant_first_formal_degree_zero, resultant_first_formal_degree_zero,
      resultant_first_formal_degree_zero, pow_add]
  · exact resultant_mul_right_aux n p q A B1 B2 (by omega) hA hB1 hB2

private lemma polyMul_comm (a b : ℕ → ℤ) : polyMul a b = polyMul b a := by
  funext k
  unfold polyMul
  have h := Finset.sum_range_reflect (fun i => a i * b (k - i)) (k + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hk : k - (k - j) = j := by omega
  simp only [hk]
  ring

private lemma evalPoly_add (N : ℕ) (u v : ℕ → ℤ) (x : ℤ) :
    evalPoly N (fun k => u k + v k) x = evalPoly N u x + evalPoly N v x := by
  unfold evalPoly
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Resultant of `f * g` with `D(f * g)`: using `D(fg) = (Df)g + f(Dg)`, invariance under adding
a multiple of the first argument, and multiplicativity in both arguments. -/
private theorem resultant_mul_deriv_aux
    (m n : ℕ) (a b : ℕ → ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ha : ∀ k, n < k → a k = 0) (hb : ∀ k, m < k → b k = 0) :
    resultant (m + n) (m + n - 1) (polyMul a b) (polyDeriv (m + n) (polyMul a b))
      = (-1) ^ (m * n) * (resultant n m a b) ^ 2 *
        resultant n (n - 1) a (polyDeriv n a) * resultant m (m - 1) b (polyDeriv m b) := by
  have haDf : ∀ k, n - 1 < k → polyDeriv n a k = 0 := polyDeriv_support n a
  have haDg : ∀ k, m - 1 < k → polyDeriv m b k = 0 := polyDeriv_support m b
  have hDsup : ∀ k, m + n - 1 < k → polyDeriv (m + n) (polyMul a b) k = 0 :=
    polyDeriv_support (m + n) (polyMul a b)
  have heval : ∀ x : ℤ,
      evalPoly (m + n - 1) (polyDeriv (m + n) (polyMul a b)) x
        = evalPoly (m + n - 1) (fun k => polyMul (polyDeriv n a) b k + polyMul a (polyDeriv m b) k) x := by
    intro x
    rw [evalPoly_add]
    have h1 := evalPoly_polyMul (n - 1) m (polyDeriv n a) b haDf hb x
    have h2 := evalPoly_polyMul n (m - 1) a (polyDeriv m b) ha haDg x
    rw [show n - 1 + m = m + n - 1 by omega] at h1
    rw [show n + (m - 1) = m + n - 1 by omega] at h2
    rw [h1, h2]
    have hpm := polyDeriv_mul n m a b x ha hb
    unfold derivEval at hpm
    rw [Nat.add_comm n m] at hpm
    exact hpm
  have hDcoeff := coeffOf_eq_of_evalPoly (m + n - 1) _ _ heval
  have hRA : resultant n (m + n - 1) a (polyDeriv (m + n) (polyMul a b))
      = resultant n (n - 1) a (polyDeriv n a) * resultant n m a b := by
    rw [resultant_eq_of_coeffOf_right n (m + n - 1) a _ _ hDcoeff]
    have hqA : ∀ k, m + n - 1 - n < k → polyDeriv m b k = 0 := by
      intro k hk
      apply haDg k
      omega
    have hinv := (resultant_invariant n (m + n - 1) (by omega : n ≤ m + n - 1)
      a (polyMul (polyDeriv n a) b) (polyDeriv m b) ha hqA).1
    have hstep : resultant n (m + n - 1) a
          (fun k => polyMul (polyDeriv n a) b k + polyMul a (polyDeriv m b) k)
        = resultant n (m + n - 1) a (polyMul (polyDeriv n a) b) := hinv
    rw [hstep]
    have hrm := resultant_mul_right_aux n (n - 1) m a (polyDeriv n a) b hn ha haDf hb
    rw [show n - 1 + m = m + n - 1 by omega] at hrm
    exact hrm
  have hRB : resultant m (m + n - 1) b (polyDeriv (m + n) (polyMul a b))
      = resultant m n b a * resultant m (m - 1) b (polyDeriv m b) := by
    rw [resultant_eq_of_coeffOf_right m (m + n - 1) b _ _ hDcoeff]
    have hqB : ∀ k, m + n - 1 - m < k → polyDeriv n a k = 0 := by
      intro k hk
      apply haDf k
      omega
    have hinv := (resultant_invariant m (m + n - 1) (by omega : m ≤ m + n - 1)
      b (polyMul a (polyDeriv m b)) (polyDeriv n a) hb hqB).1
    have hEcomm : (fun k => polyMul (polyDeriv n a) b k + polyMul a (polyDeriv m b) k)
        = (fun k => polyMul a (polyDeriv m b) k + ∑ i ∈ Finset.range (k + 1), b i * polyDeriv n a (k - i)) := by
      funext k
      show polyMul (polyDeriv n a) b k + polyMul a (polyDeriv m b) k
        = polyMul a (polyDeriv m b) k + polyMul b (polyDeriv n a) k
      rw [polyMul_comm (polyDeriv n a) b]
      ring
    rw [hEcomm, hinv]
    have hrm := resultant_mul_right_aux m n (m - 1) b a (polyDeriv m b) hm hb ha haDg
    rw [show n + (m - 1) = m + n - 1 by omega] at hrm
    exact hrm
  have hmulTop := resultant_mul n m (m + n - 1) a b (polyDeriv (m + n) (polyMul a b))
    (by omega : 1 ≤ n + (m + n - 1)) (by omega : 1 ≤ m + (m + n - 1)) ha hb hDsup
  rw [Nat.add_comm n m] at hmulTop
  rw [hmulTop, hRA, hRB, (resultant_swap n m a b).2]
  ring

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

Proof: write `D(fg) = (Df)g + f(Dg)` (as evaluations via `polyDeriv_mul`). First-argument
multiplicativity (`resultant_mul`) splits `Res(fg, D(fg))` into `Res(f, D(fg))` and
`Res(g, D(fg))`. By `resultant_invariant` (adding the appropriate multiple of `f`, resp. `g`),
these become `Res(f, f'g)` and `Res(g, fg')`, which split by second-argument multiplicativity
(`resultant_mul_right_aux`, derived from `resultant_mul` and `resultant_swap`) into
`Res(f,f') Res(f,g)` and `Res(g,f) Res(g,g')`. Swapping `Res(g,f)` via `resultant_swap`
produces the factor `(-1)^{mn} (Res(f,g))²`. -/
theorem resultant_mul_deriv (m n : ℕ) (a b : ℕ → ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ha : ∀ k, n < k → a k = 0) (hb : ∀ k, m < k → b k = 0) (ha0 : a 0 ≠ 0) (hb0 : b 0 ≠ 0) :
    resultant (m + n) (m + n - 1) (polyMul a b) (polyDeriv (m + n) (polyMul a b))
      = (-1) ^ (m * n) * (resultant n m a b) ^ 2 *
        resultant n (n - 1) a (polyDeriv n a) * resultant m (m - 1) b (polyDeriv m b) := by
  exact resultant_mul_deriv_aux m n a b hm hn ha hb

/-! ### Root-free bridge between `res(f, f'; n, n-1)` and `Tmat` -/

private lemma discBridge_coeffOf_polyDeriv (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ) (K : ℤ) :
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
        have hle : K.toNat ≤ n := by
          exact_mod_cast (by rw [hc]; exact h.2 : ((K.toNat : ℕ) : ℤ) ≤ (n : ℤ))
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

private lemma discBridge_row_ne (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ)
    (i : Fin (n - 1 + n)) (hi : (i : ℕ) ≠ 0) (j : Fin (n - 1 + n)) :
    sylvester n (n - 1) a (polyDeriv n a) i j
      = Tmat n a (finCongr (by omega) i) (finCongr (by omega) j) := by
  rw [sylvester, Tmat]
  simp only [finCongr_apply_coe]
  by_cases hj : (j : ℕ) < n - 1
  · rw [if_pos hj, if_neg (by simpa using hi), if_pos (by omega : (j : ℕ) ≤ n - 2)]
  · rw [if_neg hj, if_neg (by simpa using hi), if_neg (by omega : ¬ (j : ℕ) ≤ n - 2)]
    rw [discBridge_coeffOf_polyDeriv n hn]
    have hsub : (i : ℤ) - ((j : ℤ) - (n - 1 : ℕ)) = (i : ℤ) - (j : ℤ) + n - 1 := by
      have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hcast]
      ring
    rw [hsub]
    ring

private lemma discBridge_row_zero (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ) (j : Fin (n - 1 + n)) :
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

private lemma discBridge_sylvester (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ) :
    sylvester n (n - 1) a (polyDeriv n a)
      = (updateRow (Tmat n a) ⟨0, by omega⟩ (fun j => a 0 * Tmat n a ⟨0, by omega⟩ j)).submatrix
          (finCongr (by omega : n - 1 + n = 2 * n - 1))
          (finCongr (by omega : n - 1 + n = 2 * n - 1)) := by
  ext i j
  rw [submatrix_apply]
  by_cases hi : (i : ℕ) = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by simpa using hi)
    have hz : finCongr (by omega : n - 1 + n = 2 * n - 1) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext
      simp
    rw [hi0, hz, updateRow_self]
    exact discBridge_row_zero n hn a j
  · have hine : finCongr (by omega : n - 1 + n = 2 * n - 1) i ≠ ⟨0, by omega⟩ := by
      intro h
      apply hi
      have hval : (finCongr (by omega : n - 1 + n = 2 * n - 1) i : ℕ) = (i : ℕ) :=
        finCongr_apply_coe _ _
      rw [h] at hval
      simpa using hval.symm
    rw [updateRow_ne hine]
    exact discBridge_row_ne n hn a i hi j

/-- Root-free identity `det S(f, Df; n, n-1) = a₀ det T(f; n)` for `n ≥ 1`. -/
private lemma discBridge_resultant_deriv (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℤ) :
    resultant n (n - 1) a (polyDeriv n a) = a 0 * (Tmat n a).det := by
  rw [resultant, discBridge_sylvester n hn a]
  rw [det_submatrix_equiv_self]
  rw [show (fun j => a 0 * Tmat n a ⟨0, by omega⟩ j) = a 0 • (Tmat n a ⟨0, by omega⟩) from by
    funext j; rw [Pi.smul_apply, smul_eq_mul]]
  rw [det_updateRow_smul, updateRow_eq_self]

private lemma discBridge_triangular_double (a : ℕ) : 2 * (a * (a - 1) / 2) = a * (a - 1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r * (a - 1), by rw [hr]; ring⟩
  · have ha : a - 1 = 2 * r := by omega
    refine ⟨a * r, ?_⟩
    rw [ha, hr]
    ring

/-- Item 22 (continued), the final discriminant conclusion of the book:
for `m, n ≥ 1` and `f, g` with nonzero leading coefficients `a 0 ≠ 0`, `b 0 ≠ 0`
(coefficients `a, b` supported below `n` and `m` respectively),
`(-1)^{(m+n)(m+n-1)/2} det T(fg; m+n)
  = (det S(f,g; n,m))² · (-1)^{n(n-1)/2} det T(f; n) · (-1)^{m(m-1)/2} det T(g; m)`.
Here `Delta k c = (-1)^{k(k-1)/2} det (Tmat k c)` is definitionally `discriminant k c`
from `063`. Proof: combine `resultant_mul_deriv` with the root-free matrix identity
`det S(h, Dh; k, k-1) = h 0 · det (Tmat k h)` (so `Delta k h = (-1)^{k(k-1)/2} det T(h)`
and `res(h, Dh) = (-1)^{k(k-1)/2} h₀ Delta k h`), use the exponent parity identity
`(m+n)(m+n-1)/2 = m(m-1)/2 + n(n-1)/2 + mn`, and cancel the nonzero product `a₀ b₀`. -/
theorem discriminant_polyMul (m n : ℕ) (a b : ℕ → ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ha : ∀ k, n < k → a k = 0) (hb : ∀ k, m < k → b k = 0) (ha0 : a 0 ≠ 0) (hb0 : b 0 ≠ 0) :
    Delta (m + n) (polyMul a b) = (resultant n m a b) ^ 2 * Delta n a * Delta m b := by
  have hN : 1 ≤ m + n := by omega
  have hpm0 : polyMul a b 0 = a 0 * b 0 := by simp [polyMul]
  have hTfg : resultant (m + n) (m + n - 1) (polyMul a b) (polyDeriv (m + n) (polyMul a b))
      = a 0 * b 0 * (Tmat (m + n) (polyMul a b)).det := by
    rw [discBridge_resultant_deriv (m + n) hN (polyMul a b), hpm0]
  have hRa := discBridge_resultant_deriv n hn a
  have hRb := discBridge_resultant_deriv m hm b
  have hmain := resultant_mul_deriv m n a b hm hn ha hb ha0 hb0
  rw [hRa, hRb] at hmain
  have hEq : a 0 * b 0 * (Tmat (m + n) (polyMul a b)).det
      = (-1 : ℤ) ^ (m * n) * (resultant n m a b) ^ 2 *
          (a 0 * (Tmat n a).det) * (b 0 * (Tmat m b).det) := hTfg.symm.trans hmain
  have hk : (m + n) * (m + n - 1) / 2 = m * (m - 1) / 2 + n * (n - 1) / 2 + m * n := by
    have h2 : 2 * ((m + n) * (m + n - 1) / 2)
        = 2 * (m * (m - 1) / 2 + n * (n - 1) / 2 + m * n) := by
      rw [discBridge_triangular_double, mul_add, mul_add,
        discBridge_triangular_double, discBridge_triangular_double]
      obtain ⟨m0, hm0⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
      obtain ⟨n0, hn0⟩ : ∃ n0, n = n0 + 1 := ⟨n - 1, by omega⟩
      subst hm0
      subst hn0
      rw [show m0 + 1 + (n0 + 1) - 1 = m0 + n0 + 1 by omega]
      simp only [Nat.add_sub_cancel]
      ring
    omega
  have hsN : (-1 : ℤ) ^ ((m + n) * (m + n - 1) / 2)
      = (-1 : ℤ) ^ (n * (n - 1) / 2) * (-1 : ℤ) ^ (m * (m - 1) / 2) * (-1 : ℤ) ^ (m * n) := by
    rw [hk, pow_add, pow_add]
    ring
  have hmn2 : (-1 : ℤ) ^ (m * n) * (-1 : ℤ) ^ (m * n) = 1 := neg_one_pow_mul_self (m * n)
  have hsprod : (-1 : ℤ) ^ ((m + n) * (m + n - 1) / 2) * (-1 : ℤ) ^ (m * n)
      = (-1 : ℤ) ^ (n * (n - 1) / 2) * (-1 : ℤ) ^ (m * (m - 1) / 2) := by
    rw [hsN, mul_assoc, hmn2, mul_one]
  show (-1 : ℤ) ^ ((m + n) * (m + n - 1) / 2) * (Tmat (m + n) (polyMul a b)).det
      = (resultant n m a b) ^ 2 *
          ((-1 : ℤ) ^ (n * (n - 1) / 2) * (Tmat n a).det) *
          ((-1 : ℤ) ^ (m * (m - 1) / 2) * (Tmat m b).det)
  apply mul_left_cancel₀ (mul_ne_zero ha0 hb0)
  linear_combination (-1 : ℤ) ^ ((m + n) * (m + n - 1) / 2) * hEq +
    (a 0 * b 0 * (resultant n m a b) ^ 2 * (Tmat n a).det * (Tmat m b).det) * hsprod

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
`s_{i+1-j}` when `j ≤ i` (with `s_k = 0` for `k < 0` in the extended convention, so
entries above the superdiagonal vanish), i.e. a lower Hessenberg matrix with
superdiagonal `1, …, ℓ-1` and power sums below it.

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

namespace Det

namespace Items28Aux

/-- The binary quadratic form `A x² + 2B xy + C y² + 2D x + 2E y + F`. -/
def form {K : Type*} [CommRing K] (A B C D E F : K) (x y : K) : K :=
  A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F

/-- The discriminant `ACF + 2BED - (AE² + CD² + FB²)` of the binary quadratic form. -/
def disc {K : Type*} [CommRing K] (A B C D E F : K) : K :=
  A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2)

/-- Existence of a factorization into two linear factors with coefficients in `K`. -/
def IsProdLin {K : Type*} [CommRing K] (A B C D E F : K) : Prop :=
  ∃ a1 a2 a3 a4 a5 a6 : K, ∀ x y : K,
    form A B C D E F x y = (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)

private lemma coeff_of_factor {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A B C D E F a1 a2 a3 a4 a5 a6 : K)
    (h : ∀ x y : K, A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F =
      (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) :
    A = a1 * a4 ∧ C = a2 * a5 ∧ F = a3 * a6 ∧
      2 * B = a1 * a5 + a2 * a4 ∧ 2 * D = a1 * a6 + a3 * a4 ∧
      2 * E = a2 * a6 + a3 * a5 := by
  have hF : F = a3 * a6 := by linear_combination h 0 0
  have hA : A = a1 * a4 := by
    apply mul_left_cancel₀ h2
    linear_combination h 1 0 + h (-1) 0 - 2 * h 0 0
  have hC : C = a2 * a5 := by
    apply mul_left_cancel₀ h2
    linear_combination h 0 1 + h 0 (-1) - 2 * h 0 0
  have hB : 2 * B = a1 * a5 + a2 * a4 := by
    linear_combination h 1 1 - h 1 0 - h 0 1 + h 0 0
  have hD : 2 * D = a1 * a6 + a3 * a4 := by
    apply mul_left_cancel₀ h2
    linear_combination h 1 0 - h (-1) 0
  have hE : 2 * E = a2 * a6 + a3 * a5 := by
    apply mul_left_cancel₀ h2
    linear_combination h 0 1 - h 0 (-1)
  exact ⟨hA, hC, hF, hB, hD, hE⟩

private lemma forward {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A B C D E F : K) (hfac : IsProdLin A B C D E F) :
    disc A B C D E F = 0 ∧
      (∃ u : K, u ^ 2 = B ^ 2 - A * C) ∧
      (∃ u : K, u ^ 2 = D ^ 2 - A * F) ∧
      (∃ u : K, u ^ 2 = E ^ 2 - C * F) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, h⟩ := hfac
  have h' : ∀ x y : K, A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F =
      (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6) := by
    simpa only [form] using h
  obtain ⟨hA, hC, hF, hB, hD, hE⟩ := coeff_of_factor h2 A B C D E F a1 a2 a3 a4 a5 a6 h'
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  subst A
  subst C
  subst F
  have hBSq : 4 * (B ^ 2 - a1 * a4 * (a2 * a5)) = (a1 * a5 - a2 * a4) ^ 2 := by
    linear_combination (2 * B + (a1 * a5 + a2 * a4)) * hB
  have hDSq : 4 * (D ^ 2 - a1 * a4 * (a3 * a6)) = (a1 * a6 - a3 * a4) ^ 2 := by
    linear_combination (2 * D + (a1 * a6 + a3 * a4)) * hD
  have hESq : 4 * (E ^ 2 - a2 * a5 * (a3 * a6)) = (a2 * a6 - a3 * a5) ^ 2 := by
    linear_combination (2 * E + (a2 * a6 + a3 * a5)) * hE
  have h22 : (2 : K) ^ 2 = 4 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ h4
    unfold disc
    linear_combination
      (-2 * B * a3 * a6 + 4 * D * E - a1 * a3 * a5 * a6 - a2 * a3 * a4 * a6) * hB +
      (-2 * D * a2 * a5 + 2 * E * a1 * a5 + 2 * E * a2 * a4 - a1 * a2 * a5 * a6 - a2 * a3 * a4 * a5) * hD +
      (-2 * E * a1 * a4 + a1 ^ 2 * a5 * a6 + a2 * a3 * a4 ^ 2) * hE
  · refine ⟨(a1 * a5 - a2 * a4) / 2, ?_⟩
    rw [div_pow, h22, div_eq_iff h4]
    linear_combination -hBSq
  · refine ⟨(a1 * a6 - a3 * a4) / 2, ?_⟩
    rw [div_pow, h22, div_eq_iff h4]
    linear_combination -hDSq
  · refine ⟨(a2 * a6 - a3 * a5) / 2, ?_⟩
    rw [div_pow, h22, div_eq_iff h4]
    linear_combination -hESq

private lemma suff_A_ne_zero {K : Type*} [Field K]
    {A B C D E F : K} (hA : A ≠ 0) (hΔ : disc A B C D E F = 0)
    (hsB : ∃ u : K, u ^ 2 = B ^ 2 - A * C)
    (hsD : ∃ u : K, u ^ 2 = D ^ 2 - A * F) :
    IsProdLin A B C D E F := by
  by_cases hBC : B ^ 2 - A * C = 0
  · -- Case (3.1): `B² - AC = 0`.
    have hC : C = B ^ 2 / A := by
      apply (eq_div_iff hA).mpr
      linear_combination -hBC
    obtain ⟨d, hd⟩ := hsD
    have hΔeq : disc A B C D E F = -((A * E - B * D) ^ 2) / A := by
      unfold disc
      rw [hC]
      field_simp [hA]
      ring
    rw [hΔeq] at hΔ
    have hAE : A * E - B * D = 0 := by
      field_simp [hA] at hΔ
      exact hΔ
    refine ⟨1, B / A, (D + d) / A, A, B, D - d, ?_⟩
    intro x y
    simp only [form]
    rw [hC]
    field_simp [hA]
    linear_combination hd + 2 * y * hAE
  · -- Case (3.2): `B² - AC ≠ 0`.
    obtain ⟨e, he⟩ := hsB
    have he0 : e ≠ 0 := by
      intro h0
      apply hBC
      rw [← he, h0]
      ring
    set l := (B * D - A * E) / e with hl_def
    have hle : e * l = B * D - A * E := by
      rw [hl_def]
      field_simp
    have hC : A * C = B ^ 2 - e ^ 2 := by
      linear_combination he
    have h1 : (D ^ 2 - A * F) * e ^ 2 - (B * D - A * E) ^ 2 =
        A * disc A B C D E F := by
      rw [he]
      unfold disc
      ring
    have hBD : (B * D - A * E) ^ 2 = e ^ 2 * l ^ 2 := by
      rw [← hle]
      ring
    have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he0
    have hl2 : l ^ 2 = D ^ 2 - A * F := by
      apply mul_left_cancel₀ he2
      linear_combination -h1 - hBD - A * hΔ
    refine ⟨1, (B + e) / A, (D + l) / A, A, B - e, D - l, ?_⟩
    intro x y
    simp only [form]
    field_simp [hA]
    linear_combination y ^ 2 * hC + 2 * y * hle + hl2

private lemma suff {K : Type*} [Field K]
    (A B C D E F : K) (hΔ : disc A B C D E F = 0)
    (hsB : ∃ u : K, u ^ 2 = B ^ 2 - A * C)
    (hsD : ∃ u : K, u ^ 2 = D ^ 2 - A * F)
    (hsE : ∃ u : K, u ^ 2 = E ^ 2 - C * F) :
    IsProdLin A B C D E F := by
  by_cases hA : A = 0
  · by_cases hC : C = 0
    · -- Cases (1) (`A = B = C = 0`) and (2) (`A = C = 0, B ≠ 0`).
      by_cases hB : B = 0
      · subst A; subst B; subst C
        refine ⟨0, 0, 1, 2 * D, 2 * E, F, ?_⟩
        intro x y
        simp only [form]
        ring
      · subst A; subst C
        refine ⟨1, 0, E / B, 0, 2 * B, 2 * D, ?_⟩
        intro x y
        simp only [form]
        have hΔ' := hΔ
        unfold disc at hΔ'
        field_simp [hB] at hΔ'
        have hBF : B * F = 2 * D * E := by
          apply mul_left_cancel₀ hB
          linear_combination -hΔ'
        field_simp [hB]
        linear_combination hBF
    · -- Case (4): `A = 0`, `C ≠ 0`; swap `x` and `y`.
      have hΔswap : disc C B A E D F = 0 := by
        unfold disc at hΔ ⊢
        linear_combination hΔ
      have hsBswap : ∃ u : K, u ^ 2 = B ^ 2 - C * A := by
        obtain ⟨u, hu⟩ := hsB
        exact ⟨u, by linear_combination hu⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, hg⟩ :=
        suff_A_ne_zero hC hΔswap hsBswap hsE
      refine ⟨a2, a1, a3, a5, a4, a6, ?_⟩
      intro x y
      have h := hg y x
      simp only [form] at h ⊢
      linear_combination h
  · exact suff_A_ne_zero hA hΔ hsB hsD

private lemma pqr_nonneg {p q r : ℝ} (hqr : 0 ≤ q * r) (hrp : 0 ≤ r * p)
    (hpq : 0 ≤ p * q) (hsum : 0 ≤ p + q + r) : 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r := by
  have hp : 0 ≤ p := by
    by_contra hp
    push_neg at hp
    have hr : r ≤ 0 := by
      by_contra hr
      push_neg at hr
      have := mul_neg_of_pos_of_neg hr hp
      linarith
    have hq : q ≤ 0 := by
      by_contra hq
      push_neg at hq
      have := mul_neg_of_neg_of_pos hp hq
      linarith
    linarith
  have hq : 0 ≤ q := by
    by_contra hq
    push_neg at hq
    have hr : r ≤ 0 := by
      by_contra hr
      push_neg at hr
      have := mul_neg_of_neg_of_pos hq hr
      linarith
    have hp' : p ≤ 0 := by
      by_contra hp'
      push_neg at hp'
      have := mul_neg_of_pos_of_neg hp' hq
      linarith
    linarith
  have hr : 0 ≤ r := by
    by_contra hr
    push_neg at hr
    have hq' : q ≤ 0 := by
      by_contra hq'
      push_neg at hq'
      have := mul_neg_of_pos_of_neg hq' hr
      linarith
    have hp' : p ≤ 0 := by
      by_contra hp'
      push_neg at hp'
      have := mul_neg_of_neg_of_pos hr hp'
      linarith
    linarith
  exact ⟨hp, hq, hr⟩

private lemma real_sum_nonneg_iff_squares {A B C D E F : ℝ}
    (hΔ : A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) = 0) :
    0 ≤ (D ^ 2 - A * F) + (B ^ 2 - A * C) + (E ^ 2 - C * F) ↔
      (∃ u : ℝ, u ^ 2 = B ^ 2 - A * C) ∧
      (∃ u : ℝ, u ^ 2 = D ^ 2 - A * F) ∧
      (∃ u : ℝ, u ^ 2 = E ^ 2 - C * F) := by
  have hid1 : (D ^ 2 - A * F) * (B ^ 2 - A * C) - (B * D - A * E) ^ 2 =
      A * (A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2)) := by ring
  have hid2 : (E ^ 2 - C * F) * (B ^ 2 - A * C) - (B * E - C * D) ^ 2 =
      C * (A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2)) := by ring
  have hid3 : (E ^ 2 - C * F) * (D ^ 2 - A * F) - (D * E - B * F) ^ 2 =
      F * (A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2)) := by ring
  rw [hΔ, mul_zero] at hid1 hid2 hid3
  have he1 := sub_eq_zero.mp hid1
  have he2 := sub_eq_zero.mp hid2
  have he3 := sub_eq_zero.mp hid3
  constructor
  · intro hsum
    have huv : 0 ≤ (D ^ 2 - A * F) * (B ^ 2 - A * C) := by
      rw [he1]; exact sq_nonneg _
    have hrp : 0 ≤ (E ^ 2 - C * F) * (D ^ 2 - A * F) := by
      rw [he3]; exact sq_nonneg _
    have hqr : 0 ≤ (B ^ 2 - A * C) * (E ^ 2 - C * F) := by
      rw [mul_comm (B ^ 2 - A * C) (E ^ 2 - C * F), he2]
      exact sq_nonneg _
    obtain ⟨hp, hq, hr⟩ := pqr_nonneg hqr hrp huv hsum
    exact ⟨⟨Real.sqrt _, Real.sq_sqrt hq⟩, ⟨Real.sqrt _, Real.sq_sqrt hp⟩,
      ⟨Real.sqrt _, Real.sq_sqrt hr⟩⟩
  · rintro ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩, ⟨u3, hu3⟩⟩
    have h1 : 0 ≤ B ^ 2 - A * C := by rw [← hu1]; exact sq_nonneg u1
    have h2 : 0 ≤ D ^ 2 - A * F := by rw [← hu2]; exact sq_nonneg u2
    have h3 : 0 ≤ E ^ 2 - C * F := by rw [← hu3]; exact sq_nonneg u3
    linarith

end Items28Aux

/-- 28. Example: let `K` be a field with `2 ≠ 0` (in particular `ℚ`, `ℝ` or `ℂ`), and
`f(x, y) = A x² + 2B xy + C y² + 2D x + 2E y + F`. If `f` factors over `K` into linear factors
`a₁x + a₂y + a₃` and `a₄x + a₅y + a₆`, then `Δ = ACF + 2BED - (AE² + CD² + FB²) = 0` and
`B² - AC`, `D² - AF`, `E² - CF` are all squares of elements of `K` (with witnesses
`(a₁a₅ - a₂a₄)/2`, `(a₁a₆ - a₃a₄)/2`, `(a₂a₆ - a₃a₅)/2`). Over `ℝ`, `x² + y²` has `Δ = 0`
and `B² - AC = -1`, yet `-1` is not a square in `ℝ` and `x² + y²` is not a product of two
real linear factors. -/
theorem quad_form_factorization_28 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A B C D E F : K) :
    ((∃ a1 a2 a3 a4 a5 a6 : K, ∀ x y : K,
        A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F =
          (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) →
      A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) = 0 ∧
        (∃ u : K, u ^ 2 = B ^ 2 - A * C) ∧
        (∃ u : K, u ^ 2 = D ^ 2 - A * F) ∧
        (∃ u : K, u ^ 2 = E ^ 2 - C * F)) ∧
    (Items28Aux.disc (1 : ℝ) 0 1 0 0 0 = 0 ∧
      (¬ ∃ u : ℝ, u ^ 2 = -1) ∧
      ¬ ∃ a1 a2 a3 a4 a5 a6 : ℝ, ∀ x y : ℝ,
        x ^ 2 + y ^ 2 = (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hfac
    apply Items28Aux.forward h2 A B C D E F
    simpa only [Items28Aux.IsProdLin, Items28Aux.form] using hfac
  · norm_num [Items28Aux.disc]
  · rintro ⟨u, hu⟩
    have := sq_nonneg u
    linarith
  · rintro ⟨a1, a2, a3, a4, a5, a6, h⟩
    have hfac : Items28Aux.IsProdLin (1 : ℝ) 0 1 0 0 0 := by
      refine ⟨a1, a2, a3, a4, a5, a6, ?_⟩
      intro x y
      simp only [Items28Aux.form]
      linear_combination h x y
    obtain ⟨-, hsB, -, -⟩ :=
      Items28Aux.forward (by norm_num : (2 : ℝ) ≠ 0) 1 0 1 0 0 0 hfac
    obtain ⟨u, hu⟩ := hsB
    have hneg : u ^ 2 = -1 := by linear_combination hu
    have := sq_nonneg u
    linarith

/-- 29. Theorem: for `K ∈ {ℚ, ℝ, ℂ}` — stated for any field `K` with `2 ≠ 0` — and
`A B C D E F : K`, the quadratic form `A x² + 2B xy + C y² + 2D x + 2E y + F` is a product
`(a₁x + a₂y + a₃)(a₄x + a₅y + a₆)` of two linear polynomials with coefficients in `K` if and
only if `Δ = ACF + 2BED - (AE² + CD² + FB²) = 0` and `B² - AC`, `D² - AF`, `E² - CF` are all
squares of elements of `K`. -/
theorem quad_form_factors_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (A B C D E F : K) :
    (∃ a1 a2 a3 a4 a5 a6 : K, ∀ x y : K,
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F =
        (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) ↔
    A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) = 0 ∧
      (∃ u : K, u ^ 2 = B ^ 2 - A * C) ∧
      (∃ u : K, u ^ 2 = D ^ 2 - A * F) ∧
      (∃ u : K, u ^ 2 = E ^ 2 - C * F) := by
  constructor
  · intro hfac
    have hf : Items28Aux.IsProdLin A B C D E F := by
      simpa only [Items28Aux.IsProdLin, Items28Aux.form] using hfac
    exact Items28Aux.forward h2 A B C D E F hf
  · rintro ⟨hΔ, hsB, hsD, hsE⟩
    have hΔ' : Items28Aux.disc A B C D E F = 0 := hΔ
    have hf := Items28Aux.suff A B C D E F hΔ' hsB hsD hsE
    simpa only [Items28Aux.IsProdLin, Items28Aux.form] using hf

/-- 30. Example: for real numbers `p, q, r` with `qr ≥ 0`, `rp ≥ 0`, `pq ≥ 0` and
`p + q + r ≥ 0`, we have `p ≥ 0`, `q ≥ 0` and `r ≥ 0`. -/
theorem nonneg_of_pairwise_mul_nonneg {p q r : ℝ}
    (hqr : q * r ≥ 0) (hrp : r * p ≥ 0) (hpq : p * q ≥ 0) (hsum : p + q + r ≥ 0) :
    0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r :=
  Items28Aux.pqr_nonneg hqr hrp hpq hsum

/-- 31. Example: for real `A B C D E F`, `M = [[A, B, D], [B, C, E], [D, E, F]]` satisfies
`adj (adj M) = det M · M` with `adj M` and `det M = Δ` as displayed, giving the three
cofactor identities `(D² - AF)(B² - AC) - (BD - AE)² = AΔ`,
`(E² - CF)(B² - AC) - (BE - CD)² = CΔ` and `(E² - CF)(D² - AF) - (DE - BF)² = FΔ`. When `Δ = 0`,
their pairwise products are squares, hence non-negative, so by the preceding example
`(D² - AF) + (B² - AC) + (E² - CF) ≥ 0` implies all three of `B² - AC`, `D² - AF`, `E² - CF`
are non-negative (and conversely, squares in `ℝ` are non-negative, so their sum is
non-negative). -/
theorem minor_identities_and_sum_31 (A B C D E F : ℝ) :
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![A, B, D; B, C, E; D, E, F]
    M.adjugate =
        !![C * F - E ^ 2, D * E - B * F, B * E - C * D;
           D * E - B * F, A * F - D ^ 2, B * D - A * E;
           B * E - C * D, B * D - A * E, A * C - B ^ 2] ∧
      M.adjugate.adjugate = M.det • M ∧
      M.det = A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) ∧
      (D ^ 2 - A * F) * (B ^ 2 - A * C) - (B * D - A * E) ^ 2 =
        A * (A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2)) ∧
      (E ^ 2 - C * F) * (B ^ 2 - A * C) - (B * E - C * D) ^ 2 =
        C * (A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2)) ∧
      (E ^ 2 - C * F) * (D ^ 2 - A * F) - (D * E - B * F) ^ 2 =
        F * (A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2)) ∧
      (A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) = 0 →
        (0 ≤ (D ^ 2 - A * F) + (B ^ 2 - A * C) + (E ^ 2 - C * F) ↔
          (∃ u : ℝ, u ^ 2 = B ^ 2 - A * C) ∧
          (∃ u : ℝ, u ^ 2 = D ^ 2 - A * F) ∧
          (∃ u : ℝ, u ^ 2 = E ^ 2 - C * F))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.adjugate_fin_three] <;> ring
  · simpa using Matrix.adjugate_adjugate
      (!![A, B, D; B, C, E; D, E, F] : Matrix (Fin 3) (Fin 3) ℝ) (by decide)
  · rw [Matrix.det_fin_three]
    simp
    ring
  · ring
  · ring
  · ring
  · intro hΔ
    exact Items28Aux.real_sum_nonneg_iff_squares hΔ

/-- Over `ℝ`, the three square conditions of `quad_form_factors_iff` may be replaced by
`(D² - AF) + (B² - AC) + (E² - CF) ≥ 0` (under `Δ = 0`, and overall for the equivalence of
factorization). -/
theorem quad_form_factors_iff_real_sum (A B C D E F : ℝ) :
    (∃ a1 a2 a3 a4 a5 a6 : ℝ, ∀ x y : ℝ,
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F =
        (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) ↔
    A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) = 0 ∧
      0 ≤ (D ^ 2 - A * F) + (B ^ 2 - A * C) + (E ^ 2 - C * F) := by
  rw [quad_form_factors_iff (by norm_num : (2 : ℝ) ≠ 0)]
  constructor
  · rintro ⟨hΔ, hs⟩
    exact ⟨hΔ, (Items28Aux.real_sum_nonneg_iff_squares hΔ).mpr hs⟩
  · rintro ⟨hΔ, hsum⟩
    exact ⟨hΔ, (Items28Aux.real_sum_nonneg_iff_squares hΔ).mp hsum⟩

/-- Explicit instantiation of `quad_form_factors_iff` over `ℚ`. -/
theorem quad_form_factors_iff_rat (A B C D E F : ℚ) :
    (∃ a1 a2 a3 a4 a5 a6 : ℚ, ∀ x y : ℚ,
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F =
        (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) ↔
    A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) = 0 ∧
      (∃ u : ℚ, u ^ 2 = B ^ 2 - A * C) ∧
      (∃ u : ℚ, u ^ 2 = D ^ 2 - A * F) ∧
      (∃ u : ℚ, u ^ 2 = E ^ 2 - C * F) :=
  quad_form_factors_iff (by norm_num) A B C D E F

/-- Explicit instantiation of `quad_form_factors_iff` over `ℝ`. -/
theorem quad_form_factors_iff_real (A B C D E F : ℝ) :
    (∃ a1 a2 a3 a4 a5 a6 : ℝ, ∀ x y : ℝ,
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F =
        (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) ↔
    A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) = 0 ∧
      (∃ u : ℝ, u ^ 2 = B ^ 2 - A * C) ∧
      (∃ u : ℝ, u ^ 2 = D ^ 2 - A * F) ∧
      (∃ u : ℝ, u ^ 2 = E ^ 2 - C * F) :=
  quad_form_factors_iff (by norm_num) A B C D E F

/-- Explicit instantiation of `quad_form_factors_iff` over `ℂ`. -/
theorem quad_form_factors_iff_complex (A B C D E F : ℂ) :
    (∃ a1 a2 a3 a4 a5 a6 : ℂ, ∀ x y : ℂ,
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F =
        (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) ↔
    A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) = 0 ∧
      (∃ u : ℂ, u ^ 2 = B ^ 2 - A * C) ∧
      (∃ u : ℂ, u ^ 2 = D ^ 2 - A * F) ∧
      (∃ u : ℂ, u ^ 2 = E ^ 2 - C * F) :=
  quad_form_factors_iff (by norm_num) A B C D E F

/-- Over `ℂ`, every number is a square, so Theorem `quad_form_factors_iff` reduces to `Δ = 0`
alone (recovering the opening complex factorization recall). -/
theorem quad_form_factors_iff_complex_disc (A B C D E F : ℂ) :
    (∃ a1 a2 a3 a4 a5 a6 : ℂ, ∀ x y : ℂ,
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F =
        (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) ↔
    A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) = 0 := by
  rw [quad_form_factors_iff_complex]
  constructor
  · exact fun h => h.1
  · intro hΔ
    refine ⟨hΔ, ?_, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (B ^ 2 - A * C) (n := 2) (by norm_num)
      exact ⟨w, hw⟩
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (D ^ 2 - A * F) (n := 2) (by norm_num)
      exact ⟨w, hw⟩
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (E ^ 2 - C * F) (n := 2) (by norm_num)
      exact ⟨w, hw⟩

end Det
