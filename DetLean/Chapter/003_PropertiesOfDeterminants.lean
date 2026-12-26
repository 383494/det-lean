import DetLean.Chapter.«002_Determinants»

/-!
# Properties of determinants

The Kronecker `δ` and the identity matrix, uniqueness of the decomposition of
vectors into columns or rows of the identity, normalisation, expansion about any
column, multilinearity, alternation and antisymmetry in the columns, the
uniqueness of the determinant function, the row versions of all of these,
Laplace expansion along rows, the full expansion with fixed rows, and the row
swap sign rule.
-/

namespace Det

open Matrix
/-! ## Scaffolding -/

/-- The chapter's determinant agrees with Mathlib's. -/
private lemma det_eq_det (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : det n A = A.det :=
  det_eq_mathlib n A

/-- Expansion about any row, via Mathlib's `det_succ_row`. -/
private lemma det_expansion_any_row_of_mathlib (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) :
    det n A = ∑ j : Fin n, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * A i j * det (n - 1) (minor A i j) := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    rw [det_eq_det, Matrix.det_succ_row A i]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (A.submatrix i.succAbove j.succAbove).det = det (k + 1 - 1) (minor A i j) := by
      rw [det_eq_det]
      rfl
    rw [h]

/-! ## 3.1 The Kronecker `δ` and the identity matrix -/

/-- 3.1 Definition (`δ`-notation): `δ i j = 0` if `i ≠ j`, and `1` if `i = j`. -/
def delta (i j : ℕ) : ℤ := if i = j then 1 else 0

/-- 3.2 Definition (identity matrix): the `n`-level identity matrix `Iₙ` has
`[Iₙ]_{i,j} = δ i j`. -/
def identityMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => delta i.val j.val
/-- `δ` depends only on whether the indices are equal. -/
private lemma delta_eq {n : ℕ} (i j : Fin n) : delta i.val j.val = if i = j then 1 else 0 := by
  rw [delta]
  by_cases h : i = j
  · subst h
    simp
  · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp [h, hv]

/-- The `j`-th column of the identity matrix has a `1` in position `i` exactly when `i = j`. -/
private lemma col_identity_apply {n : ℕ} (i j : Fin n) :
    col (Fin n) (Fin n) (identityMatrix n) j i 0 = if i = j then (1 : ℤ) else 0 :=
  delta_eq i j

/-- The `i`-th row of the identity matrix has a `1` in position `j` exactly when `i = j`. -/
private lemma row_identity_apply {n : ℕ} (i j : Fin n) :
    row (Fin n) (Fin n) (identityMatrix n) i 0 j = if i = j then (1 : ℤ) else 0 :=
  delta_eq i j

/-- A linear combination of the columns of the identity matrix is the column of coefficients. -/
private lemma sum_smul_col_identity {n : ℕ} (c : Fin n → ℤ) :
    (∑ j : Fin n, c j • col (Fin n) (Fin n) (identityMatrix n) j) = fun i _ => c i := by
  ext i k
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  rw [Matrix.sum_apply i 0 Finset.univ]
  have hterm : ∀ j : Fin n, (c j • col (Fin n) (Fin n) (identityMatrix n) j) i 0
      = if i = j then c j else 0 := by
    intro j
    rw [Matrix.smul_apply, smul_eq_mul, col_identity_apply]
    by_cases h : i = j <;> simp [h]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  rw [Finset.sum_ite_eq]
  simp

/-- A linear combination of the rows of the identity matrix is the row of coefficients. -/
private lemma sum_smul_row_identity {n : ℕ} (c : Fin n → ℤ) :
    (∑ i : Fin n, c i • row (Fin n) (Fin n) (identityMatrix n) i) = fun _ j => c j := by
  ext k j
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  rw [Matrix.sum_apply 0 j Finset.univ]
  have hterm : ∀ i : Fin n, (c i • row (Fin n) (Fin n) (identityMatrix n) i) 0 j
      = if j = i then c i else 0 := by
    intro i
    rw [Matrix.smul_apply, smul_eq_mul, row_identity_apply]
    by_cases h : j = i
    · subst h
      simp
    · have h' : i ≠ j := fun hh => h hh.symm
      simp [h, h']
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [Finset.sum_ite_eq]
  simp


/-- 3.3 Example: the identity matrices of levels `1`, `2`, `3`; in general `Iₙ`
has `n` ones and `n² - n` zeros, the ones being exactly where the row and
column indices coincide. -/
theorem example_identity (n : ℕ) :
    identityMatrix 1 = !![1] ∧
      identityMatrix 2 = !![1, 0; 0, 1] ∧
      identityMatrix 3 = !![1, 0, 0; 0, 1, 0; 0, 0, 1] ∧
      (∑ i : Fin n, ∑ j : Fin n, identityMatrix n i j) = (n : ℤ) ∧
      (∑ i : Fin n, ∑ j : Fin n, (1 - identityMatrix n i j)) = (n : ℤ) ^ 2 - n := by
  have hdelta : ∀ i j : Fin n, identityMatrix n i j = if i = j then (1 : ℤ) else 0 := by
    intro i j
    simp only [identityMatrix, delta]
    by_cases h : i = j
    · subst h
      simp
    · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
      simp [h, hv]
  have h1 : identityMatrix 1 = !![1] := by
    ext i j
    fin_cases i; fin_cases j; rfl
  have h2 : identityMatrix 2 = !![1, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h3 : identityMatrix 3 = !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · simp [hdelta]
  · have h : ∀ i : Fin n, (∑ j : Fin n, (1 - identityMatrix n i j)) = (n : ℤ) - 1 := by
      intro i
      rw [Finset.sum_sub_distrib]
      simp [hdelta]
    calc (∑ i : Fin n, ∑ j : Fin n, (1 - identityMatrix n i j))
        = ∑ _i : Fin n, ((n : ℤ) - 1) := Finset.sum_congr rfl fun i _ => h i
      _ = (n : ℤ) * ((n : ℤ) - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n : ℤ) ^ 2 - n := by ring

/-! ## 3.4 Decomposing vectors along the identity -/

/-- 3.4 Theorem: an `n × 1` matrix can be written, in exactly one way, as a sum
of scalar multiples of the columns of `Iₙ`. -/
theorem column_decomposition_unique (n : ℕ) (x : Matrix (Fin n) (Fin 1) ℤ) :
    ∃! c : Fin n → ℤ,
      x = ∑ j : Fin n, c j • col (Fin n) (Fin n) (identityMatrix n) j := by
  refine ⟨fun j => x j 0, ?_, ?_⟩
  · show x = ∑ j : Fin n, x j 0 • col (Fin n) (Fin n) (identityMatrix n) j
    rw [sum_smul_col_identity]
    ext i k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rfl
  · intro c hc
    funext i
    have h := congrFun (congrFun hc i) 0
    rw [sum_smul_col_identity] at h
    exact h.symm

/-- 3.5 Example: `[6, 2, 8]ᵀ = 6e₁ + 2e₂ + 8e₃`, where `e₁, e₂, e₃` are the
columns of `I₃`. -/
theorem example_column_decomposition :
    (!![6; 2; 8] : Matrix (Fin 3) (Fin 1) ℤ)
      = ∑ j : Fin 3, (![6, 2, 8] j) • col (Fin 3) (Fin 3) (identityMatrix 3) j := by
  decide +kernel

/-- 3.6 Theorem: a `1 × n` matrix can be written, in exactly one way, as a sum
of scalar multiples of the rows of `Iₙ`. -/
theorem row_decomposition_unique (n : ℕ) (y : Matrix (Fin 1) (Fin n) ℤ) :
    ∃! c : Fin n → ℤ,
      y = ∑ i : Fin n, c i • row (Fin n) (Fin n) (identityMatrix n) i := by
  refine ⟨fun i => y 0 i, ?_, ?_⟩
  · show y = ∑ i : Fin n, y 0 i • row (Fin n) (Fin n) (identityMatrix n) i
    rw [sum_smul_row_identity]
    ext k j
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    rfl
  · intro c hc
    funext i
    have h := congrFun (congrFun hc 0) i
    rw [sum_smul_row_identity] at h
    exact h.symm

/-! ## 3.7 Normalisation and expansion about any column -/

/-- 3.7 Theorem (normalisation): the determinant of the identity matrix is
`1`. -/
theorem det_identity (n : ℕ) : det n (identityMatrix n) = 1 := by
  rw [det_eq_det]
  suffices h : identityMatrix n = 1 by rw [h, Matrix.det_one]
  ext i j
  rw [identityMatrix, delta, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp [h, hv]

/-- 3.8 Theorem: expansion about any column. For `1 ≤ j ≤ n`,
`det A = ∑ᵢ (-1)^{i+j} [A]_{i,j} det A(i|j)`. -/
theorem det_expansion_any_column (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    det n A = ∑ i : Fin n, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * A i j * det (n - 1) (minor A i j) := by
  exact expansion_about_any_column n hn A j

/-! ## 3.9 Column multilinearity, alternation and antisymmetry -/

/-- 3.9 Theorem (multilinearity): the determinant is multilinear as a function
of the columns. -/
theorem det_multilinear_columns (n : ℕ) (j : Fin n) (A : Matrix (Fin n) (Fin n) ℤ)
    (x y : Fin n → ℤ) (s t : ℤ) :
    det n (A.updateCol j (fun i => s * x i + t * y i))
      = s * det n (A.updateCol j x) + t * det n (A.updateCol j y) := by
  rw [det_eq_det, det_eq_det, det_eq_det]
  have hfun : (fun i => s * x i + t * y i) = (s • x) + (t • y) := by
    funext i
    simp [Pi.add_apply, Pi.smul_apply]
  rw [hfun, det_updateCol_add, det_updateCol_smul, det_updateCol_smul]

/-- 3.10 Theorem (alternation): if a square matrix has two equal columns, its
determinant is `0`. -/
theorem det_alternating_columns (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n)
    (hpq : p ≠ q) (h : ∀ i, A i p = A i q) : det n A = 0 := by
  rw [det_eq_det]
  exact Matrix.det_zero_of_column_eq hpq h

/-- 3.11 Theorem (antisymmetry): swapping the columns `p` and `q` with `p < q`
changes the sign of the determinant. -/
theorem det_antisymmetric_columns (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n)
    (hpq : p < q) : det n (A.submatrix id (Equiv.swap p q)) = -det n A := by
  rw [det_eq_det, det_eq_det, Matrix.det_permute', Equiv.Perm.sign_swap (ne_of_lt hpq)]
  norm_num

/-! ## 3.12–3.14 The determinant function -/

/-- 3.12 Theorem: if `f` is multilinear and alternating in the columns, then
`f A = f I · det A`; if moreover `f I = 1`, then `f` is the determinant. -/
theorem det_unique_of_multilinear_alternating (n : ℕ) (f : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hml : ∀ (j : Fin n) (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (s t : ℤ),
      f (A.updateCol j (fun i => s * x i + t * y i))
        = s * f (A.updateCol j x) + t * f (A.updateCol j y))
    (halt : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n), p ≠ q →
      (∀ i, A i p = A i q) → f A = 0)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    f A = f 1 * det n A ∧ (f 1 = 1 → f A = det n A) := by
  have hmain : ∀ A : Matrix (Fin n) (Fin n) ℤ, f A = f 1 * det n A := by
    intro A
    let F : (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ :=
      { toFun := fun v => f fun i j => v j i
        map_update_add' := by
          intro inst v k x y
          cases Subsingleton.elim inst (instDecidableEqFin n)
          have h := @hml k (Matrix.of fun i j => v j i) x y 1 1
          simp only [one_mul] at h
          rw [show (fun i => x i + y i) = (x + y) from rfl] at h
          have e1 : (fun i j => Function.update v k (x + y) j i)
              = (Matrix.of fun i j => v j i).updateCol k (fun i => x i + y i) := by
            funext i j
            rw [Matrix.updateCol_apply]
            by_cases hj : j = k <;> simp [hj]
          have e2 : (fun i j => Function.update v k x j i)
              = (Matrix.of fun i j => v j i).updateCol k x := by
            funext i j
            rw [Matrix.updateCol_apply]
            by_cases hj : j = k <;> simp [hj]
          have e3 : (fun i j => Function.update v k y j i)
              = (Matrix.of fun i j => v j i).updateCol k y := by
            funext i j
            rw [Matrix.updateCol_apply]
            by_cases hj : j = k <;> simp [hj]
          rw [e1, e2, e3]
          exact h
        map_update_smul' := by
          intro inst v k c x
          cases Subsingleton.elim inst (instDecidableEqFin n)
          have h := @hml k (Matrix.of fun i j => v j i) x 0 c 0
          simp only [Pi.zero_apply, mul_zero, add_zero, smul_eq_mul] at h
          have e1 : (fun i j => Function.update v k (c • x) j i)
              = (Matrix.of fun i j => v j i).updateCol k (c • x) := by
            funext i j
            rw [Matrix.updateCol_apply]
            by_cases hj : j = k <;> simp [hj]
          have e2 : (fun i j => Function.update v k x j i)
              = (Matrix.of fun i j => v j i).updateCol k x := by
            funext i j
            rw [Matrix.updateCol_apply]
            by_cases hj : j = k <;> simp [hj]
          rw [e1, e2]
          simpa [smul_eq_mul] using h
        map_eq_zero_of_eq' := by
          intro v i j hij hne
          exact halt (fun i j => v j i) i j hne (fun t => congrFun hij t) }
    have h := AlternatingMap.eq_smul_basis_det F (e := Pi.basisFun ℤ (Fin n))
    have hv := congrFun (congrArg DFunLike.coe h) (fun j => fun i => A i j)
    simp only [AlternatingMap.smul_apply, Pi.basisFun_apply] at hv
    have hF : F (fun j => fun i => A i j) = f A := rfl
    have hFe : F (Pi.basisFun ℤ (Fin n)) = f 1 := by
      show f (fun i j => (Pi.basisFun ℤ (Fin n)) j i) = f 1
      congr 1
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
    have hdet : (Pi.basisFun ℤ (Fin n)).det (fun j => fun i => A i j) = det n A := by
      rw [Pi.basisFun_det_apply, det_eq_det]
      exact Matrix.det_transpose A
    rw [hF, hFe, hdet] at hv
    exact hv
  refine ⟨hmain A, fun h1 => ?_⟩
  rw [hmain A, h1, one_mul]

/-- 3.13 Theorem: if `f` satisfies normalisation, column multilinearity and
column alternation, then `f` is the determinant function. -/
theorem det_eq_of_normalised_multilinear_alternating (n : ℕ)
    (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hnorm : f 1 = 1)
    (hml : ∀ (j : Fin n) (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (s t : ℤ),
      f (A.updateCol j (fun i => s * x i + t * y i))
        = s * f (A.updateCol j x) + t * f (A.updateCol j y))
    (halt : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n), p ≠ q →
      (∀ i, A i p = A i q) → f A = 0)
    (A : Matrix (Fin n) (Fin n) ℤ) : f A = det n A := by
  exact (det_unique_of_multilinear_alternating n f hml halt A).2 hnorm

/-- 3.14 Definition: a determinant function on `n`-level matrices is a
function satisfying normalisation, multilinearity and alternation in the
columns. -/
def determinantFunction (n : ℕ) (f : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  f 1 = 1 ∧
    (∀ (j : Fin n) (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (s t : ℤ),
      f (A.updateCol j (fun i => s * x i + t * y i))
        = s * f (A.updateCol j x) + t * f (A.updateCol j y)) ∧
    (∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n), p ≠ q →
      (∀ i, A i p = A i q) → f A = 0)

/-! ## 3.15–3.17 Row expansion and transpose -/

/-- 3.15 Theorem: expansion about row `1`,
`det A = ∑ⱼ (-1)^{1+j} [A]_{1,j} det A(1|j)`. -/
theorem det_expansion_row_one (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    det n A = ∑ j : Fin n,
      (-1 : ℤ) ^ (0 + (j : ℕ)) * A ⟨0, hn⟩ j * det (n - 1) (minor A ⟨0, hn⟩ j) := by
  have h := det_expansion_any_row_of_mathlib n A ⟨0, hn⟩
  simpa using h

/-- 3.16 Theorem: `det Aᵀ = det A`. -/
theorem det_transpose_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    det n (Aᵀ) = det n A := by
  rw [det_eq_det, det_eq_det]
  exact Matrix.det_transpose A

/-- 3.17 Theorem: expansion about any row. For `1 ≤ i ≤ n`,
`det A = ∑ⱼ (-1)^{i+j} [A]_{i,j} det A(i|j)`. -/
theorem det_expansion_any_row (n : ℕ) (_hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    det n A = ∑ j : Fin n, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * A i j * det (n - 1) (minor A i j) := by
  exact det_expansion_any_row_of_mathlib n A i

/-! ## 3.18–3.23 Row multilinearity, alternation and antisymmetry -/

/-- 3.18 Theorem (multilinearity): the determinant is multilinear as a function
of the rows. -/
theorem det_multilinear_rows (n : ℕ) (i : Fin n) (A : Matrix (Fin n) (Fin n) ℤ)
    (x y : Fin n → ℤ) (s t : ℤ) :
    det n (A.updateRow i (fun j => s * x j + t * y j))
      = s * det n (A.updateRow i x) + t * det n (A.updateRow i y) := by
  rw [det_eq_det, det_eq_det, det_eq_det]
  have hfun : (fun j => s * x j + t * y j) = (s • x) + (t • y) := by
    funext j
    simp [Pi.add_apply, Pi.smul_apply]
  rw [hfun, det_updateRow_add, det_updateRow_smul, det_updateRow_smul]

/-- 3.19 Theorem (alternation): if a square matrix has two equal rows, its
determinant is `0`. -/
theorem det_alternating_rows (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n)
    (hpq : p ≠ q) (h : ∀ j, A p j = A q j) : det n A = 0 := by
  rw [det_eq_det]
  exact Matrix.det_zero_of_row_eq hpq (funext h)

/-- 3.20 Theorem (antisymmetry): swapping the rows `p` and `q` with `p < q`
changes the sign of the determinant. -/
theorem det_antisymmetric_rows (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n)
    (hpq : p < q) : det n (A.submatrix (Equiv.swap p q) id) = -det n A := by
  rw [det_eq_det, det_eq_det, Matrix.det_permute, Equiv.Perm.sign_swap (ne_of_lt hpq)]
  norm_num

/-- 3.21 Theorem: if `f` is multilinear and alternating in the rows, then
`f A = f I · det A`; in particular if `f I = 1`, then `f` is the determinant. -/
theorem det_unique_of_row_multilinear_alternating (n : ℕ) (f : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hml : ∀ (i : Fin n) (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (s t : ℤ),
      f (A.updateRow i (fun j => s * x j + t * y j))
        = s * f (A.updateRow i x) + t * f (A.updateRow i y))
    (halt : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n), p ≠ q →
      (∀ j, A p j = A q j) → f A = 0)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    f A = f 1 * det n A ∧ (f 1 = 1 → f A = det n A) := by
  let f' : Matrix (Fin n) (Fin n) ℤ → ℤ := fun B => f Bᵀ
  have hml' : ∀ (j : Fin n) (B : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (s t : ℤ),
      f' (B.updateCol j (fun i => s * x i + t * y i))
        = s * f' (B.updateCol j x) + t * f' (B.updateCol j y) := by
    intro j B x y s t
    have e : (B.updateCol j (fun i => s * x i + t * y i))ᵀ
        = Bᵀ.updateRow j (fun i => s * x i + t * y i) :=
      updateRow_transpose.symm
    have e1 : (B.updateCol j x)ᵀ = Bᵀ.updateRow j x :=
      updateRow_transpose.symm
    have e2 : (B.updateCol j y)ᵀ = Bᵀ.updateRow j y :=
      updateRow_transpose.symm
    show f ((B.updateCol j (fun i => s * x i + t * y i))ᵀ) = _
    rw [e]
    show f (Bᵀ.updateRow j (fun i => s * x i + t * y i))
      = s * f ((B.updateCol j x)ᵀ) + t * f ((B.updateCol j y)ᵀ)
    rw [e1, e2]
    exact hml j Bᵀ x y s t
  have halt' : ∀ (B : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n), p ≠ q →
      (∀ i, B i p = B i q) → f' B = 0 := by
    intro B p q hpq h
    show f Bᵀ = 0
    apply halt Bᵀ p q hpq
    intro j
    rw [transpose_apply, transpose_apply]
    exact h j
  have h1 : f' 1 = f 1 := by
    show f (1ᵀ) = f 1
    rw [transpose_one]
  have hmain := det_unique_of_multilinear_alternating n f' hml' halt' Aᵀ
  have hdet : det n Aᵀ = det n A := det_transpose_eq n A
  constructor
  · have h := hmain.1
    rw [h1, hdet] at h
    exact h
  · intro hf
    have h := hmain.2 (by rw [h1]; exact hf)
    rw [hdet] at h
    exact h

/-- 3.22 Theorem: if `f` satisfies normalisation, row multilinearity and row
alternation, then `f` is the determinant function. -/
theorem det_eq_of_normalised_row_multilinear_alternating (n : ℕ)
    (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hnorm : f 1 = 1)
    (hml : ∀ (i : Fin n) (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (s t : ℤ),
      f (A.updateRow i (fun j => s * x j + t * y j))
        = s * f (A.updateRow i x) + t * f (A.updateRow i y))
    (halt : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n), p ≠ q →
      (∀ j, A p j = A q j) → f A = 0)
    (A : Matrix (Fin n) (Fin n) ℤ) : f A = det n A := by
  exact (det_unique_of_row_multilinear_alternating n f hml halt A).2 hnorm

/-- 3.23 Definition: a determinant function on `n`-level matrices, described
by the row versions of normalisation, multilinearity and alternation. -/
def determinantFunctionRows (n : ℕ) (f : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  f 1 = 1 ∧
    (∀ (i : Fin n) (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (s t : ℤ),
      f (A.updateRow i (fun j => s * x j + t * y j))
        = s * f (A.updateRow i x) + t * f (A.updateRow i y)) ∧
    (∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n), p ≠ q →
      (∀ j, A p j = A q j) → f A = 0)

/-! ## 3.24–3.26 Laplace expansion along rows, full expansion, row swaps -/

/-- 3.24 Theorem (Laplace expansion along rows): for `i₁ < ⋯ < i_k`,
`det A = ∑_{j₁<⋯<j_k} det(A{i₁,…,i_k}{j₁,…,j_k})
 (-1)^{i₁+⋯+i_k+j₁+⋯+j_k} det A({i₁,…,i_k}|{j₁,…,j_k})`. -/
theorem laplace_rows (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (i : Finset (Fin n)) (hi : i.card = k) :
    det n A = ∑ J : {J : Finset (Fin n) // J.card = k},
      det k (submatrixSel k k A (i.orderEmbOfFin hi) (J.1.orderEmbOfFin J.2)) *
        (-1 : ℤ) ^ (i.sum (fun r => (r : ℕ)) + J.1.sum (fun j => (j : ℕ))) *
        det (n - k) ((submatrixDel A i J.1).submatrix
          (finCongr (by rw [hi])) (finCongr (by rw [J.2]))) := by
  have h := laplace n hn k hk hkn Aᵀ i hi
  rw [det_eq_det] at h
  rw [Matrix.det_transpose] at h
  rw [det_eq_det]
  rw [h]
  apply Finset.sum_congr rfl
  intro J _
  have h1 : det k (submatrixSel k k Aᵀ (J.1.orderEmbOfFin J.2) (i.orderEmbOfFin hi))
      = det k (submatrixSel k k A (i.orderEmbOfFin hi) (J.1.orderEmbOfFin J.2)) := by
    rw [det_eq_det, det_eq_det]
    have e : submatrixSel k k Aᵀ (J.1.orderEmbOfFin J.2) (i.orderEmbOfFin hi)
        = (submatrixSel k k A (i.orderEmbOfFin hi) (J.1.orderEmbOfFin J.2))ᵀ := by
      ext p q
      simp [submatrixSel, transpose_apply]
    rw [e, Matrix.det_transpose]
  have h2 : det (n - k) ((submatrixDel Aᵀ J.1 i).submatrix
        (finCongr (by rw [J.2])) (finCongr (by rw [hi])))
      = det (n - k) ((submatrixDel A i J.1).submatrix
          (finCongr (by rw [hi])) (finCongr (by rw [J.2]))) := by
    rw [det_eq_det, det_eq_det]
    have e : (submatrixDel Aᵀ J.1 i).submatrix (finCongr (by rw [J.2])) (finCongr (by rw [hi]))
        = ((submatrixDel A i J.1).submatrix
            (finCongr (by rw [hi])) (finCongr (by rw [J.2])))ᵀ := by
      ext p q
      simp [submatrixDel, transpose_apply]
    rw [e, Matrix.det_transpose]
  rw [h1, h2, add_comm]

/-- 3.25 Theorem (full expansion with fixed rows): for distinct
`i₁, …, iₙ`,
`det A = ∑_{j₁,…,jₙ distinct} s(i₁,…,iₙ) s(j₁,…,jₙ) [A]_{i₁,j₁} ⋯ [A]_{iₙ,jₙ}`. -/
theorem fullExpansion_rows (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n → Fin n) (hi : Function.Injective i) :
    det n A = ∑ σ : Equiv.Perm (Fin n),
      s (List.ofFn fun p => ((i p : Fin n) : ℤ)) *
        s (List.ofFn fun p => ((σ p : Fin n) : ℤ)) *
        ∏ p : Fin n, A (i p) (σ p) := by
  have h := (fullExpansion n hn Aᵀ i hi).1
  rw [det_eq_det] at h
  rw [Matrix.det_transpose] at h
  rw [det_eq_det]
  rw [h]
  apply Finset.sum_congr rfl
  intro σ _
  have hp : ∏ p : Fin n, Aᵀ (σ p) (i p) = ∏ p : Fin n, A (i p) (σ p) :=
    Finset.prod_congr rfl fun p _ => rfl
  rw [hp]
  ring

/-- 3.25 Theorem, second "in particular" clause (`i_p = p`): since `s(1,…,n) = 1`,
`det A = ∑_{j} s(j₁,…,jₙ) [A]_{1,j₁} ⋯ [A]_{n,jₙ}`. -/
theorem fullExpansion_rows_identity (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    det n A = ∑ σ : Equiv.Perm (Fin n),
      s (List.ofFn fun p => ((σ p : Fin n) : ℤ)) * ∏ p : Fin n, A p (σ p) := by
  have h := fullExpansion_rows n hn A id Function.injective_id
  have hs : s (List.ofFn fun p => ((id p : Fin n) : ℤ)) = 1 := by
    have h1 : permSign n 1 = 1 := by simp [permSign]
    rw [permSign_eq_s] at h1
    rw [← h1]
    congr 1
  rw [hs] at h
  simpa using h

/-- 3.26 Theorem: the row swap sign rule. If `A` has rows `a₁, …, aₙ` and
`ℓ₁, …, ℓₙ` is a permutation of `1, …, n`, then
`det [a_{ℓ₁}; …; a_{ℓₙ}] = s(ℓ₁,…,ℓₙ) det A`. -/
theorem rowSwap_sign (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (ℓ : Fin n → Fin n)
    (hℓ : Function.Injective ℓ) :
    det n (fromRows n n (fun i => row (Fin n) (Fin n) A (ℓ i)))
      = s (List.ofFn fun i => ((ℓ i : Fin n) : ℤ)) * det n A := by
  have h2 := columnSwap n Aᵀ ℓ hℓ
  have h3 : det n (fromColumns n n (fun j => col (Fin n) (Fin n) Aᵀ (ℓ j)))
      = det n (fromRows n n (fun i => row (Fin n) (Fin n) A (ℓ i))) := by
    rw [det_eq_det, det_eq_det]
    exact (Matrix.det_transpose _).symm
  rw [h3] at h2
  have h4 : det n Aᵀ = det n A := by
    rw [det_eq_det, det_eq_det]
    exact Matrix.det_transpose A
  rw [h4] at h2
  exact h2

end Det
