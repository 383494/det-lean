import DetLean.Prelude
import DetLean.Permutation
import DetLean.Matrix.Basic
import DetLean.Determinant.Definition
import Mathlib.Tactic

/-!
# Determinants

Matrices and their basic operations; the determinant of a square matrix,
defined recursively along the first column; expansion about any column; the
generalised Laplace expansion; the full expansion; matrices assembled from
columns or rows; and the effect of permuting the columns.
-/

namespace Det

open Matrix

/-! ## 2.1 Matrices and their entries -/

/-- 2.1 Definition (阵 / matrix): an `m × n` matrix is a rectangular array of
entries; its size is the pair `(m, n)`; its `i`-th row and `j`-th column are
the `1 × n` and `m × 1` matrices displayed below; `[A]_{i,j}` is the
`(i, j)`-entry; an `n × n` matrix is an `n`-level matrix; and two matrices are
equal when they have the same size and equal entries. -/
def entry {m n : Type} (A : Matrix m n ℤ) (i : m) (j : n) : ℤ := A i j

/-- The `i`-th row of an `m × n` matrix, as a `1 × n` matrix. -/
def row (m n : Type) (A : Matrix m n ℤ) (i : m) : Matrix (Fin 1) n ℤ := fun _ j => A i j

/-- The `j`-th column of an `m × n` matrix, as an `m × 1` matrix. -/
def col (m n : Type) (A : Matrix m n ℤ) (j : n) : Matrix m (Fin 1) ℤ := fun i _ => A i j

/-- 2.2 Theorem: matrix equality is reflexive, and from `A = C` and `B = C`
one gets `B = A`. -/
theorem matrix_eq_refl_symm {m n : Type} (A B C : Matrix m n ℤ) :
    A = A ∧ (A = C → B = C → B = A) := by
  exact ⟨rfl, fun h1 h2 => h2.trans h1.symm⟩

/-- 2.3 Definition (转置 / transpose): the transpose `Aᵀ` of an `m × n`
matrix is the `n × m` matrix with `[Aᵀ]_{i,j} = [A]_{j,i}`. -/
def transpose {m n : Type} (A : Matrix m n ℤ) : Matrix n m ℤ := Aᵀ

/-- 2.4 Example: for an `m × n` matrix `A`, `Aᵀ` is `n × m`, with
`[Aᵀ]_{i,j} = [A]_{j,i}`; each row of `Aᵀ` corresponds to a column of `A`, and
interchanging the rows and columns of `A` gives `Aᵀ`. -/
theorem example_transpose (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin n) (j : Fin m) :
    transpose A i j = A j i := rfl

/-- 2.5 Theorem: `(Aᵀ)ᵀ = A`. -/
theorem transpose_transpose' (m n : Type) (A : Matrix m n ℤ) :
    transpose (transpose A) = A := by
  exact Matrix.transpose_transpose A

/-! ## 2.6 Submatrices -/

/-- The sorted list of a finset of `Fin m` is the increasing list of its elements. -/
private theorem sort_fin_eq_filter (m : ℕ) (t : Finset (Fin m)) :
    t.sort (· ≤ ·) = (List.finRange m).filter (fun x => x ∈ t) := by
  have hnod : ((List.finRange m).filter (fun x => x ∈ t)).Nodup :=
    (List.nodup_finRange m).filter _
  have hsorted : List.Sorted (· ≤ ·) ((List.finRange m).filter (fun x => x ∈ t)) :=
    List.Pairwise.filter _ (List.Pairwise.imp (fun h => le_of_lt h) (List.pairwise_lt_finRange m))
  have htf : ((List.finRange m).filter (fun x => x ∈ t)).toFinset = t := by
    ext x
    simp
  conv_lhs => rw [← htf]
  exact (List.toFinset_sort (r := (· ≤ ·)) hnod).mpr hsorted

/-- 2.6 Definition (子阵, 1 / submatrix, 1): deleting rows `i₁, …, iₛ` and
columns `j₁, …, jₜ` from an `m × n` matrix leaves an
`(m - s) × (n - t)` matrix, the position of the remaining entries unchanged. -/
def submatrixDel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (is : Finset (Fin m))
    (js : Finset (Fin n)) : Matrix (Fin (m - is.card)) (Fin (n - js.card)) ℤ :=
  A.submatrix
    (fun i => ((isᶜ.orderEmbOfFin (by rw [Finset.card_compl]; simp)) i : Fin m))
    (fun j => ((jsᶜ.orderEmbOfFin (by rw [Finset.card_compl]; simp)) j : Fin n))

/-- 2.7 Example: for `A = [[1,4,7,10],[2,5,8,11],[3,6,9,12]]`,
`A({1}|{2}) = [[2,8,11],[3,9,12]]`, `A({2,3}|{4}) = [1, 4, 7]`, and
`A({3,1}|{4,2}) = A({1,3}|{2,4}) = [2, 8]`. -/
theorem example_delete :
    submatrixDel (!![1, 4, 7, 10; 2, 5, 8, 11; 3, 6, 9, 12] : Matrix (Fin 3) (Fin 4) ℤ) {0} {1}
        = !![2, 8, 11; 3, 9, 12] ∧
      submatrixDel (!![1, 4, 7, 10; 2, 5, 8, 11; 3, 6, 9, 12] : Matrix (Fin 3) (Fin 4) ℤ) {1, 2} {3}
        = !![1, 4, 7] ∧
      submatrixDel (!![1, 4, 7, 10; 2, 5, 8, 11; 3, 6, 9, 12] : Matrix (Fin 3) (Fin 4) ℤ) {2, 0} {3, 1}
        = submatrixDel (!![1, 4, 7, 10; 2, 5, 8, 11; 3, 6, 9, 12] : Matrix (Fin 3) (Fin 4) ℤ) {0, 2} {1, 3} ∧
      submatrixDel (!![1, 4, 7, 10; 2, 5, 8, 11; 3, 6, 9, 12] : Matrix (Fin 3) (Fin 4) ℤ) {0, 2} {1, 3}
        = !![2, 8] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [submatrixDel, Matrix.submatrix_apply, id_eq, Finset.orderEmbOfFin_apply,
      sort_fin_eq_filter]
    <;> decide

/-- 2.8 Definition (子阵, 2 / submatrix, 2): the `s × t` matrix formed by the
entries in rows `i₁, …, iₛ` and columns `j₁, …, jₜ`, arranged in the original
order. -/
def submatrixSel {m n : ℕ} (s t : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (i : Fin s → Fin m) (j : Fin t → Fin n) : Matrix (Fin s) (Fin t) ℤ :=
  fun p q => A (i p) (j q)

/-- 2.9 Example: for the same `3 × 4` matrix, `A{2}{3} = [8]`,
`A{1}{1,3} = [1, 7]`, and `A{3,1}{4,2} = A{1,3}{2,4} = [[4,10],[6,12]]`;
because of the "original order" in the definition, this is not
`[[[A]_{3,4}, [A]_{3,2}], [[A]_{1,4}, [A]_{1,2}]] = [[12,6],[10,4]]`. -/
theorem example_select :
    submatrixSel 1 1 (!![1, 4, 7, 10; 2, 5, 8, 11; 3, 6, 9, 12] : Matrix (Fin 3) (Fin 4) ℤ)
        (fun _ => 1) (fun _ => 2) = !![8] ∧
      submatrixSel 1 2 (!![1, 4, 7, 10; 2, 5, 8, 11; 3, 6, 9, 12] : Matrix (Fin 3) (Fin 4) ℤ)
        (fun _ => 0) (fun p => ![0, 2] p) = !![1, 7] ∧
      submatrixSel 2 2 (!![1, 4, 7, 10; 2, 5, 8, 11; 3, 6, 9, 12] : Matrix (Fin 3) (Fin 4) ℤ)
        (fun p => ![0, 2] p) (fun q => ![1, 3] q) = !![4, 10; 6, 12] ∧
      submatrixSel 2 2 (!![1, 4, 7, 10; 2, 5, 8, 11; 3, 6, 9, 12] : Matrix (Fin 3) (Fin 4) ℤ)
        (fun p => ![0, 2] p) (fun q => ![1, 3] q) ≠ !![12, 6; 10, 4] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    rfl
  · ext i j
    fin_cases i
    fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [submatrixSel] at h00

/-! ## 2.10 Matrix addition and scalar multiplication -/

/-- 2.10 Definition (阵的加法 / matrix addition): for matrices `A`, `B` of the
same size, `[A + B]_{i,j} = [A]_{i,j} + [B]_{i,j}`. -/
def matAdd {m n : Type} (A B : Matrix m n ℤ) : Matrix m n ℤ := A + B

/-- 2.11 Example: `[[1,3,5],[2,4,6]] + [[7,8,9],[10,11,12]] = [[8,11,14],[12,15,18]]`. -/
theorem example_add :
    matAdd (!![1, 3, 5; 2, 4, 6] : Matrix (Fin 2) (Fin 3) ℤ)
        (!![7, 8, 9; 10, 11, 12] : Matrix (Fin 2) (Fin 3) ℤ) = !![8, 11, 14; 12, 15, 18] := by
  decide +kernel

/-- 2.12 Definition (阵的数乘 / scalar multiplication): `[kA]_{i,j} = k[A]_{i,j}`. -/
def matSmul {m n : Type} (k : ℤ) (A : Matrix m n ℤ) : Matrix m n ℤ := k • A

/-- 2.13 Example: `7 [[1,3,5],[2,4,6]] = [[7,21,35],[14,28,42]]`. -/
theorem example_smul :
    matSmul 7 (!![1, 3, 5; 2, 4, 6] : Matrix (Fin 2) (Fin 3) ℤ)
      = !![7, 21, 35; 14, 28, 42] := by
  decide +kernel

/-! ## 2.14 The determinant -/

/-- 2.14 Definition (行列式 / determinant): `det A = [A]_{1,1}` for a
`1`-level matrix, and `det A = ∑ᵢ (-1)^{i+1} [A]_{i,1} det A(i|1)` for
`n ≥ 2`, defined recursively. -/
def det (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : ℤ := detRec n A

/-- 2.15 Example: for a `1`-level matrix `A = [a]`, `det A = [A]_{1,1} = a`. -/
theorem example_det_one (A : Matrix (Fin 1) (Fin 1) ℤ) : det 1 A = A 0 0 := by
  exact detRec_one A

/-- 2.16 Example: for `A = [[a, c], [b, d]]`, `det A = ad - bc` (the
diagonal rule for `2`-level matrices). -/
theorem example_det_two (A : Matrix (Fin 2) (Fin 2) ℤ) :
    det 2 A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  exact detRec_two A

/-- 2.17 Example: for a `3`-level matrix the recursive definition yields six
signed terms, i.e. the rule of Sarrus:
`[A]₁₁[A]₂₂[A]₃₃ + [A]₂₁[A]₃₂[A]₁₃ + [A]₃₁[A]₁₂[A]₂₃
 - [A]₁₁[A]₃₂[A]₂₃ - [A]₂₁[A]₁₂[A]₃₃ - [A]₃₁[A]₂₂[A]₁₃`. -/
theorem example_det_three (A : Matrix (Fin 3) (Fin 3) ℤ) :
    det 3 A =
      A 0 0 * A 1 1 * A 2 2 + A 1 0 * A 2 1 * A 0 2 + A 2 0 * A 0 1 * A 1 2
        - A 0 0 * A 2 1 * A 1 2 - A 1 0 * A 0 1 * A 2 2 - A 2 0 * A 1 1 * A 0 2 := by
  show detRec 3 A = _
  rw [det_eq_mathlib, Matrix.det_fin_three]
  ring

/-- 2.18 Example: for a `4`-level matrix the recursive definition gives
`24` signed terms, namely `∑_σ s(σ) ∏_p [A]_{σ(p),p}` over the `24`
permutations `σ`; the general formula for `n ≥ 4` is not worth memorising. -/
theorem example_det_four (A : Matrix (Fin 4) (Fin 4) ℤ) :
    det 4 A = ∑ σ : Equiv.Perm (Fin 4),
      s (List.ofFn fun p => ((σ p : Fin 4) : ℤ)) * ∏ p : Fin 4, A (σ p) p := by
  show detRec 4 A = _
  rw [det_eq_zigzag]
  rfl

/-! ## 2.19 Expansion about any column -/

/-- 2.19 Theorem: expansion about any column. For an `n`-level matrix `A`
with `n ≥ 1` and `1 ≤ j ≤ n`,
`det A = ∑ᵢ (-1)^{i+j} [A]_{i,j} det A(i|j)`. -/
theorem expansion_about_any_column (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    det n A = ∑ i : Fin n, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * A i j * det (n - 1) (minor A i j) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  show detRec (n' + 1) A = _
  rw [det_eq_mathlib, Matrix.det_succ_column]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hminor : det (n' + 1 - 1) (minor A i j) = (A.submatrix i.succAbove j.succAbove).det := by
    show detRec n' (minor A i j) = _
    rw [det_eq_mathlib]
    rfl
  rw [hminor]

/-! ## 2.20 Laplace expansion -/

/-- 2.20 Theorem (Laplace expansion): for `j₁ < ⋯ < j_k`,
`det A = ∑_{i₁<⋯<i_k} det(A{i₁,…,i_k}{j₁,…,j_k})
 (-1)^{i₁+⋯+i_k+j₁+⋯+j_k} det A({i₁,…,i_k}|{j₁,…,j_k})`. -/
theorem laplace (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (j : Finset (Fin n)) (hj : j.card = k) :
    det n A = ∑ I : {I : Finset (Fin n) // I.card = k},
      det k (submatrixSel k k A (I.1.orderEmbOfFin I.2) (j.orderEmbOfFin hj)) *
        (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + j.sum (fun i => (i : ℕ))) *
        det (n - k) ((submatrixDel A I.1 j).submatrix (finCongr (by rw [I.2])) (finCongr (by rw [hj]))) := by
  sorry

/-- 2.21 Example: for `A = [[1,5,8,16],[2,6,10,15],[3,7,11,13],[4,9,12,14]]`,
the determinant computed by Laplace expansion along columns `1, 2` is `1`. -/
theorem example_laplace :
    det 4 (!![1, 5, 8, 16; 2, 6, 10, 15; 3, 7, 11, 13; 4, 9, 12, 14] : Matrix (Fin 4) (Fin 4) ℤ)
      = 1 := by
  decide +kernel

/-- 2.22 Example: for a `4`-level matrix with columns `a, a', a, a'` (and
similarly for the rows), expanding along columns `1, 2` in two ways gives
`det A = 0`. -/
theorem example_laplace_repeat (a a' b b' c c' d d' : ℤ) :
    det 4 (!![a, a', a, a'; b, b', b, b'; c, c', c, c'; d, d', d, d'] : Matrix (Fin 4) (Fin 4) ℤ)
      = 0 := by
  show detRec 4 _ = 0
  rw [det_eq_mathlib]
  have h : (!![a, a', a, a'; b, b', b, b'; c, c', c, c'; d, d', d, d'] : Matrix (Fin 4) (Fin 4) ℤ)
      = (!![a, a', a, a'; b, b', b, b'; c, c', c, c'; d, d', d, d'] : Matrix (Fin 4) (Fin 4) ℤ).submatrix id (Equiv.swap 0 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> (first | rfl | simp [Equiv.swap_apply_def])
  have hs : ((Equiv.swap (0 : Fin 4) 2).sign : ℤ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]
    rfl
  have key : (!![a, a', a, a'; b, b', b, b'; c, c', c, c'; d, d', d, d'] : Matrix (Fin 4) (Fin 4) ℤ).det
      = -(!![a, a', a, a'; b, b', b, b'; c, c', c, c'; d, d', d, d'] : Matrix (Fin 4) (Fin 4) ℤ).det := by
    conv_lhs => rw [h]
    rw [Matrix.det_permute', hs]
    ring
  linarith [key]

/-! ## 2.23 Full expansion -/

/-- 2.23 Theorem (full expansion): for distinct `j₁, …, jₙ`,
`det A = ∑_{i₁,…,iₙ distinct} s(i₁,…,iₙ) s(j₁,…,jₙ) [A]_{i₁,j₁} ⋯ [A]_{iₙ,jₙ}`;
in particular, with `j_p = p` and `s(1,…,n) = 1`,
`det A = ∑_{i₁,…,iₙ distinct} s(i₁,…,iₙ) [A]_{i₁,1} ⋯ [A]_{iₙ,n}`. -/
theorem fullExpansion (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n → Fin n) (hj : Function.Injective j) :
    (det n A = ∑ σ : Equiv.Perm (Fin n),
      s (List.ofFn fun p => ((σ p : Fin n) : ℤ)) * s (List.ofFn fun p => ((j p : Fin n) : ℤ)) *
        ∏ p : Fin n, A (σ p) (j p)) ∧
    (det n A = ∑ σ : Equiv.Perm (Fin n),
      s (List.ofFn fun p => ((σ p : Fin n) : ℤ)) * ∏ p : Fin n, A (σ p) p) := by
  have he : ∀ p : Fin n, (Equiv.ofBijective j ⟨hj, Finite.surjective_of_injective hj⟩) p = j p :=
    fun p => rfl
  constructor
  · show detRec n A = _
    rw [det_eq_mathlib]
    let e : Fin n ≃ Fin n := Equiv.ofBijective j ⟨hj, Finite.surjective_of_injective hj⟩
    have he' : ∀ p, e p = j p := he
    have hsign : s (List.ofFn fun p => ((j p : Fin n) : ℤ)) = ((Equiv.Perm.sign e : ℤˣ) : ℤ) := by
      rw [show ((Equiv.Perm.sign e : ℤˣ) : ℤ) = permSign n e from rfl, permSign_eq_s]
      exact congrArg s (List.ofFn_inj.mpr (funext fun p => congrArg (fun x : Fin n => (x : ℤ)) (he' p).symm))
    have hdet' : A.det = ((Equiv.Perm.sign e : ℤˣ) : ℤ) * (A.submatrix id e).det := by
      rw [Matrix.det_permute']
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h
      · rw [h]
        simp
      · rw [h]
        have h3 : (↑((-1 : ℤˣ)) : ℤ) = -1 := rfl
        rw [h3]
        ring
    rw [hdet', Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def]
    have hsign2 : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = s (List.ofFn fun p => ((σ p : Fin n) : ℤ)) := by
      rw [show ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = permSign n σ from rfl, permSign_eq_s]
    rw [hsign2, hsign]
    have hprod : ∏ p : Fin n, (A.submatrix id e) (σ p) p = ∏ p : Fin n, A (σ p) (j p) := by
      apply Finset.prod_congr rfl
      intro p _
      rw [Matrix.submatrix_apply, he' p, id]
    rw [hprod]
    have hz : (s (List.ofFn fun p => ((σ p : Fin n) : ℤ))) • (∏ p : Fin n, A (σ p) (j p))
        = (s (List.ofFn fun p => ((σ p : Fin n) : ℤ))) * ∏ p : Fin n, A (σ p) (j p) := by
      exact zsmul_eq_mul _ _
    rw [hz]
    ring
  · show detRec n A = _
    rw [det_eq_mathlib, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsign : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = s (List.ofFn fun p => ((σ p : Fin n) : ℤ)) := by
      rw [show ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = permSign n σ from rfl, permSign_eq_s]
    have hz : (Equiv.Perm.sign σ) • (∏ i, A (σ i) i)
        = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, A (σ i) i := Units.smul_def _ _
    rw [hz, hsign]

/-- 2.24 Example: applying the full expansion to a `1`-level matrix gives
`det A = [A]_{1,1}`. -/
theorem example_full_one (A : Matrix (Fin 1) (Fin 1) ℤ) : det 1 A = A 0 0 := by
  exact detRec_one A

/-- 2.25 Example: for a `2`-level matrix the index pairs are `(1,2)`, `(2,1)`
with signs `s(1,2) = 1`, `s(2,1) = -1`, giving
`det A = [A]_{1,1}[A]_{2,2} - [A]_{2,1}[A]_{1,2}`. -/
theorem example_full_two (A : Matrix (Fin 2) (Fin 2) ℤ) :
    det 2 A = A 0 0 * A 1 1 - A 1 0 * A 0 1 := by
  show detRec 2 A = _
  rw [detRec_two]
  ring

/-- 2.26 Example: for a `3`-level matrix the six permutations are
`(1,2,3), (2,3,1), (3,1,2)` with sign `1` and `(1,3,2), (2,1,3), (3,2,1)`
with sign `-1`, giving the six-term formula. -/
theorem example_full_three (A : Matrix (Fin 3) (Fin 3) ℤ) :
    det 3 A =
      A 0 0 * A 1 1 * A 2 2 + A 1 0 * A 2 1 * A 0 2 + A 2 0 * A 0 1 * A 1 2
        - A 0 0 * A 2 1 * A 1 2 - A 1 0 * A 0 1 * A 2 2 - A 2 0 * A 1 1 * A 0 2 := by
  show detRec 3 A = _
  rw [det_eq_mathlib, Matrix.det_fin_three]
  ring

/-- 2.27 Example: for a `4`-level matrix the full expansion lists the `24`
permutations with their signs, agreeing with the earlier recursive
computation. -/
theorem example_full_four (A : Matrix (Fin 4) (Fin 4) ℤ) :
    det 4 A = ∑ σ : Equiv.Perm (Fin 4),
      s (List.ofFn fun p => ((σ p : Fin 4) : ℤ)) * ∏ p : Fin 4, A (σ p) p := by
  show detRec 4 A = _
  rw [det_eq_zigzag]
  rfl

/-! ## 2.28 Matrices from columns -/

/-- 2.28 Definition: for `n` column matrices `c₁, …, cₙ` (each `m × 1`),
`[c₁, …, cₙ]` is the `m × n` matrix with
`[[c₁ ⋯ cₙ]]_{i,j} = [c_j]_{i,1}`. -/
def fromColumns (m n : ℕ) (cs : Fin n → Matrix (Fin m) (Fin 1) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => cs j i 0

/-- 2.29 Example: for `c₁ = [1,2,3]ᵀ`, `c₂ = [4,6,9]ᵀ`, `c₃ = [8,5,7]ᵀ`,
`c₄ = [10,11,12]ᵀ`, `[c₁,c₂,c₃,c₄] = [[1,4,8,10],[2,6,5,11],[3,9,7,12]]`. -/
theorem example_fromColumns :
    fromColumns 3 4 ![!![1; 2; 3], !![4; 6; 9], !![8; 5; 7], !![10; 11; 12]]
      = !![1, 4, 8, 10; 2, 6, 5, 11; 3, 9, 7, 12] := by
  decide +kernel

/-- 2.30 Theorem: `[c₁,…,cₙ] + [d₁,…,dₙ] = [c₁+d₁,…,cₙ+dₙ]` and
`k[c₁,…,cₙ] = [kc₁,…,kcₙ]`. -/
theorem fromColumns_add_smul (m n : ℕ) (cs ds : Fin n → Matrix (Fin m) (Fin 1) ℤ) (k : ℤ) :
    fromColumns m n (fun j => cs j + ds j)
        = fromColumns m n cs + fromColumns m n ds ∧
      fromColumns m n (fun j => k • cs j) = k • fromColumns m n cs := by
  constructor <;> ext i j <;> rfl

/-- 2.31 Example: for `c₁ = [1,2,3]ᵀ`, `c₂ = [4,6,9]ᵀ`, `c₃ = [8,5,7]ᵀ`,
`det[c₁,c₂,c₃] = det [[1,4,8],[2,6,5],[3,9,7]] = 1`. -/
theorem example_det_columns :
    det 3 (fromColumns 3 3 ![!![1; 2; 3], !![4; 6; 9], !![8; 5; 7]])
      = det 3 (!![1, 4, 8; 2, 6, 5; 3, 9, 7]) ∧
    det 3 (fromColumns 3 3 ![!![1; 2; 3], !![4; 6; 9], !![8; 5; 7]]) = 1 := by
  decide +kernel

/-! ## 2.32 Matrices from rows -/

/-- 2.32 Definition: for `m` row matrices `r₁, …, rₘ` (each `1 × n`),
`[r₁; …; rₘ]` is the `m × n` matrix with `[[r₁; …; rₘ]]_{i,j} = [r_i]_{1,j}`. -/
def fromRows (m n : ℕ) (rs : Fin m → Matrix (Fin 1) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => rs i 0 j

/-- 2.33 Theorem: `[r₁;…;rₘ] + [s₁;…;sₘ] = [r₁+s₁;…;rₘ+sₘ]` and
`k[r₁;…;rₘ] = [kr₁;…;krₘ]`. -/
theorem fromRows_add_smul (m n : ℕ) (rs ss : Fin m → Matrix (Fin 1) (Fin n) ℤ) (k : ℤ) :
    fromRows m n (fun i => rs i + ss i)
        = fromRows m n rs + fromRows m n ss ∧
      fromRows m n (fun i => k • rs i) = k • fromRows m n rs := by
  constructor <;> ext i j <;> rfl

/-- 2.34 Theorem: if `A = [a₁,…,aₙ]` and `ℓ₁,…,ℓₙ` is a permutation of
`1,…,n`, then `det[a_{ℓ₁},…,a_{ℓₙ}] = s(ℓ₁,…,ℓₙ) det A`. -/
theorem columnSwap (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (ℓ : Fin n → Fin n)
    (hℓ : Function.Injective ℓ) :
    det n (fromColumns n n (fun j => col (Fin n) (Fin n) A (ℓ j)))
      = s (List.ofFn fun j => ((ℓ j : Fin n) : ℤ)) * det n A := by
  show detRec n _ = s (List.ofFn fun j => ((ℓ j : Fin n) : ℤ)) * detRec n A
  have key : fromColumns n n (fun j => col (Fin n) (Fin n) A (ℓ j)) = A.submatrix id ℓ := by
    ext i j
    rfl
  rw [key, det_eq_mathlib, det_eq_mathlib]
  let e : Fin n ≃ Fin n := Equiv.ofBijective ℓ ⟨hℓ, Finite.surjective_of_injective hℓ⟩
  have hσ : ∀ j, e j = ℓ j := fun j => rfl
  have hsign : s (List.ofFn fun j => ((ℓ j : Fin n) : ℤ)) = (Equiv.Perm.sign e : ℤ) := by
    rw [show (Equiv.Perm.sign e : ℤ) = permSign n e from rfl, permSign_eq_s]
    apply congrArg s
    rw [List.ofFn_inj]
    funext j
    exact congrArg (fun x : Fin n => (x : ℤ)) (hσ j).symm
  rw [show A.submatrix id ℓ = A.submatrix id e from by rw [funext hσ]]
  rw [Matrix.det_permute', hsign]
  simp [Units.smul_def]

/-- 2.35 Example: for `a₁ = [1,2,3]ᵀ`, `a₂ = [4,6,9]ᵀ`, `a₃ = [8,5,7]ᵀ`,
`det[a₁,a₂,a₃] = 1`; with `ℓ = (2,3,1)` one has `s(2,3,1) = 1` and
`det[a₂,a₃,a₁] = 1`; with `ℓ = (1,3,2)` one has `s(1,3,2) = -1` and
`det[a₁,a₃,a₂] = -1`. -/
theorem example_columnSwap :
    det 3 (fromColumns 3 3 ![!![1; 2; 3], !![4; 6; 9], !![8; 5; 7]]) = 1 ∧
      det 3 (fromColumns 3 3 (fun j => col (Fin 3) (Fin 3)
        (fromColumns 3 3 ![!![1; 2; 3], !![4; 6; 9], !![8; 5; 7]]) (![1, 2, 0] j))) = 1 ∧
      s [2, 3, 1] = 1 ∧
      det 3 (fromColumns 3 3 (fun j => col (Fin 3) (Fin 3)
        (fromColumns 3 3 ![!![1; 2; 3], !![4; 6; 9], !![8; 5; 7]]) (![0, 2, 1] j))) = -1 ∧
      s [1, 3, 2] = -1 := by
  decide +kernel

/-- 2.36 Example: for a `4`-level matrix whose columns are `a₁, a₂, a₃, a₄`
with `a₃ = a₁`, the column-swap sign rule gives `det A = -det A`, hence
`det A = 0`. -/
theorem example_repeated_columns (a₁ a₂ a₄ : Matrix (Fin 4) (Fin 1) ℤ) :
    det 4 (fromColumns 4 4 ![a₁, a₂, a₁, a₄]) = 0 := by
  show detRec 4 _ = 0
  rw [det_eq_mathlib]
  have h : fromColumns 4 4 ![a₁, a₂, a₁, a₄]
      = (fromColumns 4 4 ![a₁, a₂, a₁, a₄]).submatrix id (Equiv.swap 0 2) := by
    ext i j
    fin_cases j <;> rfl
  have hs : ((Equiv.swap (0 : Fin 4) 2).sign : ℤ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide)]
    rfl
  have key : (fromColumns 4 4 ![a₁, a₂, a₁, a₄]).det
      = -(fromColumns 4 4 ![a₁, a₂, a₁, a₄]).det := by
    conv_lhs => rw [h]
    rw [Matrix.det_permute', hs]
    ring
  linarith [key]

end Det
