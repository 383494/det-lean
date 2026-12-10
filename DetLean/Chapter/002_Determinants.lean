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

-- inlined from LapLib.lean
lemma le_of_strictMono {k n : ℕ} (j : Fin k → Fin n) (hj : StrictMono j) (p : Fin k) :
    (p : ℕ) ≤ (j p : ℕ) := by
  have hinj : Function.Injective j := hj.injective
  have hsub : Finset.image j (Finset.Iio p) ⊆ Finset.Iio (j p) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_Iio] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact hj hy
  have hcard : (Finset.image j (Finset.Iio p)).card = (p : ℕ) := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle : (Finset.image j (Finset.Iio p)).card ≤ (Finset.Iio (j p)).card := Finset.card_le_card hsub
  rw [hcard] at hle
  simpa using hle

-- inlined from LapCore.lean
lemma orderEmb_succAbove_erase {n k' : ℕ} (J : Finset (Fin n)) (hJ : J.card = k'+1)
    (p : Fin (k'+1)) (t : Fin k') :
    J.orderEmbOfFin hJ (p.succAbove t)
      = (J.erase (J.orderEmbOfFin hJ p)).orderEmbOfFin
          (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J hJ p), hJ,
            Nat.add_sub_cancel]) t := by
  have hmono : StrictMono (fun t : Fin k' => J.orderEmbOfFin hJ (p.succAbove t)) :=
    (J.orderEmbOfFin hJ).strictMono.comp (Fin.strictMono_succAbove p)
  have hmem : ∀ t : Fin k', J.orderEmbOfFin hJ (p.succAbove t) ∈ J.erase (J.orderEmbOfFin hJ p) := by
    intro t
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.orderEmbOfFin_mem J hJ _⟩
    intro h
    have h3 : (J.orderIsoOfFin hJ).toOrderEmbedding.toEmbedding (p.succAbove t)
        = (J.orderIsoOfFin hJ).toOrderEmbedding.toEmbedding p := Subtype.ext h
    have h4 : (J.orderIsoOfFin hJ) (p.succAbove t) = (J.orderIsoOfFin hJ) p := h3
    exact Fin.succAbove_ne p t ((J.orderIsoOfFin hJ).injective h4)
  exact congrFun (Finset.orderEmbOfFin_unique _ hmem hmono) t

-- inlined from LapCore.lean
lemma submatrixSel_succAbove {n k' : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I J : Finset (Fin n))
    (hI : I.card = k'+1) (hJ : J.card = k'+1) (p : Fin (k'+1)) :
    (submatrixSel (k'+1) (k'+1) A (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).submatrix p.succAbove (Fin.last k').succAbove
      = A.submatrix
          (fun u => (I.erase (I.orderEmbOfFin hI p)).orderEmbOfFin
            (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I hI p), hI, Nat.add_sub_cancel]) u)
          (fun v => (J.erase (J.orderEmbOfFin hJ (Fin.last k'))).orderEmbOfFin
            (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J hJ (Fin.last k')), hJ, Nat.add_sub_cancel]) v) := by
  ext u v
  simp only [submatrixSel, Matrix.submatrix_apply]
  rw [orderEmb_succAbove_erase I hI p u, orderEmb_succAbove_erase J hJ (Fin.last k') v]

-- inlined from InnerLib.lean
lemma orderEmb_congr {n m : ℕ} {s t : Finset (Fin n)} (h : s = t) (hs : s.card = m)
    (ht : t.card = m) :
    (fun i => s.orderEmbOfFin hs i) = fun i => t.orderEmbOfFin ht i := by
  subst h
  congr 1

-- inlined from Arith.lean
lemma pos_eq_card_filter {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) (p : Fin m) :
    (S.filter (fun c => c < S.orderEmbOfFin hS p)).card = (p : ℕ) := by
  rw [show S.filter (fun c => c < S.orderEmbOfFin hS p)
      = Finset.image (S.orderEmbOfFin hS) (Finset.Iio p) from by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxS, hlt⟩ := hx
      have hx' : ((S.orderIsoOfFin hS).symm ⟨x, hxS⟩ : Fin m) < p := by
        by_contra hle
        push_neg at hle
        have h1 := (S.orderIsoOfFin hS).le_iff_le.mpr hle
        rw [OrderIso.apply_symm_apply] at h1
        exact absurd hlt (not_lt.mpr h1)
      have hval : (S.orderEmbOfFin hS) ((S.orderIsoOfFin hS).symm ⟨x, hxS⟩) = x := by
        have h := congrArg Subtype.val (OrderIso.apply_symm_apply (S.orderIsoOfFin hS) ⟨x, hxS⟩)
        rw [Finset.coe_orderIsoOfFin_apply] at h
        exact h
      exact Finset.mem_image.mpr ⟨_, Finset.mem_Iio.mpr hx', hval⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _, ?_⟩
      exact (S.orderEmbOfFin hS).strictMono (Finset.mem_Iio.mp hi)]
  rw [Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective]
  simp

open Matrix
open Classical

-- Relating the embeddings of S and S.erase x.

-- inlined from Arith3.lean
lemma sub_card_arith {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    ((Finset.univ \ S).filter (fun b => b < i)).card
      = (Finset.univ.filter (fun b : Fin n => b < i)).card - (S.filter (fun b => b < i)).card := by
  set S' := S.filter (fun b => b < i) with hS'def
  have hS' : ∀ b ∈ S', b < i := fun b hb => (Finset.mem_filter.mp hb).2
  have hsplit : (Finset.univ : Finset (Fin n)).filter (fun b => b < i)
      = S' ∪ ((Finset.univ \ S).filter (fun b => b < i)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
      hS'def]
    constructor
    · intro h
      by_cases hy : y ∈ S
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
      · exact hS' y (Finset.mem_filter.mpr ⟨hy, h⟩)
      · exact h
  have hdisj : Disjoint S' ((Finset.univ \ S).filter (fun b => b < i)) := by
    rw [Finset.disjoint_left]
    intro y hy hz
    rw [Finset.mem_filter, Finset.mem_sdiff] at hz
    exact hz.1.2 (Finset.mem_filter.mp hy).1
  have hunion : ((Finset.univ : Finset (Fin n)).filter (fun b => b < i)).card = (i : ℕ) := by
    rw [show (Finset.univ : Finset (Fin n)).filter (fun b => b < i) = Finset.Iio i from by
      ext y
      simp [Finset.mem_Iio]]
    simp
  have hsum : ((Finset.univ : Finset (Fin n)).filter (fun b => b < i)).card
      = S'.card + ((Finset.univ \ S).filter (fun b => b < i)).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hS'le : S'.card ≤ (i : ℕ) := by
    rw [← hunion]
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS' b hb
  omega

-- inlined from PosLib.lean
private lemma card_compl'local {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) :
    (Finset.univ \ J).card = n - k := by
  rw [Finset.card_sdiff (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin, hJ]

-- inlined from PosLib.lean
private lemma orderEmb_rank_id {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) {x : Fin n}
    (hx : x ∈ J) : J.orderEmbOfFin hJ ((J.orderIsoOfFin hJ).symm ⟨x, hx⟩) = x := by
  have h := congrArg Subtype.val (OrderIso.apply_symm_apply (J.orderIsoOfFin hJ) ⟨x, hx⟩)
  rwa [Finset.coe_orderIsoOfFin_apply] at h

-- The position of x in the complement of J, as a number.

-- inlined from PosLib.lean
lemma pos_compl_val {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) {x : Fin n}
    (hx : x ∉ J) : ∀ (p : Fin (n - k)), (((Finset.univ \ J).orderIsoOfFin (card_compl'local J hJ)).symm
      ⟨x, by simp [hx]⟩ : Fin (n - k)) = p →
    (p : ℕ) = (x : ℕ) - ((J.filter (fun b => b < x)).card) := by
  intro p hp
  subst hp
  have h := pos_eq_card_filter (Finset.univ \ J) (card_compl'local J hJ)
    (((Finset.univ \ J).orderIsoOfFin (card_compl'local J hJ)).symm ⟨x, by simp [hx]⟩)
  rw [orderEmb_rank_id (Finset.univ \ J) (card_compl'local J hJ) (by simp [hx])] at h
  have h2 : ((Finset.univ \ J).filter (fun b => b < x)).card
      = (x : ℕ) - ((J.filter (fun b => b < x)).card) := by
    have hsplit : (Finset.univ : Finset (Fin n)).filter (fun b => b < x)
        = (J.filter (fun b => b < x)) ∪ ((Finset.univ \ J).filter (fun b => b < x)) := by
      rw [← Finset.filter_union]
      · congr 1
        ext y
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hy : y ∈ J <;> simp [hy]
    have hdisj : Disjoint (J.filter (fun b => b < x))
        ((Finset.univ \ J).filter (fun b => b < x)) := by
      rw [Finset.disjoint_left]
      intro y hy hz
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_filter, Finset.mem_sdiff] at hz
      exact hz.1.2 hy.1
    have hunion : ((Finset.univ : Finset (Fin n)).filter (fun b => b < x)).card = (x : ℕ) := by
      rw [show (Finset.univ : Finset (Fin n)).filter (fun b => b < x) = Finset.Iio x from by
        ext y
        simp [Finset.mem_Iio]]
      simp
    rw [hsplit, Finset.card_union_of_disjoint hdisj] at hunion
    omega
  rw [h2] at h
  exact h.symm

-- The rank of x in J, as a number.

-- inlined from PosLib.lean
lemma pos_mem_val {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) {x : Fin n}
    (hx : x ∈ J) : ∀ (p : Fin k), ((J.orderIsoOfFin hJ).symm ⟨x, hx⟩ : Fin k) = p →
    (p : ℕ) = ((J.filter (fun b => b < x)).card) := by
  intro p hp
  subst hp
  have h := pos_eq_card_filter J hJ ((J.orderIsoOfFin hJ).symm ⟨x, hx⟩)
  rw [orderEmb_rank_id J hJ hx] at h
  exact h.symm

-- inlined from Sign.lean
lemma sum_erase_add {n : ℕ} (J : Finset (Fin n)) (j : Fin n) (hj : j ∈ J) :
    J.sum (fun i => (i : ℕ)) = j + (J.erase j).sum (fun i => (i : ℕ)) := by
  conv_lhs => rw [← Finset.insert_erase hj]
  rw [Finset.sum_insert (Finset.notMem_erase j J)]

-- sign factor splitting for a pair (I, i ∈ I) and (J, j ∈ J):
-- (-1)^(sum I + sum J) = (-1)^(sum (J.erase j)) * ((-1)^(sum (I.erase i)) * (-1)^(i + j))

-- inlined from Parity.lean
lemma neg_one_pow_parity {a b m : ℕ} (h : b + 2 * m = a) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← h, pow_add]
  rw [show (-1 : ℤ) ^ (2 * m) = 1 from Even.neg_one_pow (even_two_mul m)]
  ring

-- inlined from CombineLib.lean
private lemma card_erase (n k' : ℕ) (I : Finset (Fin n)) (hI : I.card = k'+1) (i : Fin (k'+1)) :
    (I \ {(I.orderEmbOfFin hI) i}).card = k' := by
  rw [Finset.card_sdiff (Finset.singleton_subset_iff.mpr (Finset.orderEmbOfFin_mem I hI i)), hI]
  simp

-- inlined from CombineLib.lean
private lemma insert_rank_eq (n k' : ℕ) (I' : Finset (Fin n)) (hI' : I'.card = k') (j : Fin n)
    (hj : j ∉ I') :
    (insert j I' \ {(insert j I').orderEmbOfFin (by rw [Finset.card_insert_of_notMem hj, hI'])
        (((insert j I').orderIsoOfFin (by rw [Finset.card_insert_of_notMem hj, hI'])).symm
          ⟨j, Finset.mem_insert_self _ _⟩)} : Finset (Fin n)) = I' := by
  have hrank : (insert j I').orderEmbOfFin (by rw [Finset.card_insert_of_notMem hj, hI'])
      (((insert j I').orderIsoOfFin (by rw [Finset.card_insert_of_notMem hj, hI'])).symm
        ⟨j, Finset.mem_insert_self _ _⟩) = j := by
    have h := congrArg Subtype.val (OrderIso.apply_symm_apply ((insert j I').orderIsoOfFin (by
      rw [Finset.card_insert_of_notMem hj, hI'])) ⟨j, Finset.mem_insert_self _ _⟩)
    rw [Finset.coe_orderIsoOfFin_apply] at h
    exact h
  rw [hrank, Finset.sdiff_singleton_eq_erase, Finset.erase_insert hj]

-- inlined from CombineLib.lean
private lemma rank_insert_eq (n k' : ℕ) (I' : Finset (Fin n)) (hI' : I'.card = k') (j : Fin n)
    (hj : j ∉ I') :
    ((insert j I').orderEmbOfFin (by rw [Finset.card_insert_of_notMem hj, hI'])
        (((insert j I').orderIsoOfFin (by rw [Finset.card_insert_of_notMem hj, hI'])).symm
          ⟨j, Finset.mem_insert_self _ _⟩) : Fin n) = j := by
  have h := congrArg Subtype.val (OrderIso.apply_symm_apply ((insert j I').orderIsoOfFin (by
      rw [Finset.card_insert_of_notMem hj, hI'])) (⟨j, Finset.mem_insert_self _ _⟩ : {x // x ∈ insert j I'}))
  rw [Finset.coe_orderIsoOfFin_apply] at h
  exact h

-- Two subtype elements over propositionally equal carriers and propositionally equal
-- witnesses are HEq (the proofs are irrelevant).

-- inlined from CombineLib.lean
private lemma heq_subtype {n : ℕ} {s t : Finset (Fin n)} (hst : s = t) {a b : Fin n}
    (hab : a = b) (ha : a ∉ s) (hb : b ∉ t) : HEq (⟨a, ha⟩ : {x // x ∉ s}) (⟨b, hb⟩ : {x // x ∉ t}) := by
  subst hst
  subst hab
  exact heq_of_eq (Subtype.ext rfl)

-- Inverse of the pair map, as a genuine function.

-- inlined from CombineLib.lean
noncomputable def invPairMap (n k' : ℕ) :
    (Σ I' : {I' : Finset (Fin n) // I'.card = k'}, {j : Fin n // j ∉ I'.1})
      → (Σ I : {I : Finset (Fin n) // I.card = k'+1}, Fin (k'+1)) :=
  fun y =>
    ⟨⟨insert y.2.1 y.1.1, by rw [Finset.card_insert_of_notMem y.2.2, y.1.2]⟩,
      ((insert y.2.1 y.1.1).orderIsoOfFin (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2])).symm
        ⟨y.2.1, Finset.mem_insert_self _ _⟩⟩

-- inlined from CombineLib.lean
noncomputable def pairMap (n k' : ℕ) :
    (Σ I : {I : Finset (Fin n) // I.card = k'+1}, Fin (k'+1))
      → (Σ I' : {I' : Finset (Fin n) // I'.card = k'}, {j : Fin n // j ∉ I'.1}) :=
  fun x =>
    ⟨⟨x.1.1 \ {(x.1.1.orderEmbOfFin x.1.2) x.2}, card_erase n k' x.1.1 x.1.2 x.2⟩,
      ⟨(x.1.1.orderEmbOfFin x.1.2) x.2, by
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        exact fun h => h.2 rfl⟩⟩

-- pairMap ∘ invPairMap = id: inserting j and then deleting the rank of j gives back (I', j).

-- inlined from CombineLib.lean
private lemma pairMap_invPairMap (n k' : ℕ) :
    Function.RightInverse (invPairMap n k') (pairMap n k') := by
  rintro ⟨⟨I', hI'⟩, ⟨j, hj⟩⟩
  simp only [pairMap, invPairMap]
  refine Sigma.ext (Subtype.ext (insert_rank_eq n k' I' hI' j hj)) ?_
  exact heq_subtype (insert_rank_eq n k' I' hI' j hj) (rank_insert_eq n k' I' hI' j hj) _ _

-- invPairMap ∘ pairMap = id: deleting the i-th element and inserting it back leaves the
-- index unchanged (the rank of the reinserted element is i).

-- inlined from CombineLib.lean
private lemma invPairMap_pairMap (n k' : ℕ) :
    Function.LeftInverse (invPairMap n k') (pairMap n k') := by
  rintro ⟨⟨I, hI⟩, i⟩
  simp only [pairMap, invPairMap]
  have hEq : insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i}) = I := by
    rw [Finset.insert_eq, Finset.union_comm]
    exact Finset.sdiff_union_of_subset
      (Finset.singleton_subset_iff.mpr (Finset.orderEmbOfFin_mem I hI i))
  have hnot : (I.orderEmbOfFin hI) i ∉ I \ {(I.orderEmbOfFin hI) i} := by
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact fun h => h.2 rfl
  have hcard : (insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})).card = k' + 1 := by
    rw [Finset.card_insert_of_notMem hnot, card_erase n k' I hI i]
  have hpt : (insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})).orderEmbOfFin hcard i
      = (I.orderEmbOfFin hI) i := by
    have hfun : (fun t => (I.orderEmbOfFin hI) t)
        = fun t => (insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})).orderEmbOfFin hcard t :=
      Finset.orderEmbOfFin_unique hcard (f := fun t => (I.orderEmbOfFin hI) t)
        (fun t => by rw [hEq]; exact Finset.orderEmbOfFin_mem I hI t)
        (I.orderEmbOfFin hI).strictMono
    exact (congrFun hfun i).symm
  have hone : ((insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})).orderIsoOfFin hcard).symm
      ⟨(I.orderEmbOfFin hI) i, Finset.mem_insert_self _ _⟩ = i := by
    have harg : (⟨(I.orderEmbOfFin hI) i, Finset.mem_insert_self _ _⟩ :
          {x // x ∈ insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})})
        = (insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})).orderIsoOfFin hcard i := by
      apply Subtype.ext
      rw [Finset.coe_orderIsoOfFin_apply]
      exact hpt.symm
    rw [harg, OrderIso.symm_apply_apply]
  refine Sigma.ext (Subtype.ext hEq) ?_
  exact heq_of_eq hone

-- The pair map is a bijection.

-- inlined from CombineLib.lean
theorem pairMap_bijective (n k' : ℕ) : Function.Bijective (pairMap n k') := by
  rw [Function.bijective_iff_has_inverse]
  exact ⟨invPairMap n k', invPairMap_pairMap n k', pairMap_invPairMap n k'⟩

-- Surjectivity on the nose: given (I', j), the preimage is (insert j I', rank of j).

-- inlined from IdxLib.lean
lemma card_erase' {n k' : ℕ} (I : Finset (Fin n)) (hI : I.card = k'+1) (i : Fin (k'+1)) :
    (I \ {(I.orderEmbOfFin hI) i}).card = k' := by
  rw [Finset.card_sdiff (Finset.singleton_subset_iff.mpr (Finset.orderEmbOfFin_mem I hI i)), hI]
  simp

-- invPairMap is a left inverse of pairMap.

-- inlined from IdxLib.lean
lemma invPairMap_pairMap' (n k' : ℕ) :
    Function.LeftInverse (invPairMap n k') (pairMap n k') := by
  rintro ⟨⟨I, hI⟩, i⟩
  simp only [pairMap, invPairMap]
  have hEq : insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i}) = I := by
    rw [Finset.insert_eq, Finset.union_comm]
    exact Finset.sdiff_union_of_subset
      (Finset.singleton_subset_iff.mpr (Finset.orderEmbOfFin_mem I hI i))
  have hnot : (I.orderEmbOfFin hI) i ∉ I \ {(I.orderEmbOfFin hI) i} := by
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact fun h => h.2 rfl
  have hcard : (insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})).card = k' + 1 := by
    rw [Finset.card_insert_of_notMem hnot, card_erase' I hI i]
  have hpt : (insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})).orderEmbOfFin hcard i
      = (I.orderEmbOfFin hI) i := by
    have hfun : (fun t => (I.orderEmbOfFin hI) t)
        = fun t => (insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})).orderEmbOfFin hcard t :=
      Finset.orderEmbOfFin_unique hcard (f := fun t => (I.orderEmbOfFin hI) t)
        (fun t => by rw [hEq]; exact Finset.orderEmbOfFin_mem I hI t)
        (I.orderEmbOfFin hI).strictMono
    exact (congrFun hfun i).symm
  have hone : ((insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})).orderIsoOfFin hcard).symm
      ⟨(I.orderEmbOfFin hI) i, Finset.mem_insert_self _ _⟩ = i := by
    have harg : (⟨(I.orderEmbOfFin hI) i, Finset.mem_insert_self _ _⟩ :
          {x // x ∈ insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})})
        = (insert ((I.orderEmbOfFin hI) i) (I \ {(I.orderEmbOfFin hI) i})).orderIsoOfFin hcard i := by
      apply Subtype.ext
      rw [Finset.coe_orderIsoOfFin_apply]
      exact hpt.symm
    rw [harg, OrderIso.symm_apply_apply]
  exact Sigma.ext (Subtype.ext hEq) (heq_of_eq hone)

set_option maxHeartbeats 1600000

-- The double-sum reindexing of the laplace step, isolated:
-- summing a factor `G` over (I, p) with I : card k+1, p : Fin (k+1)
-- equals summing over (I', i ∉ I') with I' : card k, using I = insert i I'.

-- inlined from IdxLib.lean
lemma sum_pair_reindex {n k : ℕ} (G : (I : Finset (Fin n)) → Fin (k+1) → ℤ) :
    (∑ y : Σ I : {I : Finset (Fin n) // I.card = k+1}, Fin (k+1), G y.1.1 y.2)
      = ∑ y : Σ I' : {I' : Finset (Fin n) // I'.card = k}, {i : Fin n // i ∉ I'.1},
          G (insert y.2.1 y.1.1)
            (((insert y.2.1 y.1.1).orderIsoOfFin
              (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2])).symm
                ⟨y.2.1, Finset.mem_insert_self _ _⟩) := by
  have hsum := Fintype.sum_equiv (Equiv.ofBijective (pairMap n k) (pairMap_bijective n k))
    (fun y : Σ I : {I : Finset (Fin n) // I.card = k+1}, Fin (k+1) => G y.1.1 y.2)
    (fun y : Σ I' : {I' : Finset (Fin n) // I'.card = k}, {i : Fin n // i ∉ I'.1} =>
      G (insert y.2.1 y.1.1)
        (((insert y.2.1 y.1.1).orderIsoOfFin
          (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2])).symm
            ⟨y.2.1, Finset.mem_insert_self _ _⟩))
    (fun x => by
      have hx : invPairMap n k (pairMap n k x) = x := invPairMap_pairMap' n k x
      exact (congrArg (fun z => G z.1.1 z.2) hx).symm)
  exact hsum

-- inlined from Assemble.lean
private lemma cardc {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ \ S).card = n - S.card := by
  rw [Finset.card_sdiff (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

-- Sum of the signs: for i ∉ I' with rank q in I'ᶜ and j the last element of J,
-- (-1)^(rank(I', i) + k + i + j) = (-1)^(q + pos of j in Jᶜ).

-- inlined from Assemble.lean
private lemma sign_rank {n k : ℕ} (I' : Finset (Fin n)) (hI' : I'.card = k) (J : Finset (Fin n))
    (hJ : J.card = k+1) (j : Fin n) (hj : j ∈ J)
    (hjmax : j = J.max' (Finset.card_pos.mp (by rw [hJ]; exact Nat.succ_pos k)))
    (hjl : j = J.orderEmbOfFin hJ (Fin.last k))
    (hk1 : k ≤ n)
    (i : {x : Fin n // x ∉ I'})
    (hq : Fin (k+1)) (hqv : hq = (((insert i.1 I').orderIsoOfFin
      (by rw [Finset.card_insert_of_notMem i.2, hI'])).symm ⟨i.1, Finset.mem_insert_self _ _⟩
      : Fin (k+1))) :
    (-1 : ℤ) ^ ((hq : ℕ) + k + (i.1 : ℕ) + (j : ℕ))
      = (-1 : ℤ) ^ (((((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ)
        + ((((Finset.univ \ (J.erase j)).orderIsoOfFin (by rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ)) := by
  have h1 : ((I'.filter (fun b => b < i.1)).card) = (hq : ℕ) := by
    have hpos := pos_eq_card_filter (insert i.1 I')
      (by rw [Finset.card_insert_of_notMem i.2, hI'])
      (((insert i.1 I').orderIsoOfFin
        (by rw [Finset.card_insert_of_notMem i.2, hI'])).symm ⟨i.1, Finset.mem_insert_self _ _⟩)
    have hep : ((insert i.1 I').orderEmbOfFin
        (by rw [Finset.card_insert_of_notMem i.2, hI']))
        (((insert i.1 I').orderIsoOfFin
          (by rw [Finset.card_insert_of_notMem i.2, hI'])).symm ⟨i.1, Finset.mem_insert_self _ _⟩)
        = i.1 := by
      have h := congrArg Subtype.val (OrderIso.apply_symm_apply
        ((insert i.1 I').orderIsoOfFin (by rw [Finset.card_insert_of_notMem i.2, hI']))
        (⟨i.1, Finset.mem_insert_self _ _⟩ : {x // x ∈ insert i.1 I'}))
      rwa [Finset.coe_orderIsoOfFin_apply] at h
    rw [hep] at hpos
    have hfil : ((insert i.1 I').filter (fun b => b < i.1)).card = (I'.filter (fun b => b < i.1)).card := by
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hlt⟩
        · subst h
          exact absurd hlt (lt_irrefl _)
        · exact ⟨h, hlt⟩
      · rintro ⟨hb, hlt⟩
        exact ⟨Or.inr hb, hlt⟩
    rw [hfil] at hpos
    rw [hqv]
    exact hpos
  have h2 : ((((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ)
      = (i.1 : ℕ) - (hq : ℕ) := by
    -- pos of i in I'ᶜ = (number of elements < i) - (number of elements of I' below i)
    have hval : ((((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ)
        = ((Finset.univ \ I').filter (fun b => b < i.1)).card := by
      have hp := pos_eq_card_filter (Finset.univ \ I') (by rw [cardc, hI'])
        (((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩)
      have hmem2 : ((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI']))
            (((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩)
          = ⟨i.1, by simp [i.2]⟩ := OrderIso.apply_symm_apply _ _
      have hmem : (Finset.univ \ I').orderEmbOfFin (by rw [cardc, hI'])
            (((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩)
          = i.1 := congrArg Subtype.val hmem2
      rw [hmem] at hp
      exact hp.symm
    rw [hval, sub_card_arith i.1 I']
    have h2u : (Finset.univ.filter (fun b : Fin n => b < i.1)).card = (i.1 : ℕ) := by
      rw [show (Finset.univ : Finset (Fin n)).filter (fun b => b < i.1) = Finset.Iio i.1 from by
        ext y
        simp [Finset.mem_Iio]]
      simp
    rw [h2u, ← h1]
  have h3 : ((((Finset.univ \ (J.erase j)).orderIsoOfFin (by rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ)
      = (j : ℕ) - k := by
    have hval : ((((Finset.univ \ (J.erase j)).orderIsoOfFin (by rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ)
        = ((Finset.univ \ (J.erase j)).filter (fun b => b < j)).card := by
      have hp := pos_eq_card_filter (Finset.univ \ (J.erase j))
        (by rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])
        (((Finset.univ \ (J.erase j)).orderIsoOfFin (by
          rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩)
      have hmem2 : ((Finset.univ \ (J.erase j)).orderIsoOfFin (by
            rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel]))
            (((Finset.univ \ (J.erase j)).orderIsoOfFin (by
              rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩)
          = ⟨j, by simp⟩ := OrderIso.apply_symm_apply _ _
      have hmem : (Finset.univ \ (J.erase j)).orderEmbOfFin (by
            rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])
            (((Finset.univ \ (J.erase j)).orderIsoOfFin (by
              rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩)
          = j := congrArg Subtype.val hmem2
      rw [hmem] at hp
      exact hp.symm
    rw [hval, sub_card_arith j (J.erase j)]
    have h2u : (Finset.univ.filter (fun b : Fin n => b < j)).card = (j : ℕ) := by
      rw [show (Finset.univ : Finset (Fin n)).filter (fun b => b < j) = Finset.Iio j from by
        ext y
        simp [Finset.mem_Iio]]
      simp
    rw [h2u]
    have hJf : ((J.erase j).filter (fun b => b < j)).card = k := by
      rw [show (J.erase j).filter (fun b => b < j) = J.erase j from by
        apply Finset.filter_true_of_mem
        intro b hb
        rw [Finset.mem_erase] at hb
        have hle := Finset.le_max' J b hb.2
        rw [← hjmax] at hle
        exact lt_of_le_of_ne hle hb.1]
      rw [Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel]
    rw [hJf]
  have hqle : (hq : ℕ) ≤ (i.1 : ℕ) := by
    have hsub : I'.filter (fun b => b < i.1) ⊆ (Finset.univ : Finset (Fin n)).filter (fun b => b < i.1) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb.2
    have h1' : (I'.filter (fun b => b < i.1)).card
        ≤ ((Finset.univ : Finset (Fin n)).filter (fun b => b < i.1)).card :=
      Finset.card_le_card hsub
    have h2' : ((Finset.univ : Finset (Fin n)).filter (fun b => b < i.1)).card = (i.1 : ℕ) := by
      rw [show (Finset.univ : Finset (Fin n)).filter (fun b => b < i.1) = Finset.Iio i.1 from by
        ext y
        simp [Finset.mem_Iio]]
      simp
    omega
  have hjle : k ≤ (j : ℕ) := by
    have hle := le_of_strictMono (J.orderEmbOfFin hJ) (J.orderEmbOfFin hJ).strictMono (Fin.last k)
    have hk : ((Fin.last k : Fin (k+1)) : ℕ) = k := rfl
    rw [hk] at hle
    calc k = ((Fin.last k : Fin (k+1)) : ℕ) := hk.symm
      _ ≤ ((J.orderEmbOfFin hJ) (Fin.last k) : ℕ) := hle
      _ = (j : ℕ) := by rw [hjl]
  apply neg_one_pow_parity (m := (hq : ℕ) + k)
  have hh2 := h2
  have hh3 := h3
  have hh1 := hqle
  omega

-- inlined from InnerFinal.lean
private lemma card_compl'local_4 {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) :
    (Finset.univ \ J).card = n - k := by
  rw [Finset.card_sdiff (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin, hJ]

-- inlined from InnerFinal.lean
private lemma orderEmb_rank_id_2 {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) {x : Fin n}
    (hx : x ∈ J) : J.orderEmbOfFin hJ ((J.orderIsoOfFin hJ).symm ⟨x, hx⟩) = x := by
  have h := congrArg Subtype.val (OrderIso.apply_symm_apply (J.orderIsoOfFin hJ) ⟨x, hx⟩)
  rwa [Finset.coe_orderIsoOfFin_apply] at h

-- Auxiliary form: all cardinality proofs are hypotheses, so the size M can be
-- decomposed as M = M' + 1 by dependent elimination.

-- inlined from InnerFinal.lean
private lemma inner_id_aux {n M : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (I' J' : Finset (Fin n))
    (hIc : (Finset.univ \ I').card = M) (hJc : (Finset.univ \ J').card = M)
    (j : Fin n) (hj : j ∉ J') (hM : 1 ≤ M)
    (hIerase : ∀ i : {i : Fin n // i ∉ I'}, ((Finset.univ \ I').erase i.1).card = M - 1)
    (hJerase : ((Finset.univ \ J').erase j).card = M - 1) :
    det M (A.submatrix
        (fun t => (Finset.univ \ I').orderEmbOfFin hIc t)
        (fun t => (Finset.univ \ J').orderEmbOfFin hJc t))
      = ∑ i : {i : Fin n // i ∉ I'},
          (-1 : ℤ) ^ (((((Finset.univ \ I').orderIsoOfFin hIc).symm
                ⟨i.1, by simp [i.2]⟩ : Fin M) : ℕ) + ((((Finset.univ \ J').orderIsoOfFin
                hJc).symm ⟨j, by simp [hj]⟩ : Fin M) : ℕ))
            * A i.1 j *
            det (M - 1) (A.submatrix
              (fun t => ((Finset.univ \ I').erase i.1).orderEmbOfFin (hIerase i) t)
              (fun t => ((Finset.univ \ J').erase j).orderEmbOfFin hJerase t)) := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  set pj : Fin (M' + 1) := ((Finset.univ \ J').orderIsoOfFin hJc).symm ⟨j, by simp [hj]⟩ with hpj
  have hpE : (Finset.univ \ J').orderEmbOfFin hJc pj = j := by
    rw [hpj]
    exact orderEmb_rank_id_2 _ hJc (by simp [hj])
  rw [expansion_about_any_column (M' + 1) (by omega)
    (A.submatrix (fun t => (Finset.univ \ I').orderEmbOfFin hIc t)
      (fun t => (Finset.univ \ J').orderEmbOfFin hJc t)) pj]
  let e : Fin (M' + 1) ≃ {i : Fin n // i ∉ I'} :=
    (((Finset.univ \ I').orderIsoOfFin hIc).toEquiv).trans (Equiv.subtypeEquivRight (fun x => by simp))
  have he : ∀ q, (e q : Fin n) = (Finset.univ \ I').orderEmbOfFin hIc q := by
    intro q
    show (((Finset.univ \ I').orderIsoOfFin hIc).toEquiv q : Fin n) = _
    exact (Finset.coe_orderIsoOfFin_apply (Finset.univ \ I') hIc q).symm
  refine Fintype.sum_equiv e _ _ (fun q => ?_)
  have hentry : (A.submatrix (fun t => (Finset.univ \ I').orderEmbOfFin hIc t)
        (fun t => (Finset.univ \ J').orderEmbOfFin hJc t)) q pj = A (e q) j :=
    congrArg₂ A (he q).symm hpE
  have hsub : (⟨(e q).1, by simp [(e q).2]⟩ : {x : Fin n // x ∈ Finset.univ \ I'})
      = (Finset.univ \ I').orderIsoOfFin hIc q := by
    apply Subtype.ext
    rw [Finset.coe_orderIsoOfFin_apply]
    exact he q
  have hrank : (((Finset.univ \ I').orderIsoOfFin hIc).symm ⟨(e q).1, by simp [(e q).2]⟩
      : Fin (M' + 1)) = q := by
    rw [hsub, OrderIso.symm_apply_apply]
  have hrow : ∀ t, (Finset.univ \ I').orderEmbOfFin hIc (q.succAbove t)
      = ((Finset.univ \ I').erase (e q)).orderEmbOfFin (hIerase (e q)) t := by
    have hfun : (fun t => (Finset.univ \ I').orderEmbOfFin hIc (q.succAbove t))
        = ((Finset.univ \ I').erase (e q)).orderEmbOfFin (hIerase (e q)) := by
      refine Finset.orderEmbOfFin_unique _ (fun t => ?_)
        (((Finset.univ \ I').orderEmbOfFin hIc).strictMono.comp (Fin.strictMono_succAbove q))
      rw [Finset.mem_erase]
      refine ⟨fun h => ?_, Finset.orderEmbOfFin_mem _ _ _⟩
      have h1 : (Finset.univ \ I').orderEmbOfFin hIc (q.succAbove t)
          = (Finset.univ \ I').orderEmbOfFin hIc q := h.trans (he q)
      exact Fin.succAbove_ne q t (((Finset.univ \ I').orderEmbOfFin hIc).injective h1)
    intro t
    exact congrFun hfun t
  have hcol : ∀ t, (Finset.univ \ J').orderEmbOfFin hJc (pj.succAbove t)
      = ((Finset.univ \ J').erase j).orderEmbOfFin hJerase t := by
    have hfun : (fun t => (Finset.univ \ J').orderEmbOfFin hJc (pj.succAbove t))
        = ((Finset.univ \ J').erase j).orderEmbOfFin hJerase := by
      refine Finset.orderEmbOfFin_unique _ (fun t => ?_)
        (((Finset.univ \ J').orderEmbOfFin hJc).strictMono.comp (Fin.strictMono_succAbove pj))
      rw [Finset.mem_erase]
      refine ⟨fun h => ?_, Finset.orderEmbOfFin_mem _ _ _⟩
      rw [← hpE] at h
      exact Fin.succAbove_ne pj t (((Finset.univ \ J').orderEmbOfFin hJc).injective h)
    intro t
    exact congrFun hfun t
  have hdet : det M' (minor (A.submatrix (fun t => (Finset.univ \ I').orderEmbOfFin hIc t)
        (fun t => (Finset.univ \ J').orderEmbOfFin hJc t)) q pj)
      = det M' (A.submatrix
          (fun t => ((Finset.univ \ I').erase (e q)).orderEmbOfFin (hIerase (e q)) t)
          (fun t => ((Finset.univ \ J').erase j).orderEmbOfFin hJerase t)) := by
    apply congrArg (det M')
    ext u v
    show A ((Finset.univ \ I').orderEmbOfFin hIc (q.succAbove u))
      ((Finset.univ \ J').orderEmbOfFin hJc (pj.succAbove v))
      = A (((Finset.univ \ I').erase (e q)).orderEmbOfFin _ u)
        (((Finset.univ \ J').erase j).orderEmbOfFin _ v)
    rw [hrow u, hcol v]
  rw [hrank]
  rw [hentry]
  exact congrArg (fun z => (-1) ^ ((q : ℕ) + (pj : ℕ)) * A (e q) j * z) hdet

-- The inner identity: expanding the complementary (n-k)-square submatrix along the
-- column corresponding to j gives the sum over i ∉ I' with erased submatrices.

-- inlined from InnerFinal.lean
lemma inner_id {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I' J' : Finset (Fin n))
    (hI' : I'.card = k) (hJ' : J'.card = k) (j : Fin n) (hj : j ∉ J') (hkn : k + 1 ≤ n) :
    det (n - k) (A.submatrix
        (fun t => (Finset.univ \ I').orderEmbOfFin (card_compl'local_4 I' hI') t)
        (fun t => (Finset.univ \ J').orderEmbOfFin (card_compl'local_4 J' hJ') t))
      = ∑ i : {i : Fin n // i ∉ I'},
          (-1 : ℤ) ^ (((((Finset.univ \ I').orderIsoOfFin (card_compl'local_4 I' hI')).symm
                ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ) + ((((Finset.univ \ J').orderIsoOfFin
                (card_compl'local_4 J' hJ')).symm ⟨j, by simp [hj]⟩ : Fin (n - k)) : ℕ))
            * A i.1 j *
            det (n - k - 1) (A.submatrix
              (fun t => ((Finset.univ \ I').erase i.1).orderEmbOfFin
                (by rw [Finset.card_erase_of_mem (by simp [i.2]), card_compl'local_4 I' hI']) t)
              (fun t => ((Finset.univ \ J').erase j).orderEmbOfFin
                (by rw [Finset.card_erase_of_mem (by simp [hj]), card_compl'local_4 J' hJ']) t)) :=
  inner_id_aux A I' J' (card_compl'local_4 I' hI') (card_compl'local_4 J' hJ') j hj (by omega)
    (fun i => by rw [Finset.card_erase_of_mem (by simp [i.2]), card_compl'local_4 I' hI'])
    (by rw [Finset.card_erase_of_mem (by simp [hj]), card_compl'local_4 J' hJ'])

-- inlined from Idx4.lean
private lemma card_compl'local_5 {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) :
    (Finset.univ \ J).card = n - k := by
  rw [Finset.card_sdiff (Finset.subset_univ J)]
  rw [Finset.card_univ, Fintype.card_fin]
  exact congrArg (fun m => n - m) hJ

-- orderEmbOfFin does not depend on the cardinality proof (definitionally).

-- inlined from Idx4.lean
private lemma orderEmbOfFin_congr {n k : ℕ} {S T : Finset (Fin n)} (hST : S = T)
    (hS : S.card = k) (hT : T.card = k) (u : Fin k) :
    S.orderEmbOfFin hS u = T.orderEmbOfFin hT u := by
  subst hST
  rfl

-- (insert i I').orderEmbOfFin h (rank of i) = i

-- inlined from Idx4.lean
private lemma insert_orderEmb_rank {n k : ℕ} (I' : Finset (Fin n)) (i : Fin n) (_hi : i ∉ I')
    (h : (insert i I').card = k+1) :
    (insert i I').orderEmbOfFin h
      (((insert i I').orderIsoOfFin h).symm ⟨i, Finset.mem_insert_self _ _⟩) = i := by
  have hh := congrArg Subtype.val (OrderIso.apply_symm_apply ((insert i I').orderIsoOfFin h)
    ⟨i, Finset.mem_insert_self _ _⟩)
  rw [Finset.coe_orderIsoOfFin_apply] at hh
  exact hh

set_option maxHeartbeats 1600000

-- Subtype-indexed variant of sum_pair_reindex (the summand sees I with its cardinality).

-- inlined from Idx4.lean
lemma sum_pair_reindex' {n k : ℕ}
    (G : (I : {I : Finset (Fin n) // I.card = k+1}) → Fin (k+1) → ℤ) :
    (∑ y : Σ I : {I : Finset (Fin n) // I.card = k+1}, Fin (k+1), G y.1 y.2)
      = ∑ y : Σ I' : {I' : Finset (Fin n) // I'.card = k}, {i : Fin n // i ∉ I'.1},
          G ⟨insert y.2.1 y.1.1, by rw [Finset.card_insert_of_notMem y.2.2, y.1.2]⟩
            (((insert y.2.1 y.1.1).orderIsoOfFin
              (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2])).symm
                ⟨y.2.1, Finset.mem_insert_self _ _⟩) := by
  have hsum := Fintype.sum_equiv (Equiv.ofBijective (pairMap n k) (pairMap_bijective n k))
    (fun y : Σ I : {I : Finset (Fin n) // I.card = k+1}, Fin (k+1) => G y.1 y.2)
    (fun y : Σ I' : {I' : Finset (Fin n) // I'.card = k}, {i : Fin n // i ∉ I'.1} =>
      G ⟨insert y.2.1 y.1.1, by rw [Finset.card_insert_of_notMem y.2.2, y.1.2]⟩
        (((insert y.2.1 y.1.1).orderIsoOfFin
          (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2])).symm
            ⟨y.2.1, Finset.mem_insert_self _ _⟩))
    (fun x => by
      have hx : invPairMap n k (pairMap n k x) = x := invPairMap_pairMap' n k x
      exact (congrArg (fun z => G z.1 z.2) hx).symm)
  exact hsum

-- Step 2 core: after the column expansion, summing over (I, p) and reindexing
-- to (I', i ∉ I') gives the sign-normalised form (the rank of i inside insert i I').

-- inlined from Idx4.lean
lemma sum_pair_step {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (J : Finset (Fin n))
    (hJ : J.card = k+1) (j : Fin n) (hJc : (J.erase j).card = k) :
    (∑ y : Σ I : {I : Finset (Fin n) // I.card = k+1}, Fin (k+1),
        ((-1 : ℤ) ^ ((y.2 : ℕ) + (k : ℕ)) *
          A (y.1.1.orderEmbOfFin y.1.2 y.2) j *
          det k (A.submatrix
            (fun u : Fin k => (y.1.1.erase (y.1.1.orderEmbOfFin y.1.2 y.2)).orderEmbOfFin
              (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem y.1.1 y.1.2 y.2), y.1.2, Nat.add_sub_cancel]) u)
            (fun v : Fin k => (J.erase j).orderEmbOfFin hJc v))) *
        (-1 : ℤ) ^ (y.1.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
        det (n - (k+1)) (A.submatrix
          (fun t : Fin (n - (k+1)) => (Finset.univ \ y.1.1).orderEmbOfFin (card_compl'local_5 y.1.1 y.1.2) t)
          (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_5 J hJ) t)))
    = ∑ y : Σ I' : {I' : Finset (Fin n) // I'.card = k}, {i : Fin n // i ∉ I'.1},
        ((-1 : ℤ) ^ (((((insert y.2.1 y.1.1).orderIsoOfFin
              (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2])).symm
            ⟨y.2.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k) *
          A y.2.1 j *
          det k (A.submatrix
            (fun u : Fin k => y.1.1.orderEmbOfFin y.1.2 u)
            (fun v : Fin k => (J.erase j).orderEmbOfFin hJc v))) *
        (-1 : ℤ) ^ (y.1.1.sum (fun i => (i : ℕ)) + (y.2.1 : ℕ) + J.sum (fun i => (i : ℕ))) *
        det (n - (k+1)) (A.submatrix
          (fun t : Fin (n - (k+1)) => (Finset.univ \ insert y.2.1 y.1.1).orderEmbOfFin
            (card_compl'local_5 (insert y.2.1 y.1.1) (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2])) t)
          (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_5 J hJ) t)) := by
  refine (sum_pair_reindex' (n := n) (k := k) (G := fun I p =>
    ((-1 : ℤ) ^ ((p : ℕ) + (k : ℕ)) *
      A (I.1.orderEmbOfFin I.2 p) j *
      det k (A.submatrix
        (fun u : Fin k => (I.1.erase (I.1.orderEmbOfFin I.2 p)).orderEmbOfFin
          (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 I.2 p), I.2, Nat.add_sub_cancel]) u)
        (fun v : Fin k => (J.erase j).orderEmbOfFin hJc v))) *
    (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
    det (n - (k+1)) (A.submatrix
      (fun t : Fin (n - (k+1)) => (Finset.univ \ I.1).orderEmbOfFin (card_compl'local_5 I.1 I.2) t)
      (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_5 J hJ) t)))).trans ?_
  apply Finset.sum_congr rfl
  intro y _
  have hpt : ((insert y.2.1 y.1.1).orderEmbOfFin (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2]))
      (((insert y.2.1 y.1.1).orderIsoOfFin
        (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2])).symm
        ⟨y.2.1, Finset.mem_insert_self _ _⟩) = y.2.1 :=
    insert_orderEmb_rank y.1.1 y.2.1 y.2.2 _
  have hE : (insert y.2.1 y.1.1).erase
      (((insert y.2.1 y.1.1).orderEmbOfFin (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2]))
        (((insert y.2.1 y.1.1).orderIsoOfFin
          (by rw [Finset.card_insert_of_notMem y.2.2, y.1.2])).symm
          ⟨y.2.1, Finset.mem_insert_self _ _⟩)) = y.1.1 := by
    rw [hpt]
    exact Finset.erase_insert y.2.2
  have hmat : A.submatrix
      (fun u => (((insert y.2.1 y.1.1).erase y.2.1).orderEmbOfFin (by rw [Finset.erase_insert y.2.2]; exact y.1.2)) u)
      (fun v => (J.erase j).orderEmbOfFin hJc v)
      = A.submatrix (fun u => y.1.1.orderEmbOfFin y.1.2 u)
        (fun v => (J.erase j).orderEmbOfFin hJc v) := by
    ext u v
    exact congrArg (fun z => A z ((J.erase j).orderEmbOfFin hJc v))
      (orderEmbOfFin_congr (Finset.erase_insert y.2.2) _ _ u)
  simp only [hpt, hE, hmat, Finset.sum_insert y.2.2]
  congr 3
  ring

-- The Step-2 LHS in Finset form equals the Sigma-sum form used by sum_pair_step.

-- inlined from Idx4.lean
lemma lhs_eq_sigma_sum {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (J : Finset (Fin n))
    (hJ : J.card = k+1) (j : Fin n) (hJc : (J.erase j).card = k) :
    (∑ I : {I : Finset (Fin n) // I.card = k+1},
        (∑ p : Fin (k+1),
          (-1 : ℤ) ^ ((p : ℕ) + (k : ℕ)) *
            A (I.1.orderEmbOfFin I.2 p) j *
            det k (A.submatrix
              (fun u : Fin k => (I.1.erase (I.1.orderEmbOfFin I.2 p)).orderEmbOfFin
                (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 I.2 p), I.2, Nat.add_sub_cancel]) u)
              (fun v : Fin k => (J.erase j).orderEmbOfFin hJc v))) *
          (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
          det (n - (k+1)) (A.submatrix
            (fun t : Fin (n - (k+1)) => (Finset.univ \ I.1).orderEmbOfFin (card_compl'local_5 I.1 I.2) t)
            (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_5 J hJ) t)))
      = ∑ y : Σ I : {I : Finset (Fin n) // I.card = k+1}, Fin (k+1),
        ((-1 : ℤ) ^ ((y.2 : ℕ) + (k : ℕ)) *
          A (y.1.1.orderEmbOfFin y.1.2 y.2) j *
          det k (A.submatrix
            (fun u : Fin k => (y.1.1.erase (y.1.1.orderEmbOfFin y.1.2 y.2)).orderEmbOfFin
              (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem y.1.1 y.1.2 y.2), y.1.2, Nat.add_sub_cancel]) u)
            (fun v : Fin k => (J.erase j).orderEmbOfFin hJc v))) *
          (-1 : ℤ) ^ (y.1.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
          det (n - (k+1)) (A.submatrix
            (fun t : Fin (n - (k+1)) => (Finset.univ \ y.1.1).orderEmbOfFin (card_compl'local_5 y.1.1 y.1.2) t)
            (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_5 J hJ) t)) := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun I _ => by rw [Finset.sum_mul, Finset.sum_mul])

-- inlined from FSum.lean
private lemma card_compl'local_6 {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) :
    (Finset.univ \ J).card = n - k := by
  rw [Finset.card_sdiff (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin, hJ]

-- ---------------------------------------------------------------------------
-- Arithmetic core of the final recombination (Goal2 "Step 3" after the IH):
-- the sign in the outer sum splits, and the i-sum collapses to card * det.
-- ---------------------------------------------------------------------------

-- sign_rank: (-1)^(q + k + i + j) = (-1)^(pos of i in I'ᶜ + pos of j in (J.erase j)ᶜ)

-- inlined from FSum.lean
private lemma sign_rank_local {n k : ℕ} (I' : Finset (Fin n)) (hI' : I'.card = k) (J : Finset (Fin n))
    (hJ : J.card = k+1) (j : Fin n) (hj : j ∈ J)
    (hjmax : j = J.max' (Finset.card_pos.mp (by rw [hJ]; exact Nat.succ_pos k)))
    (hjl : j = J.orderEmbOfFin hJ (Fin.last k))
    (hk1 : k ≤ n)
    (i : {x : Fin n // x ∉ I'})
    (hq : Fin (k+1)) (hqv : hq = (((insert i.1 I').orderIsoOfFin
      (by rw [Finset.card_insert_of_notMem i.2, hI'])).symm ⟨i.1, Finset.mem_insert_self _ _⟩
      : Fin (k+1))) :
    (-1 : ℤ) ^ ((hq : ℕ) + k + (i.1 : ℕ) + (j : ℕ))
      = (-1 : ℤ) ^ (((((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ)
        + ((((Finset.univ \ (J.erase j)).orderIsoOfFin (by rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ)) := by
  have h1 : ((I'.filter (fun b => b < i.1)).card) = (hq : ℕ) := by
    have hpos := pos_eq_card_filter (insert i.1 I')
      (by rw [Finset.card_insert_of_notMem i.2, hI'])
      (((insert i.1 I').orderIsoOfFin
        (by rw [Finset.card_insert_of_notMem i.2, hI'])).symm ⟨i.1, Finset.mem_insert_self _ _⟩)
    have hep : ((insert i.1 I').orderEmbOfFin
        (by rw [Finset.card_insert_of_notMem i.2, hI']))
        (((insert i.1 I').orderIsoOfFin
          (by rw [Finset.card_insert_of_notMem i.2, hI'])).symm ⟨i.1, Finset.mem_insert_self _ _⟩)
        = i.1 := by
      have h := congrArg Subtype.val (OrderIso.apply_symm_apply
        ((insert i.1 I').orderIsoOfFin (by rw [Finset.card_insert_of_notMem i.2, hI']))
        (⟨i.1, Finset.mem_insert_self _ _⟩ : {x // x ∈ insert i.1 I'}))
      rwa [Finset.coe_orderIsoOfFin_apply] at h
    rw [hep] at hpos
    have hfil : ((insert i.1 I').filter (fun b => b < i.1)).card = (I'.filter (fun b => b < i.1)).card := by
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, hlt⟩
        · subst h
          exact absurd hlt (lt_irrefl _)
        · exact ⟨h, hlt⟩
      · rintro ⟨hb, hlt⟩
        exact ⟨Or.inr hb, hlt⟩
    rw [hfil] at hpos
    rw [hqv]
    exact hpos
  have h2 : ((((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ)
      = (i.1 : ℕ) - (hq : ℕ) := by
    have hval : ((((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ)
        = ((Finset.univ \ I').filter (fun b => b < i.1)).card := by
      have hp := pos_eq_card_filter (Finset.univ \ I') (by rw [cardc, hI'])
        (((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩)
      have hmem2 : ((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI']))
            (((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩)
          = ⟨i.1, by simp [i.2]⟩ := OrderIso.apply_symm_apply _ _
      have hmem : (Finset.univ \ I').orderEmbOfFin (by rw [cardc, hI'])
            (((Finset.univ \ I').orderIsoOfFin (by rw [cardc, hI'])).symm ⟨i.1, by simp [i.2]⟩)
          = i.1 := congrArg Subtype.val hmem2
      rw [hmem] at hp
      exact hp.symm
    rw [hval, sub_card_arith i.1 I']
    have h2u : (Finset.univ.filter (fun b : Fin n => b < i.1)).card = (i.1 : ℕ) := by
      rw [show (Finset.univ : Finset (Fin n)).filter (fun b => b < i.1) = Finset.Iio i.1 from by
        ext y
        simp [Finset.mem_Iio]]
      simp
    rw [h2u, ← h1]
  have h3 : ((((Finset.univ \ (J.erase j)).orderIsoOfFin (by rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ)
      = (j : ℕ) - k := by
    have hval : ((((Finset.univ \ (J.erase j)).orderIsoOfFin (by rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ)
        = ((Finset.univ \ (J.erase j)).filter (fun b => b < j)).card := by
      have hp := pos_eq_card_filter (Finset.univ \ (J.erase j))
        (by rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])
        (((Finset.univ \ (J.erase j)).orderIsoOfFin (by
          rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩)
      have hmem2 : ((Finset.univ \ (J.erase j)).orderIsoOfFin (by
            rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel]))
            (((Finset.univ \ (J.erase j)).orderIsoOfFin (by
              rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩)
          = ⟨j, by simp⟩ := OrderIso.apply_symm_apply _ _
      have hmem : (Finset.univ \ (J.erase j)).orderEmbOfFin (by
            rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])
            (((Finset.univ \ (J.erase j)).orderIsoOfFin (by
              rw [cardc, Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel])).symm ⟨j, by simp⟩)
          = j := congrArg Subtype.val hmem2
      rw [hmem] at hp
      exact hp.symm
    rw [hval, sub_card_arith j (J.erase j)]
    have h2u : (Finset.univ.filter (fun b : Fin n => b < j)).card = (j : ℕ) := by
      rw [show (Finset.univ : Finset (Fin n)).filter (fun b => b < j) = Finset.Iio j from by
        ext y
        simp [Finset.mem_Iio]]
      simp
    rw [h2u]
    have hJf : ((J.erase j).filter (fun b => b < j)).card = k := by
      rw [show (J.erase j).filter (fun b => b < j) = J.erase j from by
        apply Finset.filter_true_of_mem
        intro b hb
        rw [Finset.mem_erase] at hb
        have hle := Finset.le_max' J b hb.2
        rw [← hjmax] at hle
        exact lt_of_le_of_ne hle hb.1]
      rw [Finset.card_erase_of_mem hj, hJ, Nat.add_sub_cancel]
    rw [hJf]
  have hqle : (hq : ℕ) ≤ (i.1 : ℕ) := by
    have hsub : I'.filter (fun b => b < i.1) ⊆ (Finset.univ : Finset (Fin n)).filter (fun b => b < i.1) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb.2
    have h1' : (I'.filter (fun b => b < i.1)).card
        ≤ ((Finset.univ : Finset (Fin n)).filter (fun b => b < i.1)).card :=
      Finset.card_le_card hsub
    have h2' : ((Finset.univ : Finset (Fin n)).filter (fun b => b < i.1)).card = (i.1 : ℕ) := by
      rw [show (Finset.univ : Finset (Fin n)).filter (fun b => b < i.1) = Finset.Iio i.1 from by
        ext y
        simp [Finset.mem_Iio]]
      simp
    have h3' : (I'.filter (fun b => b < i.1)).card = (hq : ℕ) := h1
    omega
  have hjle : k ≤ (j : ℕ) := by
    have hle := le_of_strictMono (J.orderEmbOfFin hJ) (J.orderEmbOfFin hJ).strictMono (Fin.last k)
    have hk : ((Fin.last k : Fin (k+1)) : ℕ) = k := rfl
    rw [hk] at hle
    calc k = ((Fin.last k : Fin (k+1)) : ℕ) := hk.symm
      _ ≤ ((J.orderEmbOfFin hJ) (Fin.last k) : ℕ) := hle
      _ = (j : ℕ) := by rw [hjl]
  apply neg_one_pow_parity (m := (hq : ℕ) + k)
  have hh2 := h2
  have hh3 := h3
  have hh1 := hqle
  omega

-- The post-IH sum identity (Goal2 Step 3).

-- inlined from FSum.lean
lemma final_sum_recombine {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (J : Finset (Fin n))
    (hJ : J.card = k+1) (j : Fin n) (hjm : j ∈ J)
    (hjmax : j = J.max' (Finset.card_pos.mp (by rw [hJ]; exact Nat.succ_pos k)))
    (hjl : j = J.orderEmbOfFin hJ (Fin.last k))
    (hkn : k + 1 ≤ n) (hJ'c : (J.erase j).card = k)
    (I' : {I' : Finset (Fin n) // I'.card = k}) :
    (∑ i : {i : Fin n // i ∉ I'.1},
        (-1 : ℤ) ^ (((((insert i.1 I'.1).orderIsoOfFin
            (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
          ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k) *
        A i.1 j *
        det k (A.submatrix
          (fun u : Fin k => I'.1.orderEmbOfFin I'.2 u)
          (fun v : Fin k => (J.erase j).orderEmbOfFin hJ'c v)) *
      (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (i.1 : ℕ) + J.sum (fun i => (i : ℕ))) *
      det (n - k - 1) (A.submatrix
        (fun t => (Finset.univ \ insert i.1 I'.1).orderEmbOfFin
          (card_compl'local_6 (insert i.1 I'.1) (by rw [Finset.card_insert_of_notMem i.2, I'.2])) t)
        (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_6 J hJ) t)))
      = det k (submatrixSel k k A (I'.1.orderEmbOfFin I'.2) ((J.erase j).orderEmbOfFin hJ'c)) *
        (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (J.erase j).sum (fun i => (i : ℕ))) *
        det (n - k) (A.submatrix
          (fun t => (Finset.univ \ I'.1).orderEmbOfFin (card_compl'local_6 I'.1 I'.2) t)
          (fun t => (Finset.univ \ (J.erase j)).orderEmbOfFin (card_compl'local_6 (J.erase j) hJ'c) t)) := by
  have cardcJ : ((Finset.univ \ (J.erase j)).erase j).card = n - (k+1) := by
    rw [Finset.card_erase_of_mem (by simp), card_compl'local_6 (J.erase j) hJ'c]; omega
  have cardcI : ∀ i : {i : Fin n // i ∉ I'.1}, ((Finset.univ \ I'.1).erase i.1).card = n - (k+1) := by
    intro i
    rw [Finset.card_erase_of_mem (by simp [i.2]), card_compl'local_6 I'.1 I'.2]; omega
  have hrow : ∀ i : {i : Fin n // i ∉ I'.1},
      ((Finset.univ \ insert i.1 I'.1).orderEmbOfFin
          (card_compl'local_6 (insert i.1 I'.1) (by rw [Finset.card_insert_of_notMem i.2, I'.2])) : Fin (n - k - 1) → Fin n)
        = ((Finset.univ \ I'.1).erase i.1).orderEmbOfFin
            (by rw [Finset.card_erase_of_mem (by simp [i.2]), card_compl'local_6 I'.1 I'.2]) := by
    intro i
    have hset : Finset.univ \ insert i.1 I'.1 = (Finset.univ \ I'.1).erase i.1 := by
      rw [Finset.sdiff_insert]
    exact orderEmb_congr (m := n - k - 1) hset _ _
  have hcol : ((Finset.univ \ J).orderEmbOfFin (card_compl'local_6 J hJ) : Fin (n - k - 1) → Fin n)
      = ((Finset.univ \ (J.erase j)).erase j).orderEmbOfFin
          (by rw [Finset.card_erase_of_mem (by simp), card_compl'local_6 (J.erase j) hJ'c]; omega) := by
    have hset : Finset.univ \ J = (Finset.univ \ (J.erase j)).erase j := by
      rw [Finset.sdiff_erase (Finset.mem_univ j), Finset.erase_insert]
      simp [hjm]
    exact orderEmb_congr (m := n - k - 1) hset _ _
  have hinner := inner_id A I'.1 (J.erase j) I'.2 hJ'c j (by simp) (by omega)
  have hJsum := sum_erase_add J j hjm
  have hterm : ∀ i : {i : Fin n // i ∉ I'.1},
      (-1 : ℤ) ^ (((((insert i.1 I'.1).orderIsoOfFin
            (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
          ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k)
        * (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (i.1 : ℕ) + J.sum (fun i => (i : ℕ)))
        * A i.1 j
        * det k (A.submatrix
            (fun u : Fin k => I'.1.orderEmbOfFin I'.2 u)
            (fun v : Fin k => (J.erase j).orderEmbOfFin hJ'c v))
        * det (n - k - 1) (A.submatrix
            (fun t : Fin (n - (k+1)) => ((Finset.univ \ I'.1).erase i.1).orderEmbOfFin (cardcI i) t)
            (fun t => ((Finset.univ \ (J.erase j)).erase j).orderEmbOfFin
              (by have h := card_compl'local_6 (J.erase j) hJ'c
                  rw [Finset.card_erase_of_mem (by simp)]; omega) t))
      = (let detk := det k (A.submatrix
            (fun u : Fin k => I'.1.orderEmbOfFin I'.2 u)
            (fun v : Fin k => (J.erase j).orderEmbOfFin hJ'c v))
         let detn := det (n - k - 1) (A.submatrix
            (fun t : Fin (n - (k+1)) => ((Finset.univ \ I'.1).erase i.1).orderEmbOfFin (cardcI i) t)
            (fun t => ((Finset.univ \ (J.erase j)).erase j).orderEmbOfFin
              (by have h := card_compl'local_6 (J.erase j) hJ'c
                  rw [Finset.card_erase_of_mem (by simp)]; omega) t))
         let sgn2 := (-1 : ℤ) ^ (((((Finset.univ \ I'.1).orderIsoOfFin (card_compl'local_6 I'.1 I'.2)).symm
              ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ) + ((((Finset.univ \ (J.erase j)).orderIsoOfFin
              (card_compl'local_6 (J.erase j) hJ'c)).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ))
         detk * (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (J.erase j).sum (fun i => (i : ℕ)))
           * (sgn2 * A i.1 j * detn)) := by
    intro i
    simp only [hrow i, hcol]
    have hs : (-1 : ℤ) ^ (((((insert i.1 I'.1).orderIsoOfFin
            (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
          ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k)
        * (-1 : ℤ) ^ ((i.1 : ℕ) + (j : ℕ))
        = (-1 : ℤ) ^ (((((Finset.univ \ I'.1).orderIsoOfFin (card_compl'local_6 I'.1 I'.2)).symm
              ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ) + ((((Finset.univ \ (J.erase j)).orderIsoOfFin
              (card_compl'local_6 (J.erase j) hJ'c)).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ)) := by
      rw [← pow_add]
      rw [show (((((insert i.1 I'.1).orderIsoOfFin
              (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
            ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k + ((i.1 : ℕ) + (j : ℕ)))
          = (((((insert i.1 I'.1).orderIsoOfFin
              (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
            ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k + (i.1 : ℕ) + (j : ℕ)) from by ring]
      exact sign_rank_local I'.1 I'.2 J hJ j hjm hjmax hjl (by omega) i
        (((insert i.1 I'.1).orderIsoOfFin (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
          ⟨i.1, Finset.mem_insert_self _ _⟩) rfl
    have hsplit : (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (i.1 : ℕ) + J.sum (fun i => (i : ℕ)))
        = (-1 : ℤ) ^ ((i.1 : ℕ) + (j : ℕ))
          * (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (J.erase j).sum (fun i => (i : ℕ))) := by
      rw [← pow_add]
      congr 1
      rw [hJsum]
      ring
    dsimp only
    have hq' : ((((insert i.1 I'.1).orderIsoOfFin
          (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ)
        = (I'.1.filter (fun b => b < i.1)).card := by
      have h := pos_mem_val (insert i.1 I'.1) (by rw [Finset.card_insert_of_notMem i.2, I'.2])
        (Finset.mem_insert_self _ _) _ rfl
      rwa [show (insert i.1 I'.1).filter (fun b => b < i.1) = I'.1.filter (fun b => b < i.1) from by
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h | h, hlt⟩
          · subst h; exact absurd hlt (lt_irrefl _)
          · exact ⟨h, hlt⟩
        · rintro ⟨hb, hlt⟩
          exact ⟨Or.inr hb, hlt⟩] at h
    have hfilJ : ((J.erase j).filter (fun b => b < j)).card = k := by
      rw [show (J.erase j).filter (fun b => b < j) = J.erase j from by
        apply Finset.filter_true_of_mem
        intro b hb
        rw [Finset.mem_erase] at hb
        have hle := Finset.le_max' J b hb.2
        rw [← hjmax] at hle
        exact lt_of_le_of_ne hle hb.1]
      rw [Finset.card_erase_of_mem hjm, hJ, Nat.add_sub_cancel]
    have h2 : ((((Finset.univ \ I').orderIsoOfFin (card_compl'local_6 I'.1 I'.2)).symm
          ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ) = (i.1 : ℕ) - (I'.1.filter (fun b => b < i.1)).card :=
      pos_compl_val I'.1 I'.2 i.2 _ rfl
    have h3 : ((((Finset.univ \ (J.erase j)).orderIsoOfFin (card_compl'local_6 (J.erase j) hJ'c)).symm
          ⟨j, by simp⟩ : Fin (n - k)) : ℕ) = (j : ℕ) - ((J.erase j).filter (fun b => b < j)).card :=
      pos_compl_val (J.erase j) hJ'c (by simp : j ∉ J.erase j) _ rfl
    have hqle : (I'.1.filter (fun b => b < i.1)).card ≤ (i.1 : ℕ) := by
      have hsub : I'.1.filter (fun b => b < i.1) ⊆ (Finset.univ : Finset (Fin n)).filter (fun b => b < i.1) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb.2
      have := Finset.card_le_card hsub
      rw [show (Finset.univ : Finset (Fin n)).filter (fun b => b < i.1) = Finset.Iio i.1 from by
        ext y; simp [Finset.mem_Iio]] at this
      simpa using this
    have hjle : ((J.erase j).filter (fun b => b < j)).card ≤ (j : ℕ) := by
      have hsub : (J.erase j).filter (fun b => b < j) ⊆ (Finset.univ : Finset (Fin n)).filter (fun b => b < j) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb.2
      have := Finset.card_le_card hsub
      rw [show (Finset.univ : Finset (Fin n)).filter (fun b => b < j) = Finset.Iio j from by
        ext y; simp [Finset.mem_Iio]] at this
      simpa using this
    have key : (-1 : ℤ) ^ (((((insert i.1 I'.1).orderIsoOfFin
            (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
          ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k
          + (I'.1.sum (fun i => (i : ℕ)) + (i.1 : ℕ) + J.sum (fun i => (i : ℕ))))
        = (-1 : ℤ) ^ (((((Finset.univ \ I'.1).orderIsoOfFin (card_compl'local_6 I'.1 I'.2)).symm
              ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ) + ((((Finset.univ \ (J.erase j)).orderIsoOfFin
              (card_compl'local_6 (J.erase j) hJ'c)).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ)
          + (I'.1.sum (fun i => (i : ℕ)) + (J.erase j).sum (fun i => (i : ℕ)))) := by
      apply neg_one_pow_parity (m := (I'.1.filter (fun b => b < i.1)).card + k)
      have hhq := hq'
      have hh2 := h2
      have hh3 := h3
      have hhfil := hfilJ
      have hhJ := hJsum
      omega
    have hmain : (-1 : ℤ) ^ (((((insert i.1 I'.1).orderIsoOfFin
            (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
          ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k
          + (I'.1.sum (fun i => (i : ℕ)) + (i.1 : ℕ) + J.sum (fun i => (i : ℕ))))
        = (-1 : ℤ) ^ (((((Finset.univ \ I'.1).orderIsoOfFin (card_compl'local_6 I'.1 I'.2)).symm
              ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ) + ((((Finset.univ \ (J.erase j)).orderIsoOfFin
              (card_compl'local_6 (J.erase j) hJ'c)).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ)
          + (I'.1.sum (fun i => (i : ℕ)) + (J.erase j).sum (fun i => (i : ℕ)))) := by
      apply neg_one_pow_parity (m := (I'.1.filter (fun b => b < i.1)).card + k)
      have hhq := hq'
      have hh2 := h2
      have hh3 := h3
      have hhfil := hfilJ
      have hhJ := hJsum
      omega
    rw [show (-1 : ℤ) ^ (((((insert i.1 I'.1).orderIsoOfFin
            (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
          ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k)
          * (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (i.1 : ℕ) + J.sum (fun i => (i : ℕ)))
        = (-1 : ℤ) ^ (((((insert i.1 I'.1).orderIsoOfFin
            (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
          ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k
          + (I'.1.sum (fun i => (i : ℕ)) + (i.1 : ℕ) + J.sum (fun i => (i : ℕ)))) from by
      rw [← pow_add]]
    rw [hmain]
    ring
  rw [hinner]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show submatrixSel k k A (I'.1.orderEmbOfFin I'.2) ((J.erase j).orderEmbOfFin hJ'c)
      = A.submatrix (fun u => I'.1.orderEmbOfFin I'.2 u)
        (fun v => (J.erase j).orderEmbOfFin hJ'c v) from rfl]
  have hs2 : (-1 : ℤ) ^ (((((insert i.1 I'.1).orderIsoOfFin (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k) * (-1 : ℤ) ^ ((i.1 : ℕ) + (j : ℕ)) = (-1 : ℤ) ^ (((((Finset.univ \ I').orderIsoOfFin (card_compl'local_6 I'.1 I'.2)).symm ⟨i.1, by simp [i.2]⟩ : Fin (n - k)) : ℕ) + ((((Finset.univ \ (J.erase j)).orderIsoOfFin (card_compl'local_6 (J.erase j) hJ'c)).symm ⟨j, by simp⟩ : Fin (n - k)) : ℕ)) := by
    rw [← pow_add]
    rw [show ((((insert i.1 I'.1).orderIsoOfFin (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k + ((i.1 : ℕ) + (j : ℕ)) = ((((insert i.1 I'.1).orderIsoOfFin (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k + (i.1 : ℕ) + (j : ℕ) from by ring]
    exact sign_rank_local I'.1 I'.2 J hJ j hjm hjmax hjl (by omega) i (((insert i.1 I'.1).orderIsoOfFin (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm ⟨i.1, Finset.mem_insert_self _ _⟩) rfl
  have hsp : (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (i.1 : ℕ) + J.sum (fun i => (i : ℕ))) = (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ))) * (-1 : ℤ) ^ ((i.1 : ℕ) + (j : ℕ)) * (-1 : ℤ) ^ ((J.erase j).sum (fun i => (i : ℕ))) := by
    rw [← pow_add, ← pow_add]
    congr 1
    rw [hJsum]; ring
  rw [hsp, ← hs2]
  rw [hrow i, hcol]
  ring_nf
  rfl

-- inlined from Ind-StepH.lean
-- The key step identity: for j = last element of J, expanding the k+1-square submatrix
-- A[I|J] along the last column.
lemma step_expand {n k' : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I J : Finset (Fin n))
    (hI : I.card = k'+1) (hJ : J.card = k'+1) :
    det (k'+1) (submatrixSel (k'+1) (k'+1) A (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ))
      = ∑ p : Fin (k'+1),
          (-1 : ℤ) ^ ((p : ℕ) + (k' : ℕ)) *
            A (I.orderEmbOfFin hI p) (J.orderEmbOfFin hJ (Fin.last k')) *
            det k' (A.submatrix
              (fun u => (I.erase (I.orderEmbOfFin hI p)).orderEmbOfFin
                (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I hI p), hI, Nat.add_sub_cancel]) u)
              (fun v => (J.erase (J.orderEmbOfFin hJ (Fin.last k'))).orderEmbOfFin
                (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J hJ (Fin.last k')), hJ, Nat.add_sub_cancel]) v)) := by
  have hmath : (submatrixSel (k'+1) (k'+1) A (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det
      = ∑ p : Fin (k'+1),
          (-1 : ℤ) ^ ((p : ℕ) + ((Fin.last k' : Fin (k'+1)) : ℕ)) *
            (submatrixSel (k'+1) (k'+1) A (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)) p (Fin.last k') *
            ((submatrixSel (k'+1) (k'+1) A (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).submatrix
              p.succAbove (Fin.last k').succAbove).det :=
    Matrix.det_succ_column _ (Fin.last k')
  have hdet : det (k'+1) (submatrixSel (k'+1) (k'+1) A (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ))
      = (submatrixSel (k'+1) (k'+1) A (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det := by
    show detRec (k'+1) _ = _
    exact det_eq_mathlib (k'+1) _
  rw [hdet, hmath]
  apply Finset.sum_congr rfl
  intro p _
  rw [submatrixSel_succAbove A I J hI hJ p]
  simp only [submatrixSel, (by simp : ((Fin.last k' : Fin (k'+1)) : ℕ) = k')]
  congr 2
  · exact (det_eq_mathlib k' _).symm

-- inlined from Step4.lean
private lemma card_compl'local_7 {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) :
    (Finset.univ \ J).card = n - k := by
  rw [Finset.card_sdiff (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin, hJ]

-- inlined from Step4.lean
private lemma cardc_ {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ \ S).card = n - S.card := by
  rw [Finset.card_sdiff (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 1600000

-- Step 4 (IH recombination), arithmetic core: after applying the IH and inner_id the
-- remaining summand is constant in i, so the sum is card * term.

-- inlined from Step4.lean
lemma recombine_arith {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I' : Finset (Fin n))
    (hI' : I'.card = k) (J' : Finset (Fin n)) (hJ' : J'.card = k) :
    (∑ _i : {i : Fin n // i ∉ I'},
        det k (A.submatrix (fun u => I'.orderEmbOfFin hI' u) (fun v => J'.orderEmbOfFin hJ' v)) *
          (-1 : ℤ) ^ (0) *
          det (n - k) (A.submatrix
            (fun t => (Finset.univ \ I').orderEmbOfFin (card_compl'local_7 I' hI') t)
            (fun t => (Finset.univ \ J').orderEmbOfFin (card_compl'local_7 J' hJ') t)))
      = det k (A.submatrix (fun u => I'.orderEmbOfFin hI' u) (fun v => J'.orderEmbOfFin hJ' v)) *
          (-1 : ℤ) ^ (0) * ((Finset.univ \ I').card) *
          det (n - k) (A.submatrix
            (fun t => (Finset.univ \ I').orderEmbOfFin (card_compl'local_7 I' hI') t)
            (fun t => (Finset.univ \ J').orderEmbOfFin (card_compl'local_7 J' hJ') t)) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [show (Finset.univ : Finset {i : Fin n // i ∉ I'}).card = (Finset.univ \ I').card from by
    rw [Finset.card_univ, Fintype.card_subtype]
    congr 1
    ext x
    simp]
  ring

-- Step 1 with the erase-embedding normalisation: the sum of column-expanded
-- determinants equals the sum of the expanded summands.

-- inlined from Step4.lean
lemma hexp_fixed {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (J : Finset (Fin n))
    (hJ : J.card = k+1) (j : Fin n) (hjm : j ∈ J)
    (hjlast : j = J.orderEmbOfFin hJ (Fin.last k)) :
    (∑ I : {I : Finset (Fin n) // I.card = k+1},
      det (k+1) (submatrixSel (k+1) (k+1) A (I.1.orderEmbOfFin I.2) (J.orderEmbOfFin hJ)) *
        (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
        det (n - (k+1)) (A.submatrix
          (fun t => (Finset.univ \ I.1).orderEmbOfFin (card_compl'local_7 I.1 I.2) t)
          (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_7 J hJ) t)))
    = ∑ I : {I : Finset (Fin n) // I.card = k+1},
        (∑ p : Fin (k+1),
          (-1 : ℤ) ^ ((p : ℕ) + (k : ℕ)) *
            A (I.1.orderEmbOfFin I.2 p) j *
            det k (A.submatrix
              (fun u => (I.1.erase (I.1.orderEmbOfFin I.2 p)).orderEmbOfFin
                (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 I.2 p), I.2, Nat.add_sub_cancel]) u)
              (fun v => (J.erase j).orderEmbOfFin
                (by rw [Finset.card_erase_of_mem hjm, hJ, Nat.add_sub_cancel]) v))) *
        (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
        det (n - (k+1)) (A.submatrix
          (fun t => (Finset.univ \ I.1).orderEmbOfFin (card_compl'local_7 I.1 I.2) t)
          (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_7 J hJ) t)) := by
  apply Finset.sum_congr rfl
  intro I _
  subst hjlast
  rw [step_expand A I.1 J I.2 hJ]

open Matrix
open Classical

set_option maxHeartbeats 1600000

-- The succ case of the induction: assembly from the column expansion, the
-- reindexing identity (h1) and the per-I' recombination identity (h2).

-- inlined from Step4.lean
lemma succ_goal_assembly {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (J : Finset (Fin n))
    (hJ : J.card = k+1) (hkn : k + 1 ≤ n)
    (ih : ∀ (J : Finset (Fin n)) (hJ : J.card = k), k ≤ n →
      det n A = ∑ I : {I : Finset (Fin n) // I.card = k},
        det k (submatrixSel k k A (I.1.orderEmbOfFin I.2) (J.orderEmbOfFin hJ)) *
          (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
          det (n - k) (A.submatrix
            (fun t => (Finset.univ \ I.1).orderEmbOfFin (card_compl'local_7 I.1 I.2) t)
            (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_7 J hJ) t)))
    (h1 : ∀ (j : Fin n) (hJc : (J.erase j).card = k),
      (∑ I : {I : Finset (Fin n) // I.card = k+1},
        (∑ p : Fin (k+1),
          (-1 : ℤ) ^ ((p : ℕ) + (k : ℕ)) *
            A (I.1.orderEmbOfFin I.2 p) j *
            det k (A.submatrix
              (fun u : Fin k => (I.1.erase (I.1.orderEmbOfFin I.2 p)).orderEmbOfFin
                (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 I.2 p), I.2, Nat.add_sub_cancel]) u)
              (fun v : Fin k => (J.erase j).orderEmbOfFin hJc v))) *
        (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
        det (n - (k+1)) (A.submatrix
          (fun t => (Finset.univ \ I.1).orderEmbOfFin (card_compl'local_7 I.1 I.2) t)
          (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_7 J hJ) t)))
      = ∑ I' : {I' : Finset (Fin n) // I'.card = k},
          ∑ i : {i : Fin n // i ∉ I'.1},
            (-1 : ℤ) ^ (((((insert i.1 I'.1).orderIsoOfFin
                (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
              ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k) *
              A i.1 j *
              det k (A.submatrix
                (fun u : Fin k => I'.1.orderEmbOfFin I'.2 u)
                (fun v : Fin k => (J.erase j).orderEmbOfFin hJc v)) *
            (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (i.1 : ℕ) + J.sum (fun i => (i : ℕ))) *
            det (n - (k+1)) (A.submatrix
              (fun t => (Finset.univ \ insert i.1 I'.1).orderEmbOfFin
                (card_compl'local_7 (insert i.1 I'.1) (by rw [Finset.card_insert_of_notMem i.2, I'.2])) t)
              (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_7 J hJ) t)))
    (h2 : ∀ (I' : {I' : Finset (Fin n) // I'.card = k}) (j : Fin n) (hjm : j ∈ J)
      (hjmax : j = J.max' (Finset.card_pos.mp (by rw [hJ]; exact Nat.succ_pos k)))
      (hjl : j = J.orderEmbOfFin hJ (Fin.last k)) (hJc : (J.erase j).card = k),
      (∑ i : {i : Fin n // i ∉ I'.1},
        (-1 : ℤ) ^ (((((insert i.1 I'.1).orderIsoOfFin
            (by rw [Finset.card_insert_of_notMem i.2, I'.2])).symm
          ⟨i.1, Finset.mem_insert_self _ _⟩ : Fin (k+1)) : ℕ) + k) *
          A i.1 j *
          det k (A.submatrix
            (fun u : Fin k => I'.1.orderEmbOfFin I'.2 u)
            (fun v : Fin k => (J.erase j).orderEmbOfFin hJc v)) *
        (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (i.1 : ℕ) + J.sum (fun i => (i : ℕ))) *
        det (n - (k+1)) (A.submatrix
          (fun t => (Finset.univ \ insert i.1 I'.1).orderEmbOfFin
            (card_compl'local_7 (insert i.1 I'.1) (by rw [Finset.card_insert_of_notMem i.2, I'.2])) t)
          (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_7 J hJ) t)))
      = det k (submatrixSel k k A (I'.1.orderEmbOfFin I'.2) ((J.erase j).orderEmbOfFin hJc)) *
          (-1 : ℤ) ^ (I'.1.sum (fun i => (i : ℕ)) + (J.erase j).sum (fun i => (i : ℕ))) *
          det (n - k) (A.submatrix
            (fun t : Fin (n - k) => (Finset.univ \ I'.1).orderEmbOfFin (card_compl'local_7 I'.1 I'.2) t)
            (fun t => (Finset.univ \ (J.erase j)).orderEmbOfFin
              (card_compl'local_7 (J := J.erase j) (k := k) hJc) t)))
    : det n A = ∑ I : {I : Finset (Fin n) // I.card = k+1},
      det (k+1) (submatrixSel (k+1) (k+1) A (I.1.orderEmbOfFin I.2) (J.orderEmbOfFin hJ)) *
        (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
        det (n - (k+1)) (A.submatrix
          (fun t => (Finset.univ \ I.1).orderEmbOfFin (card_compl'local_7 I.1 I.2) t)
          (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local_7 J hJ) t)) := by
  set j : Fin n := J.orderEmbOfFin hJ (Fin.last k) with hjdef
  have hjm : j ∈ J := Finset.orderEmbOfFin_mem J hJ _
  have hJ'c : (J.erase j).card = k := by
    rw [Finset.card_erase_of_mem hjm, hJ, Nat.add_sub_cancel]
  rw [hexp_fixed A J hJ j hjm hjdef]
  rw [h1 j hJ'c]
  rw [ih (J.erase j) hJ'c (by omega)]
  apply Finset.sum_congr rfl
  intro I' _
  exact (h2 I' j hjm (by
    rw [hjdef, ← Finset.orderEmbOfFin_last hJ (Nat.succ_pos k)]
    congr 1) hjdef hJ'c).symm

-- inlined from mainid.lean
private lemma card_compl'_3 {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) :
    (Finset.univ \ J).card = n - k := by
  rw [Finset.card_sdiff (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin, hJ]

-- inlined from mainid.lean
private lemma submatrixDel_compl_eq {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (I J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k) :
    (submatrixDel A I J).submatrix
        (finCongr (by rw [hI]))
        (finCongr (by rw [hJ]))
      = A.submatrix
        (fun t => (Finset.univ \ I).orderEmbOfFin (card_compl'_3 I hI) t)
        (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'_3 J hJ) t) := by
  have h1 : ((Finset.univ \ I).orderEmbOfFin (by
        rw [Finset.card_sdiff (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hI])
      : Fin (n - k) ↪o Fin n) = ((Finset.univ \ I).orderEmbOfFin (card_compl'_3 I hI)) := by
    congr 2
  have h2 : ((Finset.univ \ J).orderEmbOfFin (by
        rw [Finset.card_sdiff (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin, hJ])
      : Fin (n - k) ↪o Fin n) = ((Finset.univ \ J).orderEmbOfFin (card_compl'_3 J hJ)) := by
    congr 2
  ext u v
  show A _ _ = A _ _
  exact congrArg₂ A (congrFun (congrArg DFunLike.coe h1) u) (congrFun (congrArg DFunLike.coe h2) v)

-- inlined from mainid.lean
private lemma laplace_third_factor {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (I J : Finset (Fin n)) (hI : I.card = k) (hJ : J.card = k) :
    det (n - k) ((submatrixDel A I J).submatrix (finCongr (by rw [hI])) (finCongr (by rw [hJ])))
      = det (n - k) (A.submatrix
          (fun t => (Finset.univ \ I).orderEmbOfFin (card_compl'_3 I hI) t)
          (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'_3 J hJ) t)) := by
  rw [submatrixDel_compl_eq A I J hI hJ]

-- The main identity, as a helper, reindexed over pairs of embeddings.

-- Induction core: for fixed A and J (card k), the Laplace identity, by induction on k.
lemma laplace_core (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    ∀ (k : ℕ) (J : Finset (Fin n)) (hJ : J.card = k), k ≤ n →
    det n A = ∑ I : {I : Finset (Fin n) // I.card = k},
      det k (submatrixSel k k A (I.1.orderEmbOfFin I.2) (J.orderEmbOfFin hJ)) *
        (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
        det (n - k) (A.submatrix
          (fun t => (Finset.univ \ I.1).orderEmbOfFin (card_compl'local I.1 I.2) t)
          (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local J hJ) t)) := by
  intro k
  induction k with
  | zero =>
    intro J hJ hkn
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp hJ
    subst hJ0
    rw [show (Finset.univ : Finset {I : Finset (Fin n) // I.card = 0})
        = ({(⟨(∅ : Finset (Fin n)), Finset.card_empty⟩)} : Finset _) from by
      ext ⟨I, hI⟩
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.card_eq_zero.mp hI]
    rw [Finset.sum_singleton]
    have h4 : ∀ t : Fin (n - 0),
          (Finset.univ \ (∅ : Finset (Fin n))).orderEmbOfFin
          (by simp : (Finset.univ \ (∅ : Finset (Fin n))).card = n - 0) t = (t : Fin n) := by
      intro t
      have h := Finset.orderEmbOfFin_unique
        (s := (Finset.univ : Finset (Fin n))) (h := by simp)
        (f := fun t : Fin (n - 0) => t) (fun x => Finset.mem_univ x) (fun a b hab => hab)
      exact (congrFun h t).symm
    have hd : det (n - 0) A = det n A := by
      show detRec (n - 0) A = detRec n A
      congr 1
    simp only [Finset.sum_empty, add_zero, pow_zero, mul_one]
    have hM : (A.submatrix (fun t : Fin (n - 0) =>
          (Finset.univ \ (∅ : Finset (Fin n))).orderEmbOfFin
          (by simp : (Finset.univ \ (∅ : Finset (Fin n))).card = n - 0) t) (fun t =>
          (Finset.univ \ (∅ : Finset (Fin n))).orderEmbOfFin
          (by simp : (Finset.univ \ (∅ : Finset (Fin n))).card = n - 0) t)) = A := by
      ext u v
      show A _ _ = A _ _
      exact congrArg₂ A (h4 u) (h4 v)
    rw [hM]
    have hd1 : det 0 (submatrixSel 0 0 A (fun x => x.elim0) (fun x => x.elim0)) = 1 := by
      show detRec 0 _ = 1
      rfl
    have hd1' : det 0 (submatrixSel 0 0 A ⇑((∅ : Finset (Fin n)).orderEmbOfFin
        (by simp : (∅ : Finset (Fin n)).card = 0))
        ⇑((∅ : Finset (Fin n)).orderEmbOfFin hJ)) = 1 := by
      show detRec 0 _ = 1
      rfl
    rw [hd, hd1']
    ring

  | succ k ih =>
    intro J hJ hkn
    -- j := the last element of J
    have hkpos : 0 < k+1 := Nat.succ_pos k
    set j : Fin n := J.orderEmbOfFin hJ (Fin.last k) with hjdef
    have hjm : j ∈ J := Finset.orderEmbOfFin_mem J hJ _
    have hJ'c : (J.erase j).card = k := by
      rw [Finset.card_erase_of_mem hjm, hJ, Nat.add_sub_cancel]
    have hJ'emb : J.erase j = J.erase (J.orderEmbOfFin hJ (Fin.last k)) := by rw [hjdef]
    have hemb : (fun v => ((J.erase j).orderEmbOfFin hJ'c) v)
        = fun v => J.orderEmbOfFin hJ ((Fin.last k).succAbove v) := by
      funext v
      show ((J.erase (J.orderEmbOfFin hJ (Fin.last k))).orderEmbOfFin
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J hJ _), hJ, Nat.add_sub_cancel]) v)
        = J.orderEmbOfFin hJ ((Fin.last k).succAbove v)
      exact (orderEmb_succAbove_erase J hJ (Fin.last k) v).symm
    -- Step 1: expand each det A[I|J] along the last column.
    have hexp : (∑ I : {I : Finset (Fin n) // I.card = k+1},
        det (k+1) (submatrixSel (k+1) (k+1) A (I.1.orderEmbOfFin I.2) (J.orderEmbOfFin hJ)) *
          (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
          det (n - (k+1)) (A.submatrix
            (fun t => (Finset.univ \ I.1).orderEmbOfFin (card_compl'local I.1 I.2) t)
            (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local J hJ) t)))
      = ∑ I : {I : Finset (Fin n) // I.card = k+1},
          (∑ p : Fin (k+1),
            (-1 : ℤ) ^ ((p : ℕ) + (k : ℕ)) *
              A (I.1.orderEmbOfFin I.2 p) j *
              det k (A.submatrix
                (fun u => (I.1.erase (I.1.orderEmbOfFin I.2 p)).orderEmbOfFin
                  (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 I.2 p), I.2, Nat.add_sub_cancel]) u)
                (fun v => (J.erase j).orderEmbOfFin hJ'c v))) *
            (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + J.sum (fun i => (i : ℕ))) *
            det (n - (k+1)) (A.submatrix
              (fun t => (Finset.univ \ I.1).orderEmbOfFin (card_compl'local I.1 I.2) t)
              (fun t => (Finset.univ \ J).orderEmbOfFin (card_compl'local J hJ) t)) := by
      apply Finset.sum_congr rfl
      intro I _
      rw [show (fun v => (J.erase j).orderEmbOfFin hJ'c v)
          = fun v => J.orderEmbOfFin hJ ((Fin.last k).succAbove v) from hemb]
      rw [step_expand A I.1 J I.2 hJ]
      rw [hemb]
    -- Step 4 assembly (Step4.succ_goal_assembly): column expansion, reindexing
    -- of the step sum and the per-I' recombination.
    exact succ_goal_assembly A J hJ hkn ih
      (fun j hJc => by
        rw [lhs_eq_sigma_sum A J hJ j hJc, sum_pair_step A J hJ j hJc]
        rw [Finset.sum_sigma']
        rfl)
      (fun I' j hjm hjmax hjl hJc => final_sum_recombine A J hJ j hjm hjmax hjl hkn hJc I')

theorem laplace (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (j : Finset (Fin n)) (hj : j.card = k) :
    det n A = ∑ I : {I : Finset (Fin n) // I.card = k},
      det k (submatrixSel k k A (I.1.orderEmbOfFin I.2) (j.orderEmbOfFin hj)) *
        (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + j.sum (fun i => (i : ℕ))) *
        det (n - k) ((submatrixDel A I.1 j).submatrix (finCongr (by rw [I.2])) (finCongr (by rw [hj]))) := by
  have hcore := laplace_core n A k j hj hkn
  rw [hcore]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [laplace_third_factor A I.1 j I.2 hj]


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
