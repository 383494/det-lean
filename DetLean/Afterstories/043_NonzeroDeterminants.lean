import DetLean.Prelude
import DetLean.Matrix.Basic
import DetLean.Determinant.Definition
import Mathlib.Tactic

/-!
# Nonzero determinants

Ordering lemmas for lists of reals, consequences of a vanishing determinant for the
diagonal entries, tests that force a determinant to be nonzero, and tests that force
a real determinant to be positive.
-/

namespace Det

/-! ## Some facts about the size of real numbers -/

/-- 1. Theorem: among finitely many reals there is one that is at least all of them. -/
theorem exists_max (n : ℕ) (hn : 0 < n) (y : Fin n → ℝ) :
    ∃ i : Fin n, ∀ k : Fin n, y k ≤ y i := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) y
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨i, fun k => hi k (Finset.mem_univ k)⟩

/-- 2. Theorem: for `n ≥ 2` there are two distinct indices `i ≠ j` with `y i ≥ y j` and
`y i ≥ y j ≥ y k` for every `k ≠ i` (hence also `y j ≥ y k` for `k ≠ i` and
`y i ≥ y k` for all `k`). -/
theorem exists_max_second (n : ℕ) (hn : 2 ≤ n) (y : Fin n → ℝ) :
    ∃ i j : Fin n, i ≠ j ∧
      (∀ k : Fin n, k ≠ i → y i ≥ y j ∧ y j ≥ y k) ∧
      (∀ k : Fin n, k ≠ i → y j ≥ y k) ∧
      (∀ k : Fin n, y i ≥ y k) := by
  obtain ⟨i, hi⟩ := exists_max n (by omega) y
  have hcard : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hjmem, hj⟩ :=
    Finset.exists_max_image (Finset.univ.erase i : Finset (Fin n)) y
      (Finset.card_pos.mp hcard)
  have hji : j ≠ i := (Finset.mem_erase.mp hjmem).1
  have hj' : ∀ k : Fin n, k ≠ i → y k ≤ y j := fun k hk =>
    hj k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  exact ⟨i, j, hji.symm, fun k hk => ⟨hi j, hj' k hk⟩, hj', hi⟩

/-- 3. Theorem: among nonnegative reals that are not all zero there is a largest one,
and it is positive. -/
theorem exists_max_pos (n : ℕ) (hn : 0 < n) (y : Fin n → ℝ)
    (hnonneg : ∀ k, 0 ≤ y k) (hne : ∃ k, y k ≠ 0) :
    ∃ i : Fin n, (∀ k : Fin n, y k ≤ y i) ∧ 0 < y i := by
  obtain ⟨i, hi⟩ := exists_max n hn y
  obtain ⟨k, hk⟩ := hne
  refine ⟨i, hi, ?_⟩
  rcases eq_or_lt_of_le (hnonneg i) with h | h
  · exfalso
    refine hk (le_antisymm ?_ (hnonneg k))
    calc y k ≤ y i := hi k
      _ = 0 := h.symm
  · exact h

/-- 4. Theorem: for `n ≥ 2` and nonnegative reals not all zero there are distinct
`i ≠ j` as in (2), with in addition `y i > 0`. -/
theorem exists_max_second_pos (n : ℕ) (hn : 2 ≤ n) (y : Fin n → ℝ)
    (hnonneg : ∀ k, 0 ≤ y k) (hne : ∃ k, y k ≠ 0) :
    ∃ i j : Fin n, i ≠ j ∧
      (∀ k : Fin n, k ≠ i → y i ≥ y j ∧ y j ≥ y k) ∧
      0 < y i ∧
      (∀ k : Fin n, k ≠ i → y j ≥ y k) ∧
      (∀ k : Fin n, y i ≥ y k) := by
  obtain ⟨i, j, hij, h1, h2, h3⟩ := exists_max_second n hn y
  obtain ⟨k, hk⟩ := hne
  have hpos : 0 < y i := by
    rcases eq_or_lt_of_le (hnonneg i) with h | h
    · exfalso
      refine hk (le_antisymm ?_ (hnonneg k))
      calc y k ≤ y i := h3 k
        _ = 0 := h.symm
    · exact h
  exact ⟨i, j, hij, h1, hpos, h2, h3⟩

/-! ## Properties of matrices with determinant zero -/
/-- Key step: a nonzero kernel vector of a matrix with vanishing determinant yields an
index whose diagonal entry is dominated by the off-diagonal row sum. -/
private theorem exists_row_dominated_of_det_eq_zero (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det = 0) :
    ∃ i : Fin n, |A i i| ≤ ∑ u ∈ Finset.univ.erase i, |A i u| := by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv' : ∃ k, v k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  have hn : 0 < n := by
    rcases n with _ | m
    · obtain ⟨k, _⟩ := hv'
      exact k.elim0
    · exact Nat.succ_pos m
  obtain ⟨i, hi⟩ := exists_max n hn (fun k => |v k|)
  have hvi : v i ≠ 0 := by
    obtain ⟨k, hk⟩ := hv'
    intro h0
    apply hk
    have hle : |v k| ≤ |v i| := hi k
    rw [h0, abs_zero] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hrow : A i i * v i = -∑ u ∈ Finset.univ.erase i, A i u * v u := by
    have h0 : ∑ u : Fin n, A i u * v u = 0 := by
      have := congrFun hAv i
      simpa [Matrix.mulVec, dotProduct] using this
    have hsplit : (∑ u : Fin n, A i u * v u)
        = A i i * v i + ∑ u ∈ Finset.univ.erase i, A i u * v u := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      exact add_comm _ _
    rw [h0] at hsplit
    linarith
  have hkey : |A i i| * |v i| ≤ (∑ u ∈ Finset.univ.erase i, |A i u|) * |v i| := by
    have h1 : |A i i| * |v i| = |∑ u ∈ Finset.univ.erase i, A i u * v u| := by
      rw [← abs_mul, hrow, abs_neg]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    -- bound the sum by the row sum times the maximal entry
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi u) (abs_nonneg _)
  have hvipos : 0 < |v i| := abs_pos.mpr hvi
  exact ⟨i, le_of_mul_le_mul_right hkey hvipos⟩

/-- 5. Theorem: if an `n × n` matrix has determinant `0`, then for some `i`,
`|[A]_{i,i}| ≤ ∑_{u ≠ i} |[A]_{i,u}|`. -/
theorem exists_diag_abs_le_row_sum_of_det_eq_zero (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det = 0) :
    ∃ i : Fin n, |A i i| ≤ ∑ u ∈ Finset.univ.erase i, |A i u| := by
  exact exists_row_dominated_of_det_eq_zero n A hdet

/-- 6. Example: for `A = [0 1; -1 0]` (whose determinant is `1 ≠ 0`) the inequality of
(5) nevertheless holds for `i = 1` and `i = 2`. -/
theorem example_two_by_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    A.det = 1 ∧ ∀ i : Fin 2, |A i i| ≤ ∑ u ∈ Finset.univ.erase i, |A i u| := by
  have h00 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by
    norm_num [Matrix.cons_val_zero]
  have h01 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1 := by
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h10 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -1 := by
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h11 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum0 : ∑ u ∈ Finset.univ.erase (0 : Fin 2),
      |(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 u| = 1 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
    simp [h00, h01]
  have hsum1 : ∑ u ∈ Finset.univ.erase (1 : Fin 2),
      |(!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 u| = 1 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
    simp [h10, h11]
  constructor
  · rw [Matrix.det_fin_two_of]
    norm_num [h00, h01, h10, h11]
  intro i
  fin_cases i
  · simp [h00, hsum0]
  · simp [h11, hsum1]

private theorem exists_pair_diag_abs_le_row_sums_aux (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det = 0) :
    ∃ j k : Fin n, j ≠ k ∧
      |A j j| * |A k k| ≤
        (∑ p ∈ Finset.univ.erase j, |A j p|) *
          (∑ q ∈ Finset.univ.erase k, |A k q|) := by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv' : ∃ k, v k ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hv (funext hc)
  obtain ⟨i, hi⟩ := exists_max n (by omega) (fun k => |v k|)
  have hi' : ∀ k, |v k| ≤ |v i| := fun k => hi k
  have hvi : 0 < |v i| := by
    obtain ⟨k, hk⟩ := hv'
    apply abs_pos.mpr
    intro h0
    apply hk
    have hle : |v k| ≤ |v i| := hi' k
    rw [h0, abs_zero] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hrow : ∀ t : Fin n, A t t * v t = -∑ u ∈ Finset.univ.erase t, A t u * v u := by
    intro t
    have h0 : ∑ u : Fin n, A t u * v u = 0 := by
      have := congrFun hAv t
      simpa [Matrix.mulVec, dotProduct] using this
    have hsplit : (∑ u : Fin n, A t u * v u)
        = A t t * v t + ∑ u ∈ Finset.univ.erase t, A t u * v u := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t)]
      exact add_comm _ _
    rw [h0] at hsplit
    linarith
  have hdom : |A i i| ≤ ∑ u ∈ Finset.univ.erase i, |A i u| := by
    have h1 : |A i i| * |v i| = |∑ u ∈ Finset.univ.erase i, A i u * v u| := by
      rw [← abs_mul, hrow i, abs_neg]
    have h2 : |∑ u ∈ Finset.univ.erase i, A i u * v u|
        ≤ (∑ u ∈ Finset.univ.erase i, |A i u|) * |v i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun u _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hi' u) (abs_nonneg _)
    exact le_of_mul_le_mul_right (h1.trans_le h2) hvi
  by_cases hcase : ∃ m : Fin n, m ≠ i ∧ |A m m| ≤ ∑ u ∈ Finset.univ.erase m, |A m u|
  · obtain ⟨m, hmi, hm⟩ := hcase
    exact ⟨i, m, hmi.symm, mul_le_mul hdom hm (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)⟩
  · push_neg at hcase
    have hcard : 0 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, hjm, hj⟩ :=
      Finset.exists_max_image (Finset.univ.erase i : Finset (Fin n)) (fun k => |v k|)
        (Finset.card_pos.mp hcard)
    have hji : j ≠ i := (Finset.mem_erase.mp hjm).1
    have hj' : ∀ k : Fin n, k ≠ i → |v k| ≤ |v j| := fun k hk =>
      hj k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    rcases eq_or_lt_of_le (abs_nonneg (v j)) with hvj | hvj
    · -- v is supported at i only
      have hsupp : ∀ u, u ≠ i → v u = 0 := by
        intro u hu
        have h1 : |v u| ≤ |v j| := hj' u hu
        have h2 : |v j| = 0 := hvj.symm
        have h3 : |v u| ≤ 0 := h2 ▸ h1
        exact abs_eq_zero.mp (le_antisymm h3 (abs_nonneg _))
      have hAii : A i i = 0 := by
        have h1 : A i i * v i = 0 := by
          rw [hrow i]
          have h2 : (∑ u ∈ Finset.univ.erase i, A i u * v u) = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            rw [hsupp u (Finset.mem_erase.mp hu).1, mul_zero]
          rw [h2, neg_zero]
        exact (mul_eq_zero.mp h1).resolve_right (by intro h; exact hvi.ne' (by rw [h, abs_zero]))
      refine ⟨i, j, hji.symm, ?_⟩
      rw [hAii, abs_zero, zero_mul]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · -- product argument
      have hle1 : |A j j| * |v j| ≤ (∑ u ∈ Finset.univ.erase j, |A j u|) * |v i| := by
        have h1 : |A j j| * |v j| = |∑ u ∈ Finset.univ.erase j, A j u * v u| := by
          rw [← abs_mul, hrow j, abs_neg]
        rw [h1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun u _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hi' u) (abs_nonneg _)
      have hle2 : |A i i| * |v i| ≤ (∑ u ∈ Finset.univ.erase i, |A i u|) * |v j| := by
        have h1 : |A i i| * |v i| = |∑ u ∈ Finset.univ.erase i, A i u * v u| := by
          rw [← abs_mul, hrow i, abs_neg]
        rw [h1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun u hu => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hj' u (Finset.mem_erase.mp hu).1) (abs_nonneg _)
      have hprod : (|A i i| * |v i|) * (|A j j| * |v j|)
          ≤ ((∑ u ∈ Finset.univ.erase i, |A i u|) * |v j|) *
            ((∑ u ∈ Finset.univ.erase j, |A j u|) * |v i|) :=
        mul_le_mul hle2 hle1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _))
      have hvij : (0:ℝ) < |v i| * |v j| := mul_pos hvi hvj
      refine ⟨i, j, hji.symm, le_of_mul_le_mul_right ?_ hvij⟩
      calc |A i i| * |A j j| * (|v i| * |v j|)
          = (|A i i| * |v i|) * (|A j j| * |v j|) := by ring
        _ ≤ ((∑ u ∈ Finset.univ.erase i, |A i u|) * |v j|) *
              ((∑ u ∈ Finset.univ.erase j, |A j u|) * |v i|) := hprod
        _ = (∑ u ∈ Finset.univ.erase i, |A i u|) *
              (∑ u ∈ Finset.univ.erase j, |A j u|) * (|v i| * |v j|) := by ring

/-- 7. Theorem: if `n ≥ 2` and an `n × n` matrix has determinant `0`, then there are
distinct `j`, `k` with
`|[A]_{j,j}| |[A]_{k,k}| ≤ (∑_{p ≠ j} |[A]_{j,p}|) (∑_{q ≠ k} |[A]_{k,q}|)`. -/
theorem exists_pair_diag_abs_le_row_sums_of_det_eq_zero (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det = 0) :
    ∃ j k : Fin n, j ≠ k ∧
      |A j j| * |A k k| ≤
        (∑ p ∈ Finset.univ.erase j, |A j p|) *
          (∑ q ∈ Finset.univ.erase k, |A k q|) := by
  exact exists_pair_diag_abs_le_row_sums_aux n hn A hdet

/-- 8. Example: the `3 × 3` matrix with rows `(1,1,1)`, `(1,1,1)`, `(1,1,9)` has
determinant `0`, yet for any three distinct `j`, `k`, `ℓ` the product
`|[A]_{j,j}| |[A]_{k,k}| |[A]_{ℓ,ℓ}|` exceeds the product of the corresponding row
sums; so there is no triple-index analogue of (7). -/
theorem example_three_by_three_no_triple :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, 1, 1; 1, 1, 9]
    A.det = 0 ∧
      ∀ j k l : Fin 3, j ≠ k → j ≠ l → k ≠ l →
        (∑ p ∈ Finset.univ.erase j, |A j p|) *
            (∑ q ∈ Finset.univ.erase k, |A k q|) *
            (∑ r ∈ Finset.univ.erase l, |A l r|) <
          |A j j| * |A k k| * |A l l| := by
  constructor
  · rw [Matrix.det_fin_three]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · intro j k l hjk hjl hkl
    fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp_all [Finset.sum_erase_eq_sub, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      norm_num

/-- 9. Theorem: if an `n × n` matrix has determinant `0`, then for some `i`,
`|[A]_{i,i}| ≤ ∑_{u ≠ i} |[A]_{u,i}|` (the column version of (5)). -/
theorem exists_diag_abs_le_col_sum_of_det_eq_zero (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det = 0) :
    ∃ i : Fin n, |A i i| ≤ ∑ u ∈ Finset.univ.erase i, |A u i| := by
  have hdet' : A.transpose.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨i, hi⟩ := exists_row_dominated_of_det_eq_zero n A.transpose hdet'
  exact ⟨i, by simpa [Matrix.transpose_apply] using hi⟩

/-- 10. Theorem: if `n ≥ 2` and an `n × n` matrix has determinant `0`, then there are
distinct `j`, `k` with
`|[A]_{j,j}| |[A]_{k,k}| ≤ (∑_{p ≠ j} |[A]_{p,j}|) (∑_{q ≠ k} |[A]_{q,k}|)`
(the column version of (7)). -/
theorem exists_pair_diag_abs_le_col_sums_of_det_eq_zero (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det = 0) :
    ∃ j k : Fin n, j ≠ k ∧
      |A j j| * |A k k| ≤
        (∑ p ∈ Finset.univ.erase j, |A p j|) *
          (∑ q ∈ Finset.univ.erase k, |A q k|) := by
  have hdet' : A.transpose.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨j, k, hjk, hjk'⟩ := exists_pair_diag_abs_le_row_sums_aux n hn A.transpose hdet'
  exact ⟨j, k, hjk, by simpa [Matrix.transpose_apply] using hjk'⟩

/-! ## Tests for a nonzero determinant -/

/-- 11. Theorem: if for every `i`, `|[A]_{i,i}| > ∑_{u ≠ i} |[A]_{i,u}|`, then
`det A ≠ 0` (Levy–Desplanques, row version). -/
theorem det_ne_zero_of_diag_gt_row_sums (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i : Fin n, (∑ u ∈ Finset.univ.erase i, |A i u|) < |A i i|) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨i, hi⟩ := exists_row_dominated_of_det_eq_zero n A hdet
  linarith [h i]

/-- 12. Theorem: if `n ≥ 2` and for all distinct `j`, `k`,
`|[A]_{j,j}| |[A]_{k,k}| > (∑_{p ≠ j} |[A]_{j,p}|) (∑_{q ≠ k} |[A]_{k,q}|)`, then
`det A ≠ 0`. -/
theorem det_ne_zero_of_pair_diag_gt_row_sums (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ j k : Fin n, j ≠ k →
      (∑ p ∈ Finset.univ.erase j, |A j p|) *
          (∑ q ∈ Finset.univ.erase k, |A k q|) <
        |A j j| * |A k k|) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨j, k, hjk, hle⟩ :=
    exists_pair_diag_abs_le_row_sums_of_det_eq_zero n hn A hdet
  exact absurd hle (not_le.mpr (h j k hjk))

/-- 13. Theorem: if for every `i`, `|[A]_{i,i}| > ∑_{u ≠ i} |[A]_{u,i}|`, then
`det A ≠ 0` (column version of (11)). -/
theorem det_ne_zero_of_diag_gt_col_sums (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i : Fin n, (∑ u ∈ Finset.univ.erase i, |A u i|) < |A i i|) :
    A.det ≠ 0 := by
  intro hdet
  have hdet' : A.transpose.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨i, hi⟩ := exists_row_dominated_of_det_eq_zero n A.transpose hdet'
  have hi' : |A i i| ≤ ∑ u ∈ Finset.univ.erase i, |A u i| := by
    simpa [Matrix.transpose_apply] using hi
  linarith [h i]

/-- 14. Theorem: if `n ≥ 2` and for all distinct `j`, `k`,
`|[A]_{j,j}| |[A]_{k,k}| > (∑_{p ≠ j} |[A]_{p,j}|) (∑_{q ≠ k} |[A]_{q,k}|)`, then
`det A ≠ 0` (column version of (12)). -/
theorem det_ne_zero_of_pair_diag_gt_col_sums (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ j k : Fin n, j ≠ k →
      (∑ p ∈ Finset.univ.erase j, |A p j|) *
          (∑ q ∈ Finset.univ.erase k, |A q k|) <
        |A j j| * |A k k|) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨j, k, hjk, hle⟩ :=
    exists_pair_diag_abs_le_col_sums_of_det_eq_zero n hn A hdet
  exact absurd hle (not_le.mpr (h j k hjk))

/-- 15. Example: `A = [[9,6,2],[3,8,4],[5,1,7]]` satisfies the row criterion of (11),
so `det A ≠ 0` (indeed `det A = 388`). -/
theorem example_388 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![9, 6, 2; 3, 8, 4; 5, 1, 7]
    (∀ i : Fin 3, (∑ u ∈ Finset.univ.erase i, |A i u|) < |A i i|) ∧
      A.det = 388 := by
  constructor
  · intro i
    fin_cases i <;>
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three] <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
  · rw [Matrix.det_fin_three]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]

/-- 16. Example: for `A = [[20,11,1],[4,15,1],[13,15,3]]` none of the first four tests
applies directly; with `B = diag(1,2,1)` and `C = diag(1,1,10)` the product
`B A C = [[20,11,10],[8,30,20],[13,15,30]]` satisfies the pairwise row criterion of
(12), whence `det A ≠ 0` (indeed `det A = 476`). -/
theorem example_476 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![20, 11, 1; 4, 15, 1; 13, 15, 3]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 0; 0, 0, 1]
    let C : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 10]
    B * A * C = !![20, 11, 10; 8, 30, 20; 13, 15, 30] ∧
      (∀ j k : Fin 3, j ≠ k →
        (∑ p ∈ Finset.univ.erase j, |(B * A * C) j p|) *
            (∑ q ∈ Finset.univ.erase k, |(B * A * C) k q|) <
          |(B * A * C) j j| * |(B * A * C) k k|) ∧
      A.det = 476 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> norm_num
  · intro j k hjk
    fin_cases j <;> fin_cases k <;>
      simp_all [Finset.sum_erase_eq_sub, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      norm_num
  · rw [Matrix.det_fin_three]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
private theorem sum_indicator_le (n c : ℕ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ k, C k k = ((k : ℝ) + 1) / ((k : ℝ) + 2)) :
    (∑ u : Fin n, (if (u : ℕ) = c then C u u else 0)) ≤ ((c : ℝ) + 1) / ((c : ℝ) + 2) := by
  have hD : (0:ℝ) ≤ ((c : ℝ) + 1) / ((c : ℝ) + 2) := by positivity
  by_cases hc : c < n
  · have hsum : (∑ u : Fin n, (if (u : ℕ) = c then C u u else 0))
        = C ⟨c, hc⟩ ⟨c, hc⟩ := by
      rw [Finset.sum_eq_single ⟨c, hc⟩]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro hcon
        exact hb (Fin.ext hcon)
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum, hC ⟨c, hc⟩]
  · push_neg at hc
    have hzero : ∀ u : Fin n, (u:ℕ) ≠ c := fun u hu => absurd hu (by have := u.isLt; omega)
    rw [Finset.sum_eq_zero (fun u _ => by rw [if_neg (hzero u)])]
    exact hD

private theorem tri_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (hdiag : ∀ i : Fin n, A i i = 2)
    (hoff : ∀ i j : Fin n, j ≠ i →
      ((j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1) → |A i j| = 1)
    (hzero : ∀ i j : Fin n, j ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → (i : ℕ) ≠ (j : ℕ) + 1 →
      A i j = 0)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ k, C k k = ((k : ℝ) + 1) / ((k : ℝ) + 2)) :
    (∑ u ∈ Finset.univ.erase i, |(A * Matrix.diagonal (fun k : Fin n => C k k)) i u|)
      < (A * Matrix.diagonal (fun k : Fin n => C k k)) i i := by
  have hCpos : ∀ k, 0 < C k k := fun k => by rw [hC k]; positivity
  have hoff' : ∀ u, u ≠ i → |(A * Matrix.diagonal (fun k : Fin n => C k k)) i u| = |A i u| * C u u := by
    intro u hu
    rw [Matrix.mul_diagonal, abs_mul, abs_of_pos (hCpos u)]
  have hdiag' : (A * Matrix.diagonal (fun k : Fin n => C k k)) i i = 2 * C i i := by
    rw [Matrix.mul_diagonal, hdiag i]
  rw [hdiag', Finset.sum_congr rfl (fun u hu => hoff' u (Finset.mem_erase.mp hu).1)]
  have hterm : ∀ u ∈ Finset.univ.erase i,
      |A i u| * C u u ≤ (if (u : ℕ) = (i : ℕ) + 1 then C u u else 0)
        + (if (i : ℕ) = (u : ℕ) + 1 then C u u else 0) := by
    intro u hu
    have hui : u ≠ i := (Finset.mem_erase.mp hu).1
    by_cases h1 : (u : ℕ) = (i : ℕ) + 1
    · rw [if_pos h1, if_neg (by omega)]
      have : |A i u| = 1 := hoff i u hui (Or.inl h1)
      rw [this]; ring_nf; exact le_rfl
    · by_cases h2 : (i : ℕ) = (u : ℕ) + 1
      · rw [if_neg h1, if_pos h2]
        have : |A i u| = 1 := hoff i u hui (Or.inr h2)
        rw [this]; ring_nf; exact le_rfl
      · rw [if_neg h1, if_neg h2]
        have : A i u = 0 := hzero i u hui h1 h2
        simp [this]
  have hsum : (∑ u ∈ Finset.univ.erase i, |(A * Matrix.diagonal (fun k : Fin n => C k k)) i u|)
      ≤ (∑ u : Fin n, (if (u : ℕ) = (i : ℕ) + 1 then C u u else 0))
        + (∑ u : Fin n, (if (i : ℕ) = (u : ℕ) + 1 then C u u else 0)) := by
    rw [Finset.sum_congr rfl (fun u hu => hoff' u (Finset.mem_erase.mp hu).1)]
    calc (∑ u ∈ Finset.univ.erase i, |A i u| * C u u)
        ≤ ∑ u ∈ Finset.univ.erase i, ((if (u : ℕ) = (i : ℕ) + 1 then C u u else 0)
            + (if (i : ℕ) = (u : ℕ) + 1 then C u u else 0)) := Finset.sum_le_sum hterm
      _ = (∑ u ∈ Finset.univ.erase i, (if (u : ℕ) = (i : ℕ) + 1 then C u u else 0))
            + ∑ u ∈ Finset.univ.erase i, (if (i : ℕ) = (u : ℕ) + 1 then C u u else 0) :=
          Finset.sum_add_distrib
      _ ≤ (∑ u : Fin n, (if (u : ℕ) = (i : ℕ) + 1 then C u u else 0))
            + ∑ u : Fin n, (if (i : ℕ) = (u : ℕ) + 1 then C u u else 0) := by
          refine add_le_add ?_ ?_
          · exact Finset.sum_le_univ_sum_of_nonneg (fun u => by
              split_ifs with h
              · exact le_of_lt (hCpos u)
              · exact le_rfl)
          · exact Finset.sum_le_univ_sum_of_nonneg (fun u => by
              split_ifs with h
              · exact le_of_lt (hCpos u)
              · exact le_rfl)
  have hb1 : (∑ u : Fin n, (if (u : ℕ) = (i : ℕ) + 1 then C u u else 0))
      ≤ ((i : ℝ) + 2) / ((i : ℝ) + 3) := by
    have := sum_indicator_le n ((i:ℕ)+1) C hC
    -- cast (i+1 : ℕ) to ℝ
    have hc : (((i:ℕ)+1 : ℕ) : ℝ) = (i:ℝ) + 1 := by push_cast; ring
    rw [hc] at this
    convert this using 2 <;> ring
  have hb2 : (∑ u : Fin n, (if (i : ℕ) = (u : ℕ) + 1 then C u u else 0))
      ≤ ((i : ℝ)) / ((i : ℝ) + 1) := by
    by_cases hi : 0 < (i : ℕ)
    · -- the sum equals C ⟨i-1⟩
      have hsub : ∀ u : Fin n, (i : ℕ) = (u : ℕ) + 1 → u = ⟨(i:ℕ)-1, by omega⟩ := by
        intro u hu
        apply Fin.ext
        simp only
        omega
      rw [Finset.sum_eq_single ⟨(i:ℕ)-1, by omega⟩]
      · rw [if_pos (by simp; omega), hC]
        have hv : (((⟨(i:ℕ)-1, by omega⟩ : Fin n) : ℕ) : ℝ) = (i:ℝ) - 1 := by
          show (((i:ℕ)-1 : ℕ) : ℝ) = (i:ℝ) - 1
          rw [Nat.cast_sub hi]
          norm_num
        rw [hv]
        ring_nf
        exact le_rfl
      · intro b _ hb
        rw [if_neg]
        intro hcon
        exact hb (hsub b hcon)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · -- i = 0, no u
      push_neg at hi
      have hi0 : (i:ℕ) = 0 := Nat.eq_zero_of_le_zero hi
      have hzero' : ∀ u : Fin n, (i : ℕ) ≠ (u : ℕ) + 1 := by
        intro u hu; rw [hi0] at hu; omega
      rw [Finset.sum_eq_zero (fun u _ => by rw [if_neg (hzero' u)])]
      rw [hi0]
      norm_num
  have h0 : (0:ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have h1 : (0:ℝ) < (i : ℝ) + 1 := by linarith
  have h2 : (0:ℝ) < (i : ℝ) + 2 := by linarith
  have h3 : (0:ℝ) < (i : ℝ) + 3 := by linarith
  have hgoal : ((i : ℝ) + 2) / ((i : ℝ) + 3) + ((i : ℝ)) / ((i : ℝ) + 1)
      < 2 * (((i:ℝ)+1)/((i:ℝ)+2)) := by
    rw [div_add_div _ _ (by linarith) (by linarith)]
    rw [show 2 * (((i:ℝ)+1)/((i:ℝ)+2)) = (2 * ((i:ℝ)+1)) / ((i:ℝ)+2) by ring]
    rw [div_lt_div_iff₀ (mul_pos h3 h1) h2]
    have : (0:ℝ) ≤ (i:ℝ) * (i:ℝ) := mul_self_nonneg _
    nlinarith [this, h0]
  have h2c : C i i = ((i:ℝ)+1)/((i:ℝ)+2) := hC i
  have hsum' : (∑ u ∈ Finset.univ.erase i, |A i u| * C u u) ≤
      (∑ u : Fin n, if (u : ℕ) = (i : ℕ) + 1 then C u u else 0)
        + ∑ u : Fin n, if (i : ℕ) = (u : ℕ) + 1 then C u u else 0 := by
    rw [Finset.sum_congr rfl (fun u hu => hoff' u (Finset.mem_erase.mp hu).1)] at hsum
    exact hsum
  have hmain : (∑ u ∈ Finset.univ.erase i, |A i u| * C u u)
      < 2 * C i i := by
    rw [h2c]
    linarith [hsum', hb1, hb2, hgoal]
  exact hmain

/-- 17. Example: let `n ≥ 2` and let `A` have diagonal entries `2`, off-diagonal entries
`±1` next to the diagonal and `0` elsewhere. Choosing the diagonal matrix `C` with
`c_k = k/(k+1) > 0` makes `A C` satisfy the row criterion of (11), so `det A ≠ 0`. -/
theorem example_tridiagonal (n : ℕ) (_hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i : Fin n, A i i = 2)
    (hoff : ∀ i j : Fin n, j ≠ i →
      ((j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1) → |A i j| = 1)
    (hzero : ∀ i j : Fin n, j ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → (i : ℕ) ≠ (j : ℕ) + 1 →
      A i j = 0) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      (∀ i : Fin n, C i i = ((i : ℝ) + 1) / ((i : ℝ) + 2)) ∧
      (∀ i j : Fin n, j ≠ i → C i j = 0) ∧
      (∀ i : Fin n, (∑ u ∈ Finset.univ.erase i, |(A * C) i u|) < |(A * C) i i|) ∧
      A.det ≠ 0 := by
  classical
  set C : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun k => ((k : ℝ) + 1) / ((k : ℝ) + 2))
    with hCdef
  have hC : ∀ k, C k k = ((k : ℝ) + 1) / ((k : ℝ) + 2) := fun k => Matrix.diagonal_apply_eq _ k
  have hCoff : ∀ i j, j ≠ i → C i j = 0 := fun i j hij =>
    Matrix.diagonal_apply_ne _ hij.symm
  have hsumEq : ∀ i, (∑ u ∈ Finset.univ.erase i, |(A * C) i u|)
      = ∑ u ∈ Finset.univ.erase i, |(A * Matrix.diagonal (fun k => C k k)) i u| := by
    intro i
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, hC u]
  have hAA : ∀ i, (A * C) i i = 2 * C i i := by
    intro i
    rw [Matrix.mul_diagonal, hC i, hdiag i]
  have htri : ∀ i, (∑ u ∈ Finset.univ.erase i, |(A * Matrix.diagonal (fun k => C k k)) i u|)
      < 2 * C i i := by
    intro i
    have h1 := tri_bound n A i hdiag hoff hzero C hC
    have hdv : (A * Matrix.diagonal (fun k => C k k)) i i = 2 * C i i := by
      rw [Matrix.mul_diagonal, hC i, hdiag i]
    rwa [hdv] at h1
  refine ⟨C, hC, hCoff, fun i => ?_, ?_⟩
  · have hpos : (0:ℝ) < C i i := by rw [hC]; positivity
    rw [hsumEq, hAA, abs_of_pos (by positivity)]
    exact htri i
  · intro hdet
    have h3 : ∀ i : Fin n, (∑ u ∈ Finset.univ.erase i, |(A * C) i u|) < |(A * C) i i| := by
      intro i
      have hpos : (0:ℝ) < C i i := by rw [hC]; positivity
      rw [hsumEq, hAA, abs_of_pos (by positivity)]
      exact htri i
    have hdetC : C.det ≠ 0 := by
      have hCd : C = Matrix.diagonal (fun k : Fin n => ((k : ℝ) + 1) / ((k : ℝ) + 2)) := hCdef
      rw [hCd, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by positivity
    have hne : (A * C).det ≠ 0 := det_ne_zero_of_diag_gt_row_sums n (A * C) h3
    rw [Matrix.det_mul] at hne
    exact hne (by rw [hdet, zero_mul])

/-! ## Tests for a positive determinant of a real matrix -/

/-- 18. Theorem: if `b > 0` and `m t + b ≠ 0` for every `t ∈ (0,1]`, then `m + b > 0`. -/
theorem linear_pos_of_pos_on_interval (m b : ℝ) (hb : 0 < b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → m * t + b ≠ 0) :
    0 < m + b := by
  by_contra hcon
  have hle : m + b ≤ 0 := le_of_not_gt hcon
  have hlt : m + b < 0 → False := by
    intro hlt
    have hm : m < 0 := by linarith
    have htpos : 0 < b / -m := div_pos hb (by linarith)
    have ht1 : b / -m ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have ht : m * (b / -m) + b = 0 := by
      rw [show m * (b / -m) = -(b / -m * -m) by ring]
      rw [div_mul_cancel₀ b (by linarith : (-m) ≠ 0)]
      ring
    exact absurd ht (h _ htpos ht1)
  rcases lt_or_eq_of_le hle with h' | h'
  · exact hlt h'
  · exact (h 1 zero_lt_one le_rfl) (by simpa using h')

/-- Homotopy from `A` to its diagonal: scaling all off-diagonal entries by `1 - t`. -/
private def homotopy (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then A i i else (1 - t) * A i j

private theorem homotopy_zero (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : homotopy n A 0 = A := by
  ext i j
  by_cases h : i = j <;> simp [homotopy, h]

private theorem homotopy_one (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    homotopy n A 1 = Matrix.diagonal (fun i => A i i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [homotopy]
  · simp [homotopy, h]

private theorem continuous_homotopy (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun t : ℝ => homotopy n A t) := by
  refine continuous_matrix fun i j => ?_
  by_cases h : i = j
  · simp only [homotopy, if_pos h]; exact continuous_const
  · simp only [homotopy, if_neg h]
    exact (continuous_const.sub continuous_id).mul continuous_const

/-- If every `t ∈ [0,1]` gives a matrix with nonzero determinant, and the determinant at
`1` is positive, then the determinant at `0` is positive. -/
private theorem det_pos_of_forall_ne_zero (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hne : ∀ t ∈ Set.Icc (0:ℝ) 1, (homotopy n A t).det ≠ 0)
    (h1 : 0 < (homotopy n A 1).det) : 0 < A.det := by
  have hcont : ContinuousOn (fun t : ℝ => (homotopy n A t).det) (Set.Icc 0 1) :=
    (continuous_homotopy n A).matrix_det.continuousOn
  by_contra hcon
  push_neg at hcon
  have h0 : (homotopy n A 0).det = A.det := by rw [homotopy_zero]
  have hmem : (0:ℝ) ∈ Set.Icc (homotopy n A 0).det (homotopy n A 1).det := by
    rw [h0]
    exact ⟨hcon, le_of_lt h1⟩
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one hcont hmem
  exact hne t ht htz

/-- If all diagonal entries are positive and the determinant at `1` (the diagonal matrix)
is positive, then `det A > 0`. -/
private theorem det_pos_of_homotopy (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i : Fin n, 0 < A i i)
    (hne : ∀ t ∈ Set.Icc (0:ℝ) 1, (homotopy n A t).det ≠ 0) : 0 < A.det := by
  refine det_pos_of_forall_ne_zero n A hne ?_
  rw [homotopy_one, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => hdiag i

/-- 19. Theorem: if `A` is a real `n × n` matrix with `[A]_{i,i} > ∑_{u ≠ i} |[A]_{i,u}|`
for every `i`, then `det A > 0`. -/
theorem det_pos_of_diag_gt_row_sums (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i : Fin n, (∑ u ∈ Finset.univ.erase i, |A i u|) < A i i) :
    0 < A.det := by
  have hdiag : ∀ i : Fin n, 0 < A i i := fun i =>
    lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => abs_nonneg _) (h i)
  refine det_pos_of_homotopy n A hdiag fun t ht => ?_
  refine det_ne_zero_of_diag_gt_row_sums n (homotopy n A t) fun i => ?_
  have hdiag' : homotopy n A t i i = A i i := by simp [homotopy]
  have hoff : ∀ u, u ≠ i → |homotopy n A t i u| = (1 - t) * |A i u| := by
    intro u hu
    have hui : ¬ (i = u) := fun h' => hu h'.symm
    simp only [homotopy, if_neg hui, abs_mul]
    have ht2 : t ≤ 1 := ht.2
    have ht0 : 0 ≤ t := ht.1
    have : 0 ≤ 1 - t := by linarith
    rw [abs_of_nonneg this]
  rw [hdiag', Finset.sum_congr rfl (fun u hu => hoff u (Finset.mem_erase.mp hu).1)]
  have hle : (∑ u ∈ Finset.univ.erase i, (1 - t) * |A i u|)
      ≤ ∑ u ∈ Finset.univ.erase i, |A i u| := by
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
    have ht2 : t ≤ 1 := ht.2
    have ht0 : 0 ≤ t := ht.1
    linarith
  have hi' := h i
  have hd : |A i i| = A i i := abs_of_pos (hdiag i)
  rw [hd]
  linarith

/-- 20. Theorem: if `A` is a real `n × n` matrix with `[A]_{i,i} > ∑_{u ≠ i} |[A]_{u,i}|`
for every `i`, then `det A > 0` (column version of (19)). -/
theorem det_pos_of_diag_gt_col_sums (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i : Fin n, (∑ u ∈ Finset.univ.erase i, |A u i|) < A i i) :
    0 < A.det := by
  have hdiag : ∀ i : Fin n, 0 < A i i := fun i =>
    lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => abs_nonneg _) (h i)
  refine det_pos_of_homotopy n A hdiag fun t ht => ?_
  refine det_ne_zero_of_diag_gt_col_sums n (homotopy n A t) fun i => ?_
  have hdiag' : homotopy n A t i i = A i i := by simp [homotopy]
  have hoff : ∀ u, u ≠ i → |homotopy n A t u i| = (1 - t) * |A u i| := by
    intro u hu
    have hui : ¬ (u = i) := hu
    simp only [homotopy, if_neg hui, abs_mul]
    have ht2 : t ≤ 1 := ht.2
    have ht0 : 0 ≤ t := ht.1
    have : 0 ≤ 1 - t := by linarith
    rw [abs_of_nonneg this]
  rw [hdiag', Finset.sum_congr rfl (fun u hu => hoff u (Finset.mem_erase.mp hu).1)]
  have hle : (∑ u ∈ Finset.univ.erase i, (1 - t) * |A u i|)
      ≤ ∑ u ∈ Finset.univ.erase i, |A u i| := by
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
    have ht2 : t ≤ 1 := ht.2
    have ht0 : 0 ≤ t := ht.1
    linarith
  have hi' := h i
  have hd : |A i i| = A i i := abs_of_pos (hdiag i)
  rw [hd]
  linarith

/-- 21. Example: the `3 × 3` matrix `[[9,6,2],[3,8,4],[5,1,7]]`, viewed as a real matrix,
satisfies the strict row inequalities, so `det A > 0` (indeed `det A = 388`). -/
theorem example_388_pos :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![9, 6, 2; 3, 8, 4; 5, 1, 7]
    (∀ i : Fin 3, (∑ u ∈ Finset.univ.erase i, |A i u|) < A i i) ∧
      A.det = 388 := by
  constructor
  · intro i
    fin_cases i <;>
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three] <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
  · rw [Matrix.det_fin_three]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]

/-- 22. Example: for the tridiagonal real matrix of (17) the tests do not apply
directly, but with the diagonal matrix `C`, `c_k = k/(k+1)`, one has `det C > 0` and
`A C` satisfies the row criterion, whence `det A > 0`. -/
theorem example_tridiagonal_pos (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i : Fin n, A i i = 2)
    (hoff : ∀ i j : Fin n, j ≠ i →
      ((j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1) → |A i j| = 1)
    (hzero : ∀ i j : Fin n, j ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → (i : ℕ) ≠ (j : ℕ) + 1 →
      A i j = 0) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      0 < C.det ∧
      (∀ i : Fin n, C i i = ((i : ℝ) + 1) / ((i : ℝ) + 2)) ∧
      (∀ i j : Fin n, j ≠ i → C i j = 0) ∧
      (∀ i : Fin n, (∑ u ∈ Finset.univ.erase i, |(A * C) i u|) < (A * C) i i) ∧
      0 < A.det := by
  classical
  set C : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun k => ((k : ℝ) + 1) / ((k : ℝ) + 2))
    with hCdef
  have hC : ∀ k, C k k = ((k : ℝ) + 1) / ((k : ℝ) + 2) := fun k => Matrix.diagonal_apply_eq _ k
  have hCoff : ∀ i j, j ≠ i → C i j = 0 := fun i j hij =>
    Matrix.diagonal_apply_ne _ hij.symm
  have hAA : ∀ i, (A * C) i i = 2 * C i i := by
    intro i
    rw [Matrix.mul_diagonal, hC i, hdiag i]
  have hsumEq : ∀ i, (∑ u ∈ Finset.univ.erase i, |(A * C) i u|)
      = ∑ u ∈ Finset.univ.erase i, |(A * Matrix.diagonal (fun k => C k k)) i u| := by
    intro i
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, hC u]
  have htri : ∀ i, (∑ u ∈ Finset.univ.erase i, |(A * Matrix.diagonal (fun k => C k k)) i u|)
      < 2 * C i i := by
    intro i
    have h1 := tri_bound n A i hdiag hoff hzero C hC
    have hdv : (A * Matrix.diagonal (fun k => C k k)) i i = 2 * C i i := by
      rw [Matrix.mul_diagonal, hC i, hdiag i]
    rwa [hdv] at h1
  have hposC : 0 < C.det := by
    rw [hCdef, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => by positivity
  have hposAC : 0 < (A * C).det := by
    refine det_pos_of_homotopy n (A * C) (fun i => ?_) fun t ht => ?_
    · have hCi := hC i
      rw [hAA i]
      exact mul_pos (by norm_num) (by rw [hCi]; positivity)
    · refine det_ne_zero_of_pair_diag_gt_row_sums n hn (homotopy n (A * C) t) fun j k hjk => ?_
      have hdiag' : ∀ i : Fin n, homotopy n (A * C) t i i = (A * C) i i := fun i => by
        simp [homotopy]
      have hofft : ∀ i u, u ≠ i → |homotopy n (A * C) t i u| = (1 - t) * |(A * C) i u| := by
        intro i u hu
        have hui : ¬ (i = u) := fun h' => hu h'.symm
        simp only [homotopy, if_neg hui, abs_mul]
        have ht2 : t ≤ 1 := ht.2
        have ht0 : 0 ≤ t := ht.1
        have : 0 ≤ 1 - t := by linarith
        rw [abs_of_nonneg this]
      have e1 : (∑ p ∈ Finset.univ.erase j, |homotopy n (A * C) t j p|)
          = (1 - t) * ∑ p ∈ Finset.univ.erase j, |(A * C) j p| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => hofft j p (Finset.mem_erase.mp hp).1
      have e2 : (∑ q ∈ Finset.univ.erase k, |homotopy n (A * C) t k q|)
          = (1 - t) * ∑ q ∈ Finset.univ.erase k, |(A * C) k q| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q hq => hofft k q (Finset.mem_erase.mp hq).1
      rw [e1, e2, hdiag' j, hdiag' k]
      have hnj : 0 ≤ ∑ p ∈ Finset.univ.erase j, |(A * C) j p| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hnk : 0 ≤ ∑ q ∈ Finset.univ.erase k, |(A * C) k q| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hprod : (1 - t) * (1 - t) * ((∑ p ∈ Finset.univ.erase j, |(A * C) j p|) *
          (∑ q ∈ Finset.univ.erase k, |(A * C) k q|))
          ≤ (∑ p ∈ Finset.univ.erase j, |(A * C) j p|) *
            (∑ q ∈ Finset.univ.erase k, |(A * C) k q|) := by
        calc (1 - t) * (1 - t) * ((∑ p ∈ Finset.univ.erase j, |(A * C) j p|) *
              (∑ q ∈ Finset.univ.erase k, |(A * C) k q|))
            = ((1 - t) * (1 - t)) * ((∑ p ∈ Finset.univ.erase j, |(A * C) j p|) *
              (∑ q ∈ Finset.univ.erase k, |(A * C) k q|)) := by ring
          _ ≤ 1 * ((∑ p ∈ Finset.univ.erase j, |(A * C) j p|) *
              (∑ q ∈ Finset.univ.erase k, |(A * C) k q|)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hnj hnk)
              have ht2 : t ≤ 1 := ht.2
              have ht0 : 0 ≤ t := ht.1
              nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht2), mul_self_nonneg (1 - t)]
          _ = _ := one_mul _
      have hpair : (∑ p ∈ Finset.univ.erase j, |(A * C) j p|) *
          (∑ q ∈ Finset.univ.erase k, |(A * C) k q|) < (A * C) j j * (A * C) k k := by
        have h3' : ∀ i, (∑ u ∈ Finset.univ.erase i, |(A * C) i u|) < (A * C) i i := by
          intro i
          have hpos : (0:ℝ) < C i i := by rw [hC]; positivity
          have hApos : (0:ℝ) < (A * C) i i := by rw [hAA]; positivity
          have hcalc : (∑ u ∈ Finset.univ.erase i, |(A * C) i u|)
              < 2 * C i i := by
            calc (∑ u ∈ Finset.univ.erase i, |(A * C) i u|)
                = ∑ u ∈ Finset.univ.erase i, |(A * Matrix.diagonal (fun k => C k k)) i u| := hsumEq i
              _ < 2 * C i i := htri i
          have hAi : (A * C) i i = 2 * C i i := hAA i
          rw [hAi]
          exact hcalc
        have hsj : (∑ p ∈ Finset.univ.erase j, |(A * C) j p|) < (A * C) j j := h3' j
        have hsk : (∑ q ∈ Finset.univ.erase k, |(A * C) k q|) < (A * C) k k := h3' k
        exact mul_lt_mul'' hsj hsk (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hfac : (1 - t) * (1 - t) *
          ((∑ p ∈ Finset.univ.erase j, |(A * C) j p|) * (∑ q ∈ Finset.univ.erase k, |(A * C) k q|))
          = ((1 - t) * ∑ p ∈ Finset.univ.erase j, |(A * C) j p|) *
            ((1 - t) * ∑ q ∈ Finset.univ.erase k, |(A * C) k q|) := by ring
      rw [hfac] at hprod
      have hCj := hC j
      have hCk := hC k
      have hAj : (0:ℝ) < (A * C) j j := by
        rw [hAA]; exact mul_pos (by norm_num) (by rw [hCj]; positivity)
      have hAk : (0:ℝ) < (A * C) k k := by
        rw [hAA]; exact mul_pos (by norm_num) (by rw [hCk]; positivity)
      have habs : |(A * C) j j| * |(A * C) k k| = (A * C) j j * (A * C) k k := by
        rw [abs_of_pos hAj, abs_of_pos hAk]
      rw [habs]
      exact lt_of_le_of_lt hprod hpair
  have hposA : 0 < A.det := by
    have hdet : (A * C).det = A.det * C.det := Matrix.det_mul A C
    have := hposAC
    rw [hdet] at this
    rcases mul_pos_iff.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1
    · exact absurd h2 (not_lt.mpr (le_of_lt hposC))
  refine ⟨C, hposC, hC, hCoff, fun i => ?_, hposA⟩
  · have hpos : (0:ℝ) < C i i := by rw [hC]; positivity
    have hApos : (0:ℝ) < (A * C) i i := by rw [hAA]; positivity
    have hgoal : (∑ u ∈ Finset.univ.erase i, |(A * C) i u|) < (A * C) i i := by
      calc (∑ u ∈ Finset.univ.erase i, |(A * C) i u|)
          = ∑ u ∈ Finset.univ.erase i, |(A * Matrix.diagonal (fun k => C k k)) i u| := hsumEq i
        _ < 2 * C i i := htri i
        _ = (A * C) i i := (hAA i).symm
    exact hgoal

/-- 23. Theorem: if `A` is a real `n × n` matrix with `n ≥ 2`, all diagonal entries
positive, and for all distinct `j`, `k`
`[A]_{j,j} [A]_{k,k} > (∑_{p ≠ j} |[A]_{j,p}|) (∑_{q ≠ k} |[A]_{k,q}|)`, then
`det A > 0`. -/
theorem det_pos_of_pair_diag_gt_row_sums (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i : Fin n, 0 < A i i)
    (h : ∀ j k : Fin n, j ≠ k →
      (∑ p ∈ Finset.univ.erase j, |A j p|) *
          (∑ q ∈ Finset.univ.erase k, |A k q|) <
        A j j * A k k) :
    0 < A.det := by
  refine det_pos_of_homotopy n A hdiag fun t ht => ?_
  refine det_ne_zero_of_pair_diag_gt_row_sums n hn (homotopy n A t) fun j k hjk => ?_
  have hdiag' : ∀ i : Fin n, homotopy n A t i i = A i i := fun i => by simp [homotopy]
  have hoff : ∀ i u, u ≠ i → |homotopy n A t i u| = (1 - t) * |A i u| := by
    intro i u hu
    have hui : ¬ (i = u) := fun h' => hu h'.symm
    simp only [homotopy, if_neg hui, abs_mul]
    have ht2 : t ≤ 1 := ht.2
    have ht0 : 0 ≤ t := ht.1
    have : 0 ≤ 1 - t := by linarith
    rw [abs_of_nonneg this]
  have e1 : (∑ p ∈ Finset.univ.erase j, |homotopy n A t j p|)
      = (1 - t) * ∑ p ∈ Finset.univ.erase j, |A j p| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => hoff j p (Finset.mem_erase.mp hp).1
  have e2 : (∑ q ∈ Finset.univ.erase k, |homotopy n A t k q|)
      = (1 - t) * ∑ q ∈ Finset.univ.erase k, |A k q| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q hq => hoff k q (Finset.mem_erase.mp hq).1
  rw [e1, e2, hdiag' j, hdiag' k]
  have hnj : 0 ≤ ∑ p ∈ Finset.univ.erase j, |A j p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnk : 0 ≤ ∑ q ∈ Finset.univ.erase k, |A k q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprod : (1 - t) * (1 - t) * ((∑ p ∈ Finset.univ.erase j, |A j p|) *
      (∑ q ∈ Finset.univ.erase k, |A k q|))
      ≤ (∑ p ∈ Finset.univ.erase j, |A j p|) * (∑ q ∈ Finset.univ.erase k, |A k q|) := by
    calc (1 - t) * (1 - t) * ((∑ p ∈ Finset.univ.erase j, |A j p|) *
          (∑ q ∈ Finset.univ.erase k, |A k q|))
        = ((1 - t) * (1 - t)) * ((∑ p ∈ Finset.univ.erase j, |A j p|) *
          (∑ q ∈ Finset.univ.erase k, |A k q|)) := by ring
      _ ≤ 1 * ((∑ p ∈ Finset.univ.erase j, |A j p|) *
          (∑ q ∈ Finset.univ.erase k, |A k q|)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hnj hnk)
          have ht2 : t ≤ 1 := ht.2
          have ht0 : 0 ≤ t := ht.1
          nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht2), mul_self_nonneg (1 - t)]
      _ = _ := one_mul _
  have hpos : 0 < A j j * A k k := mul_pos (hdiag j) (hdiag k)
  have hlt := h j k hjk
  have hda : |A j j| = A j j := abs_of_pos (hdiag j)
  have hdb : |A k k| = A k k := abs_of_pos (hdiag k)
  rw [hda, hdb]
  nlinarith [hprod, hlt, hpos]

/-- 24. Theorem: as (23) but with column sums,
`[A]_{j,j} [A]_{k,k} > (∑_{p ≠ j} |[A]_{p,j}|) (∑_{q ≠ k} |[A]_{q,k}|)`, which gives
`det A > 0`. -/
theorem det_pos_of_pair_diag_gt_col_sums (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i : Fin n, 0 < A i i)
    (h : ∀ j k : Fin n, j ≠ k →
      (∑ p ∈ Finset.univ.erase j, |A p j|) *
          (∑ q ∈ Finset.univ.erase k, |A q k|) <
        A j j * A k k) :
    0 < A.det := by
  refine det_pos_of_homotopy n A hdiag fun t ht => ?_
  refine det_ne_zero_of_pair_diag_gt_col_sums n hn (homotopy n A t) fun j k hjk => ?_
  have hdiag' : ∀ i : Fin n, homotopy n A t i i = A i i := fun i => by simp [homotopy]
  have hoff : ∀ i u, u ≠ i → |homotopy n A t u i| = (1 - t) * |A u i| := by
    intro i u hu
    have hui : ¬ (u = i) := hu
    simp only [homotopy, if_neg hui, abs_mul]
    have ht2 : t ≤ 1 := ht.2
    have ht0 : 0 ≤ t := ht.1
    have : 0 ≤ 1 - t := by linarith
    rw [abs_of_nonneg this]
  have e1 : (∑ p ∈ Finset.univ.erase j, |homotopy n A t p j|)
      = (1 - t) * ∑ p ∈ Finset.univ.erase j, |A p j| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => hoff j p (Finset.mem_erase.mp hp).1
  have e2 : (∑ q ∈ Finset.univ.erase k, |homotopy n A t q k|)
      = (1 - t) * ∑ q ∈ Finset.univ.erase k, |A q k| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q hq => hoff k q (Finset.mem_erase.mp hq).1
  rw [e1, e2, hdiag' j, hdiag' k]
  have hnj : 0 ≤ ∑ p ∈ Finset.univ.erase j, |A p j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnk : 0 ≤ ∑ q ∈ Finset.univ.erase k, |A q k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hprod : (1 - t) * (1 - t) * ((∑ p ∈ Finset.univ.erase j, |A p j|) *
      (∑ q ∈ Finset.univ.erase k, |A q k|))
      ≤ (∑ p ∈ Finset.univ.erase j, |A p j|) * (∑ q ∈ Finset.univ.erase k, |A q k|) := by
    calc (1 - t) * (1 - t) * ((∑ p ∈ Finset.univ.erase j, |A p j|) *
          (∑ q ∈ Finset.univ.erase k, |A q k|))
        = ((1 - t) * (1 - t)) * ((∑ p ∈ Finset.univ.erase j, |A p j|) *
          (∑ q ∈ Finset.univ.erase k, |A q k|)) := by ring
      _ ≤ 1 * ((∑ p ∈ Finset.univ.erase j, |A p j|) *
          (∑ q ∈ Finset.univ.erase k, |A q k|)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hnj hnk)
          have ht2 : t ≤ 1 := ht.2
          have ht0 : 0 ≤ t := ht.1
          nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht2), mul_self_nonneg (1 - t)]
      _ = _ := one_mul _
  have hpos : 0 < A j j * A k k := mul_pos (hdiag j) (hdiag k)
  have hlt := h j k hjk
  have hda : |A j j| = A j j := abs_of_pos (hdiag j)
  have hdb : |A k k| = A k k := abs_of_pos (hdiag k)
  rw [hda, hdb]
  nlinarith [hprod, hlt, hpos]

/-- 25. Example: for `A = [[20,11,1],[4,15,1],[13,15,3]]` with `B = diag(1,2,1)` and
`C = diag(1,1,10)` (both of positive determinant), the product `B A C` has positive
diagonal entries and satisfies the pairwise row criterion, hence `det A > 0` (indeed
`det A = 476`). -/
theorem example_476_pos :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![20, 11, 1; 4, 15, 1; 13, 15, 3]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 0; 0, 0, 1]
    let C : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 10]
    0 < B.det ∧ 0 < C.det ∧
      (∀ i : Fin 3, 0 < (B * A * C) i i) ∧
      (∀ j k : Fin 3, j ≠ k →
        (∑ p ∈ Finset.univ.erase j, |(B * A * C) j p|) *
            (∑ q ∈ Finset.univ.erase k, |(B * A * C) k q|) <
          (B * A * C) j j * (B * A * C) k k) ∧
      0 < A.det ∧ A.det = 476 := by
  have hB : (!![1, 0, 0; 0, 2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 2 := by
    rw [Matrix.det_fin_three]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  have hC : (!![1, 0, 0; 0, 1, 0; 0, 0, 10] : Matrix (Fin 3) (Fin 3) ℝ).det = 10 := by
    rw [Matrix.det_fin_three]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  have hA : (!![20, 11, 1; 4, 15, 1; 13, 15, 3] : Matrix (Fin 3) (Fin 3) ℝ).det = 476 := by
    rw [Matrix.det_fin_three]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  refine ⟨by rw [hB]; norm_num, by rw [hC]; norm_num, ?_, ?_, by rw [hA]; norm_num, hA⟩
  · intro i
    fin_cases i <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · intro j k hjk
    fin_cases j <;> fin_cases k <;>
      simp_all [Finset.sum_erase_eq_sub, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> norm_num

end Det
