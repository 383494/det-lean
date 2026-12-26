import DetLean.Chapter.«006_LinearSystems2»
import DetLean.Afterstories.«041_PropertiesOfDeterminants»

/-!
# Linear systems, the general theory

Systems with a rectangular coefficient matrix: uniqueness criteria through
homogeneous solutions, the maximal size of a non-vanishing minor and its
monotonicity, the effect of a zero row, homogeneous systems with `r < n` and
`r = n`, uniqueness of solutions, the necessity of the consistency condition,
invariance of the determinant under adding a multiple of a column or row,
linear combinations of rows from a maximal minor, a `4 × 6` example, the
sufficiency of the condition, the qualitative theory, the parametric solution
form, the unified solution formula and the final summary.
-/

namespace Det

open Matrix

/-! ## Auxiliary notions -/

/-- `A` has an `r × r` submatrix with nonzero determinant, i.e. a non-vanishing
minor of size `r`. -/
def HasNonzeroMinor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (r : ℕ) : Prop :=
  ∃ rows : Fin r → Fin m, ∃ cols : Fin r → Fin n,
    Function.Injective rows ∧ Function.Injective cols ∧
      det r (submatrixSel r r A rows cols) ≠ 0

/-- The augmented matrix `[A, B]`: the column `B` appended to the right of
`A`. -/
def augmentedColumn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ) : Matrix (Fin m) (Fin (n + 1)) ℤ :=
  (Matrix.fromCols A B).submatrix id finSumFinEquiv.symm

/-- Insert a row of zeros at position `k` (0-based): the new row index `k` is zero
and rows after it shift down by one in 0-based positions. -/
def insertZeroRowAt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : Fin (m + 1)) :
    Matrix (Fin (m + 1)) (Fin n) ℤ :=
  fun i j =>
    if h : i = k then 0
    else A ⟨if (i : ℕ) < (k : ℕ) then (i : ℕ) else (i : ℕ) - 1, by
      have hi : (i : ℕ) < m + 1 := i.isLt
      have hk : (k : ℕ) < m + 1 := k.isLt
      split_ifs with hlt
      · omega
      · omega⟩ j

/-- The maximal size of a non-vanishing minor of `A`. -/
noncomputable def maxMinorSize {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  @Nat.findGreatest (fun r => HasNonzeroMinor A r) (Classical.decPred _) (min m n)

/-! ## 7.1 Uniqueness criteria for `m × n` systems -/

/-- 7.1 Theorem: for an `m × n` `A` and a solution `C` of `A C = B`:
(1) if `A X = 0` has only the zero solution, then `A X = B` has a unique
solution; (2) if a nonzero `D` satisfies `A D = 0`, the solution is not
unique. -/
theorem solution_uniqueness_criteria_general (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ) (C : Matrix (Fin n) (Fin 1) ℚ)
    (hC : A.map (fun x => (x : ℚ)) * C = B.map (fun x => (x : ℚ))) :
    ((∀ X : Matrix (Fin n) (Fin 1) ℚ, A.map (fun x => (x : ℚ)) * X = 0 → X = 0) →
      ∀ Y : Matrix (Fin n) (Fin 1) ℚ,
        A.map (fun x => (x : ℚ)) * Y = B.map (fun x => (x : ℚ)) → Y = C) ∧
    ((∃ D : Matrix (Fin n) (Fin 1) ℚ, D ≠ 0 ∧ A.map (fun x => (x : ℚ)) * D = 0) →
      ∃ Y : Matrix (Fin n) (Fin 1) ℚ,
        Y ≠ C ∧ A.map (fun x => (x : ℚ)) * Y = B.map (fun x => (x : ℚ))) := by
  constructor
  · intro hhom Y hY
    have h : A.map (fun x => (x : ℚ)) * (Y - C) = 0 := by
      rw [Matrix.mul_sub, hY, hC, sub_self]
    have := hhom (Y - C) h
    exact sub_eq_zero.mp this
  · rintro ⟨D, hD, hAD⟩
    refine ⟨C + D, ?_, ?_⟩
    · intro h
      apply hD
      simpa using h
    · rw [Matrix.mul_add, hAD, hC, add_zero]

/-! ## 7.2–7.3 The maximal size of a non-vanishing minor -/

/-- 7.2 Theorem: if `A` has no submatrix of size `r + 1` with nonzero
determinant, then neither has it any submatrix of size `s` with `s > r`. -/
theorem hasNonzeroMinor_mono (m n r : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (h : ¬ HasNonzeroMinor A (r + 1)) :
    ∀ s : ℕ, r < s → ¬ HasNonzeroMinor A s := by
  -- deleting one row and one column from a non-vanishing minor keeps it
  -- non-vanishing, by expansion along a row
  have step : ∀ (k : ℕ), HasNonzeroMinor A (k + 1) → HasNonzeroMinor A k := by
    intro k ⟨rows, cols, hri, hci, hdet⟩
    set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
      submatrixSel (k + 1) (k + 1) A rows cols with hM
    have hMdet : Matrix.det M = det (k + 1) M := (det_eq_mathlib (k + 1) M).symm
    rw [← hMdet, Matrix.det_succ_row M 0] at hdet
    obtain ⟨j, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
    simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, Int.reduceNeg, OfNat.ofNat_ne_zero,
      false_and, false_or] at hj
    obtain ⟨-, hminor⟩ := hj
    refine ⟨fun t => rows (Fin.succAbove 0 t), fun t => cols (Fin.succAbove j t),
      ?_, ?_, ?_⟩
    · intro a b hab
      exact Fin.succAbove_right_injective (hri hab)
    · intro a b hab
      exact Fin.succAbove_right_injective (hci hab)
    · have hsub : submatrixSel k k A (fun t => rows (Fin.succAbove 0 t))
          (fun t => cols (j.succAbove t)) =
          ((submatrixSel (k + 1) (k + 1) A rows cols).submatrix
            (Fin.succAbove 0) j.succAbove) := rfl
      have h1 : (M.submatrix (Fin.succAbove 0) j.succAbove).det ≠ 0 :=
        fun hzero => hminor (Or.inr hzero)
      have h2 : det k ((submatrixSel (k + 1) (k + 1) A rows cols).submatrix
            (Fin.succAbove 0) j.succAbove) =
          ((submatrixSel (k + 1) (k + 1) A rows cols).submatrix
            (Fin.succAbove 0) j.succAbove).det := det_eq_mathlib k _
      rw [hM] at h1
      rw [show submatrixSel k k A (fun t => rows (Fin.succAbove 0 t))
            (fun t => cols (j.succAbove t)) =
          (submatrixSel (k + 1) (k + 1) A rows cols).submatrix
            (Fin.succAbove 0) j.succAbove from hsub]
      rw [h2]
      exact h1
  intro s hrs hs
  -- descend from `s` to `r + 1`
  have key : ∀ t, r < t → HasNonzeroMinor A t → HasNonzeroMinor A (r + 1) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      intro hminor
      by_cases hle : t = r
      · rw [show t + 1 = r + 1 from by omega] at hminor
        exact hminor
      · exact ih (by omega) (step t hminor)
  exact h (key s hrs hs)


/-- 7.3 Theorem: there is a unique `r` such that `A` has a submatrix of size
`r` with nonzero determinant but none of size `r + 1`. -/
theorem exists_unique_max_minor_size (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃! r : ℕ, HasNonzeroMinor A r ∧ ¬ HasNonzeroMinor A (r + 1) := by
  classical
  -- the size of a nonzero minor is bounded by both dimensions
  have hb : ∀ r, HasNonzeroMinor A r → r ≤ min m n := by
    rintro r ⟨rows, cols, hri, hci, -⟩
    exact le_min (by simpa using Fintype.card_le_of_injective rows hri)
      (by simpa using Fintype.card_le_of_injective cols hci)
  -- the maximal size itself has a nonzero minor (the empty one for size `0`)
  have hP : HasNonzeroMinor A (maxMinorSize A) := by
    rcases Nat.eq_zero_or_pos (maxMinorSize A) with h0 | hpos
    · rw [h0]
      exact ⟨fun t => t.elim0, fun t => t.elim0, fun a => a.elim0, fun a => a.elim0,
        by simpa using one_ne_zero⟩
    · exact Nat.findGreatest_of_ne_zero (P := fun r => HasNonzeroMinor A r) rfl hpos.ne'
  -- no larger size has one
  have hmax : ∀ s, maxMinorSize A < s → ¬ HasNonzeroMinor A s := by
    intro s hlt
    by_cases hle : s ≤ min m n
    · exact Nat.findGreatest_is_greatest (P := fun r => HasNonzeroMinor A r) hlt hle
    · intro hs
      exact absurd (hb s hs) (by omega)
  refine ⟨maxMinorSize A, ⟨hP, hmax _ (by omega)⟩, ?_⟩
  intro r hr
  have h1 : r ≤ maxMinorSize A :=
    Nat.le_findGreatest (P := fun r => HasNonzeroMinor A r) (hb r hr.1) hr.1
  have h2 : maxMinorSize A ≤ r := by
    by_contra hlt
    push_neg at hlt
    exact hasNonzeroMinor_mono m n r A hr.2 (maxMinorSize A) hlt hP
  exact le_antisymm h1 h2


/-! ## Private helpers for the augmented matrix -/

private lemma finSumFinEquiv_symm_last' {n : ℕ} :
    finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
  ext
  simp [Fin.natAdd, Fin.last]

private lemma aug_colG_last (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin m) (Fin 1) ℤ) :
    ((augmentedColumn A B).map (fun x => (x : ℚ))).col (Fin.last n) = (B.map fun x => (x : ℚ)).col 0 := by
  funext i
  simp only [Matrix.col_apply, Matrix.map_apply, augmentedColumn, Matrix.submatrix_apply, id_eq]
  rw [show finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 from finSumFinEquiv_symm_last']
  rfl

private lemma aug_colG_left (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin m) (Fin 1) ℤ)
    (j : Fin n) :
    ((augmentedColumn A B).map (fun x => (x : ℚ))).col (Fin.castSucc j) = (A.map fun x => (x : ℚ)).col j := by
  funext i
  simp only [Matrix.col_apply, Matrix.map_apply, augmentedColumn, Matrix.submatrix_apply, id_eq]
  rw [show finSumFinEquiv.symm (Fin.castSucc j) = Sum.inl j from by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    ext
    simp [Fin.castAdd]]
  rfl

private def skip {m : ℕ} (k : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if (i : ℕ) < (k : ℕ) then Fin.castSucc i else Fin.succ i

private def insRow {m : ℕ} (k : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin m) ℤ :=
  fun i j => if skip k j = i then 1 else 0

private lemma finSumFinEquiv_symm_castAdd {n : ℕ} (j : Fin n) :
    finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right n 1) j) = Sum.inl j := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
  ext
  simp [Fin.castAdd, Fin.castLE]

private lemma finSumFinEquiv_symm_last {n : ℕ} :
    finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
  ext
  simp [Fin.natAdd, Fin.last]

private lemma augmentedColumn_castLE {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ) (i : Fin m) (j : Fin n) :
    augmentedColumn A B i (Fin.castLE (Nat.le_add_right n 1) j) = A i j := by
  unfold augmentedColumn
  simp only [Matrix.submatrix_apply, id, Matrix.fromCols, finSumFinEquiv_symm_castAdd]
  rfl

private lemma augmented_rank_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ) (C : Matrix (Fin n) (Fin 1) ℚ)
    (hC : A.map (fun x => (x : ℚ)) * C = B.map (fun x => (x : ℚ))) :
    ((augmentedColumn A B).map (fun x => (x : ℚ))).rank ≤ (A.map (fun x => (x : ℚ))).rank := by
  let A' : Matrix (Fin m) (Fin n) ℚ := A.map (fun x => (x : ℚ))
  let G' : Matrix (Fin m) (Fin (n + 1)) ℚ := (augmentedColumn A B).map (fun x => (x : ℚ))
  have hcolA : ∀ j : Fin n, G'.col (Fin.castLE (Nat.le_add_right n 1) j) = A'.col j := by
    intro j
    funext i
    simp [G', A', Matrix.col, augmentedColumn, Matrix.submatrix_apply, Matrix.fromCols,
      finSumFinEquiv_symm_castAdd]
  have hcolB : G'.col (Fin.last n) = ∑ j, C j 0 • A'.col j := by
    funext i
    have hB : B i 0 = (A' * C) i 0 := by
      rw [hC]; rfl
    have hGi : G' i (Fin.last n) = ((B i 0 : ℤ) : ℚ) := by
      simp [G', augmentedColumn, Matrix.submatrix_apply, Matrix.fromCols, finSumFinEquiv_symm_last]
    change G' i (Fin.last n) = _
    rw [hGi, hB, Matrix.mul_apply]
    simp only [A', Matrix.map_apply, Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hle : Submodule.span ℚ (Set.range G'.col) ≤ Submodule.span ℚ (Set.range A'.col) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : (k : ℕ) < n
    · have hkk : k = Fin.castLE (Nat.le_add_right n 1) (⟨k, hk⟩ : Fin n) := by
        ext
        simp [Fin.castLE]
      rw [hkk, hcolA]
      exact Submodule.subset_span ⟨_, rfl⟩
    · have hkl : k = Fin.last n := by
        ext
        simp [Fin.last]
        have := k.isLt
        omega
      rw [hkl, hcolB]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  haveI : Module.Finite ℚ (Submodule.span ℚ (Set.range A'.col)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have h2 := Submodule.finrank_mono hle
  change G'.rank ≤ A'.rank
  rw [Matrix.rank_eq_finrank_span_cols G', Matrix.rank_eq_finrank_span_cols A']
  exact h2

private lemma exists_minor_of_le_rank {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (h : r ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col))) :
    ∃ rows : Fin r → Fin m, ∃ cols : Fin r → Fin n,
      Function.Injective rows ∧ Function.Injective cols ∧ (A.submatrix rows cols).det ≠ 0 := by
  classical
  obtain ⟨b, hb_mem, hb_card, hb_span, hb_ind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range A.col)
  obtain ⟨c, hc_sub, hc_card⟩ :=
    Finset.exists_subset_card_eq (s := b) (n := r) (h.trans_eq hb_card.symm)
  have hc_ind : LinearIndependent ℚ ((↑) : c → Fin m → ℚ) :=
    (hb_ind.mono (Finset.coe_subset.mpr hc_sub)).linearIndependent
  set e : Fin r ≃ {j // j ∈ c} := (Finset.equivFinOfCardEq hc_card).symm with he
  set cols : Fin r → Fin n :=
    fun i => Classical.choose (hb_mem (hc_sub (e i).2)) with hcols
  have hcols_spec : ∀ i, A.col (cols i) = (e i : Fin m → ℚ) :=
    fun i => Classical.choose_spec (hb_mem (hc_sub (e i).2))
  have hcols_inj : Function.Injective cols := by
    intro i j hij
    have : (e i : Fin m → ℚ) = (e j : Fin m → ℚ) := by
      rw [← hcols_spec i, ← hcols_spec j, hij]
    exact e.injective (Subtype.ext this)
  have hC_ind : LinearIndependent ℚ (fun i : Fin r => A.col (cols i)) := by
    have hh := hc_ind.comp e e.injective
    simpa only [Function.comp_apply, hcols_spec] using hh
  set C : Matrix (Fin m) (Fin r) ℚ := A.submatrix id cols with hC
  have hCcol : ∀ i, C.col i = A.col (cols i) := fun i => by
    funext x
    rw [hC]
    rfl
  have hrange : Set.range C.col = Set.range (fun i : Fin r => A.col (cols i)) := by
    rw [show C.col = (fun i : Fin r => A.col (cols i)) from funext hCcol]
  have hCrank : C.rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols, hrange, finrank_span_eq_card hC_ind,
      Fintype.card_fin]
  have hrowtop : Submodule.span ℚ (Set.range C.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hCrank,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨t, ht_sub, ht_card, ht_span, ht_ind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range C.row)
  rw [hrowtop] at ht_card
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at ht_card
  set et : Fin r ≃ {v // v ∈ t} := (Finset.equivFinOfCardEq ht_card).symm with het
  set g : {v // v ∈ t} → Fin m := fun v => Classical.choose (ht_sub v.2) with hg
  have hg_spec : ∀ v, C.row (g v) = (v : Fin r → ℚ) := fun v =>
    Classical.choose_spec (ht_sub v.2)
  have hg_inj : Function.Injective g := by
    intro v w hvw
    apply Subtype.ext
    rw [← hg_spec v, ← hg_spec w, hvw]
  set rows : Fin r → Fin m := g ∘ et with hrows
  have hrows_inj : Function.Injective rows := hg_inj.comp et.injective
  refine ⟨rows, cols, hrows_inj, hcols_inj, ?_⟩
  have hsub : A.submatrix rows cols = C.submatrix rows id := by
    rw [hC]
    simp [submatrix_submatrix]
  rw [hsub]
  have hrow_eq : (C.submatrix rows id).row =
      ((↑) : {v // v ∈ t} → Fin r → ℚ) ∘ et := by
    funext i j
    simp only [Matrix.row, Function.comp, hrows, submatrix_apply, id]
    exact congrFun (hg_spec (et i)) j
  have hli : LinearIndependent ℚ (C.submatrix rows id).row := by
    rw [hrow_eq]
    exact ht_ind.linearIndependent.comp et et.injective
  have hunit : IsUnit (C.submatrix rows id) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp hli
  have hdetunit : IsUnit (C.submatrix rows id).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact hdetunit.ne_zero

private lemma rank_map_submatrix {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (rows : Fin r → Fin m)
    (cols : Fin r → Fin n) :
    (A.map (fun x => (x : ℚ))).submatrix rows cols =
      (submatrixSel r r A rows cols).map (fun x => (x : ℚ)) := rfl

private lemma hasNonzeroMinor_of_le_rank {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h : r ≤ (A.map (fun x => (x : ℚ))).rank) : HasNonzeroMinor A r := by
  rw [Matrix.rank_eq_finrank_span_cols] at h
  obtain ⟨rows, cols, hri, hci, hdet⟩ := exists_minor_of_le_rank _ h
  refine ⟨rows, cols, hri, hci, ?_⟩
  intro h0
  apply hdet
  have h1 : ((Int.castRingHom ℚ) (submatrixSel r r A rows cols).det) =
      ((A.map (fun x => (x : ℚ))).submatrix rows cols).det := by
    have h2 := RingHom.map_det (Int.castRingHom ℚ) (submatrixSel r r A rows cols)
    rw [h2]
    congr 1
  have h3 : det r (submatrixSel r r A rows cols) = (submatrixSel r r A rows cols).det :=
    det_eq_mathlib r _
  have h4 : ((det r (submatrixSel r r A rows cols) : ℤ) : ℚ) = 0 := by rw [h0]; simp
  rw [h3] at h4
  have h5 : (Int.castRingHom ℚ) (submatrixSel r r A rows cols).det = 0 := h4
  rw [h1] at h5
  exact h5

private lemma rank_le_of_not_hasNonzeroMinor {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h : ¬ HasNonzeroMinor A (r + 1)) : (A.map (fun x => (x : ℚ))).rank ≤ r := by
  by_contra hle
  push_neg at hle
  exact h (hasNonzeroMinor_of_le_rank A (by omega))

private lemma le_rank_of_hasNonzeroMinor {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (h : HasNonzeroMinor A r) : r ≤ (A.map (fun x => (x : ℚ))).rank := by
  obtain ⟨rows, cols, hri, hci, hdet⟩ := h
  have hdetq : ((A.map (fun x => (x : ℚ))).submatrix rows cols).det ≠ 0 := by
    intro h0
    apply hdet
    have h1 : ((Int.castRingHom ℚ) (submatrixSel r r A rows cols).det) =
        ((A.map (fun x => (x : ℚ))).submatrix rows cols).det := by
      have h2 := RingHom.map_det (Int.castRingHom ℚ) (submatrixSel r r A rows cols)
      rw [h2]
      congr 1
    have h3 : det r (submatrixSel r r A rows cols) = (submatrixSel r r A rows cols).det :=
      det_eq_mathlib r _
    have h4 : ((det r (submatrixSel r r A rows cols) : ℤ) : ℚ) = 0 := by
      rw [h3]
      exact h1.trans h0
    exact_mod_cast h4
  have hlin : LinearIndependent ℚ ((A.map (fun x => (x : ℚ))).submatrix rows cols).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdetq
  have hlinB : LinearIndependent ℚ (fun j : Fin r => (A.map (fun x => (x : ℚ))).col (cols j)) := by
    refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ rows) ?_
    have hcomp : (LinearMap.funLeft ℚ ℚ rows) ∘
        (fun j : Fin r => (A.map (fun x => (x : ℚ))).col (cols j)) =
        ((A.map (fun x => (x : ℚ))).submatrix rows cols).col := by
      funext j i
      simp [Matrix.col, Matrix.submatrix_apply, LinearMap.funLeft]
    rw [hcomp]
    exact hlin
  have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : Fin r => (A.map (fun x => (x : ℚ))).col (cols j)))) = r := by
    simpa using finrank_span_eq_card hlinB
  have hle : Submodule.span ℚ (Set.range (fun j : Fin r => (A.map (fun x => (x : ℚ))).col (cols j))) ≤
      Submodule.span ℚ (Set.range (A.map (fun x => (x : ℚ))).col) := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨cols j, rfl⟩
  haveI : Module.Finite ℚ (Submodule.span ℚ (Set.range (A.map (fun x => (x : ℚ))).col)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have h2 := Submodule.finrank_mono hle
  rw [h1, ← Matrix.rank_eq_finrank_span_cols] at h2
  exact h2

private lemma maxMinorSize_eq_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    maxMinorSize A = (A.map (fun x => (x : ℚ))).rank := by
  classical
  set R := (A.map (fun x => (x : ℚ))).rank with hR
  have hRmin : R ≤ min m n := le_min (Matrix.rank_le_height _) (Matrix.rank_le_width _)
  have hPR : HasNonzeroMinor A R := hasNonzeroMinor_of_le_rank A (le_refl _)
  have hnot : ∀ r, R < r → ¬ HasNonzeroMinor A r := fun r hr hc => by
    have hle := le_rank_of_hasNonzeroMinor A hc
    omega
  unfold maxMinorSize
  rw [Nat.findGreatest_eq_iff]
  exact ⟨hRmin, fun _ => hPR, fun n hn hnk => hnot n hn⟩

private lemma exists_nonzero_kernel_of_rank_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (h : A.rank < n) : ∃ X : Matrix (Fin n) (Fin 1) ℚ, X ≠ 0 ∧ A * X = 0 := by
  have hker : Module.finrank ℚ ↥(LinearMap.ker A.mulVecLin) ≠ 0 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 : Module.finrank ℚ ↥(LinearMap.range A.mulVecLin) = A.rank := rfl
    have h3 : Module.finrank ℚ (Fin n → ℚ) = n := by
      rw [Module.finrank_fintype_fun_eq_card]; simp
    rw [h2, h3] at h1
    omega
  have hne : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro h0
    rw [h0] at hker
    exact hker (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.1 hne
  refine ⟨fun i _ => v i, ?_, ?_⟩
  · intro hX
    apply hv0
    ext i
    exact congrFun (congrFun hX i) 0
  · ext i j
    fin_cases j
    have hv' : A.mulVecLin v = 0 := hv
    have := congrFun hv' i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

private lemma skip_injective {m : ℕ} (k : Fin (m + 1)) : Function.Injective (skip k) := by
  intro a b hab
  have := congrArg Fin.val hab
  unfold skip at this
  split_ifs at this with ha hb <;> simp_all <;> omega

private lemma skip_ne {m : ℕ} (k : Fin (m + 1)) (i : Fin m) : skip k i ≠ k := by
  intro h
  have hv : ((skip k i : Fin (m + 1)) : ℕ) = (k : ℕ) := congrArg Fin.val h
  unfold skip at hv
  split_ifs at hv with hlt
  · have : ((Fin.castSucc i : Fin (m + 1)) : ℕ) = (i : ℕ) := rfl
    omega
  · have : ((Fin.succ i : Fin (m + 1)) : ℕ) = (i : ℕ) + 1 := rfl
    omega

private lemma insertZeroRowAt_skip {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (k : Fin (m + 1)) (i : Fin m) (j : Fin n) : insertZeroRowAt A k (skip k i) j = A i j := by
  unfold insertZeroRowAt
  rw [dif_neg (skip_ne k i)]
  have hval : (if (skip k i : ℕ) < (k : ℕ) then (skip k i : ℕ) else (skip k i : ℕ) - 1) = (i : ℕ) := by
    have hsucc : ((Fin.succ i : Fin (m + 1)) : ℕ) = (i : ℕ) + 1 := rfl
    have hcast : ((Fin.castSucc i : Fin (m + 1)) : ℕ) = (i : ℕ) := rfl
    by_cases hlt : (i : ℕ) < (k : ℕ)
    · have h1 : skip k i = Fin.castSucc i := by unfold skip; split_ifs <;> rfl
      have h2 : ((skip k i : Fin (m + 1)) : ℕ) < (k : ℕ) := by rw [h1, hcast]; exact hlt
      rw [if_pos h2, h1, hcast]
    · have h1 : skip k i = Fin.succ i := by unfold skip; split_ifs <;> rfl
      have h2 : ¬ ((skip k i : Fin (m + 1)) : ℕ) < (k : ℕ) := by rw [h1, hsucc]; omega
      rw [if_neg h2, h1, hsucc]; omega
  have hidx : (⟨if (skip k i : ℕ) < (k : ℕ) then (skip k i : ℕ) else (skip k i : ℕ) - 1,
      by have := (skip k i).isLt; split_ifs <;> omega⟩ : Fin m) = i := Fin.ext hval
  rw [hidx]

private lemma insertZeroRowAt_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (k : Fin (m + 1)) (j : Fin n) : insertZeroRowAt A k k j = 0 := by
  unfold insertZeroRowAt
  rw [dif_pos rfl]

private lemma skip_exists {m : ℕ} (k : Fin (m + 1)) (r : Fin (m + 1)) (hr : r ≠ k) :
    ∃ i : Fin m, skip k i = r := by
  by_cases hlt : (r : ℕ) < (k : ℕ)
  · refine ⟨⟨r, by omega⟩, ?_⟩
    unfold skip
    split_ifs with h
    · rfl
    · exact absurd hlt (by
        have : ((Fin.succ ⟨r, by omega⟩ : Fin (m + 1)) : ℕ) = (r : ℕ) + 1 := rfl
        omega)
  · have hrpos : 0 < (r : ℕ) := by
      rcases Nat.eq_zero_or_pos (r : ℕ) with h0 | h
      · exfalso
        apply hr
        have : (k : ℕ) = 0 := by
          have := hlt
          omega
        exact Fin.ext (by rw [h0, this])
      · exact h
    refine ⟨⟨(r : ℕ) - 1, by omega⟩, ?_⟩
    unfold skip
    have hval' : ((⟨(r : ℕ) - 1, by omega⟩ : Fin m) : ℕ) = (r : ℕ) - 1 := rfl
    rw [hval']
    split_ifs with h
    · omega
    · ext
      simp only [Fin.succ_mk, Fin.val_mk]
      omega

private lemma insertZeroRowAt_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : Fin (m + 1)) :
    ((insertZeroRowAt A k).map (fun x => (x : ℚ))).rank = (A.map (fun x => (x : ℚ))).rank := by
  have hker : LinearMap.ker ((insertZeroRowAt A k).map (fun x => (x : ℚ))).mulVecLin
      = LinearMap.ker (A.map (fun x => (x : ℚ))).mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      ext i
      have := congrFun h (skip k i)
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.dotProduct, insertZeroRowAt_skip] using this
    · intro h
      ext r
      by_cases hr : r = k
      · subst hr
        simp [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.dotProduct, insertZeroRowAt_self]
      · obtain ⟨i, rfl⟩ := skip_exists k r hr
        have := congrFun h i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.dotProduct, insertZeroRowAt_skip] using this
  have h1 := LinearMap.finrank_range_add_finrank_ker ((insertZeroRowAt A k).map (fun x => (x : ℚ))).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (A.map (fun x => (x : ℚ))).mulVecLin
  rw [hker] at h1
  have hdom : Module.finrank ℚ (Fin n → ℚ) = n := by
    rw [Module.finrank_fintype_fun_eq_card]; simp
  rw [hdom] at h1 h2
  have e1 : Module.finrank ℚ ↥(LinearMap.range ((insertZeroRowAt A k).map (fun x => (x : ℚ))).mulVecLin)
      = ((insertZeroRowAt A k).map (fun x => (x : ℚ))).rank := rfl
  have e2 : Module.finrank ℚ ↥(LinearMap.range (A.map (fun x => (x : ℚ))).mulVecLin)
      = (A.map (fun x => (x : ℚ))).rank := rfl
  omega

private lemma insRowQ_mul_apply {m n : ℕ} (k : Fin (m + 1)) (Z : Matrix (Fin m) (Fin n) ℚ)
    (j : Fin m) (c : Fin n) :
    (((insRow k).map (fun x => (x : ℚ))) * Z) (skip k j) c = Z j c := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · simp [insRow]
  · intro b _ hb
    have hne : skip k b ≠ skip k j := fun hh => hb (skip_injective k hh)
    simp [insRow, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma insRow_mul {m n : ℕ} (k : Fin (m + 1)) (M : Matrix (Fin m) (Fin n) ℤ) :
    insRow k * M = insertZeroRowAt M k := by
  ext i c
  rw [Matrix.mul_apply]
  by_cases h : i = k
  · rw [h] at *
    rw [insertZeroRowAt_self]
    apply Finset.sum_eq_zero
    intro j _
    have hkj : skip k j ≠ k := skip_ne k j
    simp [insRow, hkj]
  · obtain ⟨j0, hj0⟩ := skip_exists k i h
    rw [Finset.sum_eq_single j0]
    · simp only [insRow, hj0, if_true, one_mul]
      rw [← hj0]
      exact (insertZeroRowAt_skip M k j0 c).symm
    · intro b _ hb
      have hne : skip k b ≠ i := by
        intro hh
        apply hb
        exact skip_injective k (hh.trans hj0.symm)
      simp [insRow, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private lemma map_cast_mul {m n p : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin p) ℤ) :
    (X * Y).map (fun x => (x : ℚ)) = X.map (fun x => (x : ℚ)) * Y.map (fun x => (x : ℚ)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.map_apply]
  simp only [Matrix.map_apply]
  have h : (∑ x, ((X i x : ℚ) * (Y x j : ℚ))) = ((∑ x, X i x * Y x j : ℤ) : ℚ) := by
    push_cast
    ring
  rw [h, Matrix.mul_apply]

/-! ## 7.4 The role of the zero row -/

/-- 7.4 Theorem: inserting a row of zeros into `A` and `B` below row `k`,
giving `Ā` and `B̄`: (1) `A C = B` implies `Ā C = B̄`; (2) conversely;
(3)–(4) the maximal size of a submatrix with nonzero determinant is preserved
in both directions. -/
theorem insert_zero_row (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ) (C : Matrix (Fin n) (Fin 1) ℚ) (k : Fin (m + 1)) :
    (A.map (fun x => (x : ℚ)) * C = B.map (fun x => (x : ℚ)) →
      (insertZeroRowAt A k).map (fun x => (x : ℚ)) * C =
        (insertZeroRowAt B k).map (fun x => (x : ℚ))) ∧
    ((insertZeroRowAt A k).map (fun x => (x : ℚ)) * C =
        (insertZeroRowAt B k).map (fun x => (x : ℚ)) →
      A.map (fun x => (x : ℚ)) * C = B.map (fun x => (x : ℚ))) ∧
    (∀ r : ℕ, HasNonzeroMinor A r ↔ HasNonzeroMinor (insertZeroRowAt A k) r) := by
  have hA : (insertZeroRowAt A k).map (fun x => (x : ℚ)) =
      (insRow k).map (fun x => (x : ℚ)) * A.map (fun x => (x : ℚ)) := by
    rw [← insRow_mul k A, map_cast_mul]
  have hB : (insertZeroRowAt B k).map (fun x => (x : ℚ)) =
      (insRow k).map (fun x => (x : ℚ)) * B.map (fun x => (x : ℚ)) := by
    rw [← insRow_mul k B, map_cast_mul]
  have hrank : ((insertZeroRowAt A k).map (fun x => (x : ℚ))).rank =
      (A.map (fun x => (x : ℚ))).rank := insertZeroRowAt_rank A k
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' : A.map (fun x => (x : ℚ)) * C = B.map (fun x => (x : ℚ)) := h
    calc (insertZeroRowAt A k).map (fun x => (x : ℚ)) * C
        = ((insRow k).map (fun x => (x : ℚ)) * A.map (fun x => (x : ℚ))) * C := by rw [hA]
      _ = (insRow k).map (fun x => (x : ℚ)) * (A.map (fun x => (x : ℚ)) * C) := by
          rw [Matrix.mul_assoc]
      _ = (insRow k).map (fun x => (x : ℚ)) * (B.map (fun x => (x : ℚ))) := by rw [h']
      _ = (insertZeroRowAt B k).map (fun x => (x : ℚ)) := by rw [hB]
  · intro h
    rw [hA, hB] at h
    ext j c
    have h1 := congrFun (congrFun h (skip k j)) c
    rw [Matrix.mul_assoc, insRowQ_mul_apply, insRowQ_mul_apply] at h1
    exact h1
  · intro r
    constructor
    · intro h
      have hle : r ≤ ((insertZeroRowAt A k).map (fun x => (x : ℚ))).rank := by
        rw [hrank]
        exact le_rank_of_hasNonzeroMinor A h
      exact hasNonzeroMinor_of_le_rank _ hle
    · intro h
      have hle : r ≤ ((insertZeroRowAt A k).map (fun x => (x : ℚ))).rank :=
        le_rank_of_hasNonzeroMinor _ h
      rw [hrank] at hle
      exact hasNonzeroMinor_of_le_rank A hle

/-! ## 7.5–7.7 Homogeneous systems -/

/-- 7.5 Theorem: if `A` has a submatrix of size `r` with nonzero determinant
but none of size `r + 1`, and `r < n`, then `A X = 0` has a nonzero
solution. -/
theorem exists_nonzero_homogeneous_of_max_minor_lt (m n r : ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) (hrn : r < n) (hrA : HasNonzeroMinor A r)
    (hrmax : ∀ r' : ℕ, r < r' → ¬ HasNonzeroMinor A r') :
    ∃ X : Matrix (Fin n) (Fin 1) ℚ, X ≠ 0 ∧ A.map (fun x => (x : ℚ)) * X = 0 := by
  have h1 : r ≤ (A.map (fun x => (x : ℚ))).rank := le_rank_of_hasNonzeroMinor A hrA
  have h2 : (A.map (fun x => (x : ℚ))).rank ≤ r :=
    rank_le_of_not_hasNonzeroMinor A (hrmax (r + 1) (by omega))
  exact exists_nonzero_kernel_of_rank_lt _ (by omega)

/-- 7.6 Theorem: if `A` has a submatrix of size `n` with nonzero determinant,
then `A X = 0` has only the zero solution. -/
theorem homogeneous_eq_zero_of_minor (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (h : HasNonzeroMinor A n) :
    ∀ X : Matrix (Fin n) (Fin 1) ℚ, A.map (fun x => (x : ℚ)) * X = 0 → X = 0 := by
  obtain ⟨rows, cols, hri, hci, hdet⟩ := h
  have hsurj : Function.Surjective cols := Finite.surjective_of_injective hci
  have hbi : Function.Bijective cols := ⟨hci, hsurj⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective cols hbi
  have he : (⇑e : Fin n → Fin n) = cols := funext (fun j => Equiv.ofBijective_apply _ _ j)
  have hdetq : ((A.map (fun x => (x : ℚ))).submatrix rows cols).det ≠ 0 := by
    have h6 : ((Int.castRingHom ℚ) (submatrixSel n n A rows cols).det) ≠ 0 := by
      have h4 : det n (submatrixSel n n A rows cols) = (submatrixSel n n A rows cols).det :=
        det_eq_mathlib n _
      rw [← h4]
      intro h0
      apply hdet
      have h7 : ((det n (submatrixSel n n A rows cols) : ℤ) : ℚ) = 0 := h0
      exact_mod_cast h7
    have h5 := RingHom.map_det (Int.castRingHom ℚ) (submatrixSel n n A rows cols)
    rw [h5] at h6
    have h1 : ((Int.castRingHom ℚ).mapMatrix (submatrixSel n n A rows cols)) =
        (A.map (fun x => (x : ℚ))).submatrix rows cols := rfl
    rwa [h1] at h6
  have hM : IsUnit ((A.map (fun x => (x : ℚ))).submatrix rows e) := by
    have hsame : (A.map (fun x => (x : ℚ))).submatrix rows e =
        (A.map (fun x => (x : ℚ))).submatrix rows cols := by
      rw [he]
    rw [hsame, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.2 hdetq
  intro X hX
  have hinj : Function.Injective ((A.map (fun x => (x : ℚ))).submatrix rows e).mulVec :=
    Matrix.mulVec_injective_of_isUnit hM
  have h1 : ((A.map (fun x => (x : ℚ))).submatrix rows e) * (X.submatrix e (fun _ => (0 : Fin 1))) =
      ((A.map (fun x => (x : ℚ))) * X).submatrix rows (fun _ => (0 : Fin 1)) :=
    Matrix.submatrix_mul_equiv (q := Fin 1) (A.map (fun x => (x : ℚ))) X rows e (fun _ : Fin 1 => (0 : Fin 1))
  rw [hX] at h1
  have h4 : ((A.map (fun x => (x : ℚ))).submatrix rows e) *ᵥ
      (fun i => (X.submatrix e (fun _ => (0 : Fin 1))) i 0) = 0 := by
    ext i
    have := congrFun (congrFun h1 i) 0
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have h5 : (fun i => (X.submatrix e (fun _ => (0 : Fin 1))) i 0) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (by
      rw [Matrix.isUnit_iff_isUnit_det] at hM
      exact isUnit_iff_ne_zero.1 hM) h4
  ext i j
  fin_cases j
  have h6 := congrFun h5 (e.symm i)
  simpa [Matrix.submatrix_apply] using h6

/-- 7.7 Theorem (summary): with maximal non-vanishing minor size `r`:
(1) if `r < n`, `A X = 0` has a nonzero solution; (2) if `r = n`, only the
zero solution. -/
theorem homogeneous_summary (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    (maxMinorSize A < n →
      ∃ X : Matrix (Fin n) (Fin 1) ℚ, X ≠ 0 ∧ A.map (fun x => (x : ℚ)) * X = 0) ∧
    (maxMinorSize A = n →
      ∀ X : Matrix (Fin n) (Fin 1) ℚ, A.map (fun x => (x : ℚ)) * X = 0 → X = 0) := by
  constructor
  · intro hlt
    exact exists_nonzero_kernel_of_rank_lt _ (by
      have h := maxMinorSize_eq_rank (m := m) (n := n) A
      omega)
  · intro heq X hX
    have hminor : HasNonzeroMinor A n := by
      have h5 : n ≤ (A.map (fun x => (x : ℚ))).rank := by
        have hr := maxMinorSize_eq_rank (m := m) (n := n) A
        omega
      exact hasNonzeroMinor_of_le_rank A h5
    exact homogeneous_eq_zero_of_minor m n A hminor X hX

/-! ## 7.8 Uniqueness of solutions -/

/-- 7.8 Theorem: if `A X = B` is solvable and `A` has maximal non-vanishing
minor size `r`: (1) if `r < n` the solution is not unique; (2) if `r = n` it is
unique. -/
theorem solution_unique_of_max_minor (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ)
    (hsol : ∃ X : Matrix (Fin n) (Fin 1) ℚ,
      A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ))) :
    (maxMinorSize A < n →
      ∃ X Y : Matrix (Fin n) (Fin 1) ℚ,
        X ≠ Y ∧ A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ)) ∧
          A.map (fun x => (x : ℚ)) * Y = B.map (fun x => (x : ℚ))) ∧
    (maxMinorSize A = n →
      ∀ X Y : Matrix (Fin n) (Fin 1) ℚ,
        A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ)) →
          A.map (fun x => (x : ℚ)) * Y = B.map (fun x => (x : ℚ)) → X = Y) := by
  constructor
  · intro hlt
    obtain ⟨C, hC⟩ := hsol
    obtain ⟨D, hD, hAD⟩ := (homogeneous_summary m n A).1 hlt
    refine ⟨C, C + D, ?_, hC, ?_⟩
    · intro h
      apply hD
      have h2 := congrArg (fun M => M - C) h
      simpa using h2.symm
    · rw [Matrix.mul_add, hAD, hC, add_zero]
  · intro heq X Y hX hY
    have h : A.map (fun x => (x : ℚ)) * (X - Y) = 0 := by
      rw [Matrix.mul_sub, hX, hY, sub_self]
    have := (homogeneous_summary m n A).2 heq (X - Y) h
    exact sub_eq_zero.mp this

/-! ## 7.9 Necessity for consistency -/

/-- 7.9 Theorem: if `A C = B` and `G = [A, B]`, then there is an `r` such that
`A` (and `G`) has a submatrix of size `r` with nonzero determinant but neither
`G` nor `A` has one of size `r + 1`. -/
theorem consistency_necessity (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ) (C : Matrix (Fin n) (Fin 1) ℚ)
    (hC : A.map (fun x => (x : ℚ)) * C = B.map (fun x => (x : ℚ))) :
    ∃ r : ℕ, HasNonzeroMinor A r ∧ HasNonzeroMinor (augmentedColumn A B) r ∧
      (∀ r' : ℕ, r < r' → ¬ HasNonzeroMinor A r') ∧
      (∀ r' : ℕ, r < r' → ¬ HasNonzeroMinor (augmentedColumn A B) r') := by
  have hminorG : ∀ r, HasNonzeroMinor A r → HasNonzeroMinor (augmentedColumn A B) r := by
    rintro r ⟨rows, cols, hri, hci, hdet⟩
    have hinj : Function.Injective (fun t => Fin.castLE (Nat.le_add_right n 1) (cols t)) := by
      intro a b hab
      apply hci
      exact Fin.castLE_injective _ hab
    refine ⟨rows, fun t => Fin.castLE (Nat.le_add_right n 1) (cols t), hri, hinj, ?_⟩
    have hsub : submatrixSel r r (augmentedColumn A B) rows
        (fun t => Fin.castLE (Nat.le_add_right n 1) (cols t)) = submatrixSel r r A rows cols := by
      ext a b
      exact augmentedColumn_castLE A B _ _
    rwa [hsub]
  have hrank : ((augmentedColumn A B).map (fun x => (x : ℚ))).rank
      ≤ (A.map (fun x => (x : ℚ))).rank := augmented_rank_le A B C hC
  refine ⟨maxMinorSize A, hasNonzeroMinor_of_le_rank A (le_of_eq (maxMinorSize_eq_rank A)),
    hminorG _ (hasNonzeroMinor_of_le_rank A (le_of_eq (maxMinorSize_eq_rank A))), ?_, ?_⟩
  · intro r' hr' hc
    have h1 := le_rank_of_hasNonzeroMinor A hc
    have h2 := maxMinorSize_eq_rank A
    omega
  · intro r' hr' hc
    have h1 := le_rank_of_hasNonzeroMinor (augmentedColumn A B) hc
    have h2 := maxMinorSize_eq_rank A
    omega

/-! ## 7.10 Invariance under column and row addition -/

/-- 7.10 Theorem: for `p ≠ q`, adding `x` times column `p` of `A` to column `q`
(or `x` times row `p` to row `q`) leaves the determinant unchanged. -/
theorem det_add_column_unchanged (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (p q : Fin n) (hpq : p ≠ q) (x : ℤ) :
    det n (A.updateCol q (fun i => A i q + x * A i p)) = det n A ∧
      det n (A.updateRow q (fun j => A q j + x * A p j)) = det n A := by
  constructor
  · -- adding a multiple of another column does not change the determinant
    have h1 : det n (A.updateCol q (fun i => A i q + x * A i p)) =
        det n (A.updateCol q (fun i => 1 * A i q + x * A i p)) := by
      congr 1
      ext i
      simp
    rw [h1, det_multilinear_columns n q A (fun i => A i q) (fun i => A i p) 1 x]
    have h2 : det n (A.updateCol q (fun i => A i p)) = 0 := by
      apply det_alternating_columns n (A.updateCol q (fun i => A i p)) p q hpq
      intro i
      rw [Matrix.updateCol_apply, Matrix.updateCol_apply]
      by_cases h : p = q
      · exact absurd h hpq
      · rw [if_pos rfl, if_neg h]
    have h3 : A.updateCol q (fun i => A i q) = A := by
      ext i j
      rw [Matrix.updateCol_apply]
      by_cases h : j = q
      · rw [if_pos h, h]
      · rw [if_neg h]
    rw [h2, h3]
    ring
  · -- and the same for rows, via transposition
    have hrow : det n (A.updateRow q (fun j => A q j + x * A p j)) =
        det n ((Aᵀ).updateCol q (fun j => Aᵀ j q + x * Aᵀ j p)) := by
      have hT : (A.updateRow q (fun j => A q j + x * A p j))ᵀ =
          (Aᵀ).updateCol q (fun j => Aᵀ j q + x * Aᵀ j p) := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.updateRow_apply, Matrix.updateCol_apply]
      rw [← hT, det_transpose_eq]
    rw [hrow]
    have h2 : det n ((Aᵀ).updateCol q (fun j => Aᵀ j q + x * Aᵀ j p)) = det n (Aᵀ) := by
      have h1 : det n ((Aᵀ).updateCol q (fun j => Aᵀ j q + x * Aᵀ j p)) =
          det n ((Aᵀ).updateCol q (fun j => 1 * Aᵀ j q + x * Aᵀ j p)) := by
        congr 1
        ext i
        simp
      rw [h1, det_multilinear_columns n q (Aᵀ) (fun i => Aᵀ i q) (fun i => Aᵀ i p) 1 x]
      have h2 : det n ((Aᵀ).updateCol q (fun i => Aᵀ i p)) = 0 := by
        apply det_alternating_columns n ((Aᵀ).updateCol q (fun i => Aᵀ i p)) p q hpq
        intro i
        rw [Matrix.updateCol_apply, Matrix.updateCol_apply]
        by_cases h : p = q
        · exact absurd h hpq
        · rw [if_pos rfl, if_neg h]
      have h3 : (Aᵀ).updateCol q (fun i => Aᵀ i q) = Aᵀ := by
        ext i j
        rw [Matrix.updateCol_apply]
        by_cases h : j = q
        · rw [if_pos h, h]
        · rw [if_neg h]
      rw [h2, h3]
      ring
    rw [h2, det_transpose_eq]

/-! ## 7.11–7.12 Linear combinations of rows -/

/-- 7.11 Theorem: if `A ≠ 0` has maximal non-vanishing minor size `r`, then for
every row index `p` there are `d₁, …, dᵣ` with
`[A]_{p,q} = ∑ₛ [A]_{iₛ,q} dₛ` for all `q`. -/
theorem row_linear_combination_entries (m n r : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : A ≠ 0) (i : Fin r → Fin m) (j : Fin r → Fin n)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hr : det r (submatrixSel r r A i j) ≠ 0)
    (hmax : ∀ r' : ℕ, r < r' → ¬ HasNonzeroMinor A r') (p : Fin m) :
    ∃ d : Fin r → ℚ, ∀ q : Fin n, (A p q : ℚ) = ∑ s : Fin r, (A (i s) q : ℚ) * d s := by
  have hdetq : ((A.map (fun x => (x : ℚ))).submatrix i j).det ≠ 0 := by
    have h : det r (submatrixSel r r A i j) = (submatrixSel r r A i j).det := det_eq_mathlib r _
    rw [h] at hr
    have hcast : ((submatrixSel r r A i j).det : ℚ) ≠ 0 := by exact_mod_cast hr
    have hmap : ((A.map (fun x => (x : ℚ))).submatrix i j) =
        (submatrixSel r r A i j).map (fun x => (x : ℚ)) := rfl
    rw [hmap, ← Int.cast_det]
    exact hcast
  have hminor : ∀ (rows' : Fin (r + 1) → Fin m) (cols' : Fin (r + 1) → Fin n),
      Function.Injective rows' → Function.Injective cols' →
      ((A.map (fun x => (x : ℚ))).submatrix rows' cols').det = 0 := by
    intro rows' cols' hri' hci'
    by_contra hne
    apply hmax (r + 1) (by omega)
    refine ⟨rows', cols', hri', hci', ?_⟩
    have hentry : submatrixSel (r + 1) (r + 1) A rows' cols' = A.submatrix rows' cols' := rfl
    rw [hentry]
    have hdet : det (r + 1) (A.submatrix rows' cols') = (A.submatrix rows' cols').det := det_eq_mathlib _ _
    rw [hdet]
    intro h0
    apply hne
    have hmap : ((A.map (fun x => (x : ℚ))).submatrix rows' cols') =
        (A.submatrix rows' cols').map (fun x => (x : ℚ)) := rfl
    rw [hmap, ← Int.cast_det]
    exact_mod_cast h0
  obtain ⟨d, hd⟩ := row_mem_span_of_forall_minor_eq_zero (A.map (fun x => (x : ℚ))) hminor
    i j hi hj (by simpa [submatrixSel, Matrix.submatrix_apply, Matrix.map_apply] using hdetq) p
  refine ⟨d, fun q => ?_⟩
  have hq := hd q
  simp only [Matrix.map_apply] at hq
  rw [hq]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  ring


/-- 7.12 Theorem (row-vector form): each row `aₚ` equals `∑ₛ dₛ a_{iₛ}`. -/
theorem row_linear_combination (m n r : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : A ≠ 0) (i : Fin r → Fin m) (j : Fin r → Fin n)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hr : det r (submatrixSel r r A i j) ≠ 0)
    (hmax : ∀ r' : ℕ, r < r' → ¬ HasNonzeroMinor A r') (p : Fin m) :
    ∃ d : Fin r → ℚ, (fun q => (A p q : ℚ)) = ∑ s : Fin r, d s • (fun q => (A (i s) q : ℚ)) := by
  obtain ⟨d, hd⟩ := row_linear_combination_entries m n r A hA i j hi hj hr hmax p
  refine ⟨d, ?_⟩
  funext q
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, hd q]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  ring

/-- If the row `p` of a square matrix is a combination of the rows with a zero
coefficient on row `p`, the determinant vanishes. -/
private lemma det_zero_of_row_combination_aux {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) (p : Fin n)
    (c : Fin n → ℤ) (hp : X p = ∑ q : Fin n, c q • X q) (hc : c p = 0) : X.det = 0 := by
  have h := Matrix.det_updateRow_sum X p c
  rw [← hp, Matrix.updateRow_eq_self] at h
  simp only [hc, zero_smul] at h
  exact h

/-- Sum over `{0, 1, 2}` as a `Fin 4` finset, in the order `1, 2, 0`. -/
private lemma sum_coe_eq (f : Fin 4 → ℤ) : (∑ x ∈ (Finset.univ.erase 3), f x) = f 1 + f 2 + f 0 := by
  rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} from by decide]
  simp
  ring

/-! ## 7.13 A `4 × 6` example -/

/-- 7.13 Example: a `4 × 6` matrix `A` with a `3`-level submatrix of nonzero
determinant but no `4`-level one; every row is a linear combination of the
first three rows, and of the first four. -/
theorem example_four_by_six :
    let A : Matrix (Fin 4) (Fin 6) ℤ :=
      !![1, 0, 0, 1, 2, 3; 0, 1, 0, 4, 5, 6; 0, 0, 1, 7, 8, 9; 1, 1, 1, 12, 15, 18]
    det 3 (submatrixSel 3 3 A (fun i => Fin.castLE (by omega) i) (fun j => Fin.castLE (by omega) j)) ≠ 0 ∧
      (∀ i' : Fin 4 → Fin 4, ∀ j' : Fin 4 → Fin 6, det 4 (submatrixSel 4 4 A i' j') = 0) ∧
      (∀ p : Fin 4, ∃ d : Fin 3 → ℚ,
        ∀ q : Fin 6, (A p q : ℚ) = ∑ s : Fin 3, d s * (A (Fin.castLE (by omega) s) q : ℚ)) ∧
      (∀ p : Fin 4, ∃ d : Fin 4 → ℚ,
        ∀ q : Fin 6, (A p q : ℚ) = ∑ s : Fin 4, d s * (A s q : ℚ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · intro i' j'
    set A : Matrix (Fin 4) (Fin 6) ℤ :=
      !![1, 0, 0, 1, 2, 3; 0, 1, 0, 4, 5, 6; 0, 0, 1, 7, 8, 9; 1, 1, 1, 12, 15, 18] with hA
    have hdet : det 4 (submatrixSel 4 4 A i' j') = (submatrixSel 4 4 A i' j').det := det_eq_mathlib 4 _
    rw [hdet]
    by_cases hj : Function.Injective j'
    · by_cases hinj : Function.Injective i'
      · have hsurj : Function.Surjective i' := Finite.injective_iff_surjective.mp hinj
        have hrel : ∀ t : Fin 6, A 3 t = A 0 t + A 1 t + A 2 t := by
          intro t
          fin_cases t <;> simp [A] <;> norm_num
        have hdep : ¬ LinearIndependent ℤ (submatrixSel 4 4 A i' j').row := by
          rw [Fintype.linearIndependent_iff]
          push_neg
          refine ⟨fun p => if i' p = (⟨3, by omega⟩ : Fin 4) then 1 else -1, ?_, ?_⟩
          · funext q
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            calc ∑ p : Fin 4, (if i' p = (⟨3, by omega⟩ : Fin 4) then 1 else -1)
                  * (submatrixSel 4 4 A i' j') p q
                = ∑ t : Fin 4, (if t = (⟨3, by omega⟩ : Fin 4) then 1 else -1)
                  * A t (j' q) := by
                  rw [← Equiv.sum_comp (Equiv.ofBijective i' ⟨hinj, hsurj⟩)
                    (fun t => (if t = (⟨3, by omega⟩ : Fin 4) then 1 else -1) * A t (j' q))]
                  apply Finset.sum_congr rfl
                  intro p _
                  rfl
              _ = (if (0 : Fin 4) = (⟨3, by omega⟩ : Fin 4) then 1 else -1) * A 0 (j' q)
                    + (if (1 : Fin 4) = (⟨3, by omega⟩ : Fin 4) then 1 else -1) * A 1 (j' q)
                    + (if (2 : Fin 4) = (⟨3, by omega⟩ : Fin 4) then 1 else -1) * A 2 (j' q)
                    + (if (⟨3, by omega⟩ : Fin 4) = (⟨3, by omega⟩ : Fin 4) then 1 else -1)
                      * A 3 (j' q) := Fin.sum_univ_four _
              _ = 0 := by
                  rw [if_neg (by simp : ¬ ((0 : Fin 4) = (⟨3, by omega⟩ : Fin 4))),
                    if_neg (by simp : ¬ ((1 : Fin 4) = (⟨3, by omega⟩ : Fin 4))),
                    if_neg (by simp : ¬ ((2 : Fin 4) = (⟨3, by omega⟩ : Fin 4))), if_pos rfl]
                  rw [show A 3 (j' q) = A 0 (j' q) + A 1 (j' q) + A 2 (j' q) from hrel (j' q)]
                  ring
          · obtain ⟨p, hp⟩ := hsurj (⟨3, by omega⟩ : Fin 4)
            exact ⟨p, by simp only [hp, if_pos rfl]; norm_num⟩
        exact Matrix.det_eq_zero_of_not_linearIndependent_rows hdep
      · obtain ⟨p1, p2, hp, hne⟩ := Function.not_injective_iff.mp hinj
        exact Matrix.det_zero_of_row_eq hne (funext fun c => by
          show A (i' p1) (j' c) = A (i' p2) (j' c)
          rw [hp])
    · obtain ⟨p1, p2, hp, hne⟩ := Function.not_injective_iff.mp hj
      exact Matrix.det_zero_of_column_eq hne (fun i => by
        show A (i' i) (j' p1) = A (i' i) (j' p2)
        rw [hp])
  · intro p
    refine ⟨fun s => if (p : ℕ) = 3 then 1 else if s = p then 1 else 0, ?_⟩
    intro q
    fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_three] <;> norm_num
  · intro p
    exact ⟨fun s => if s = p then 1 else 0, by
      intro q
      rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hsp
        simp [hsp]
      · intro hp
        exact absurd (Finset.mem_univ p) hp⟩

/-! ## 7.14 Sufficiency -/

/-- 7.14 Theorem (sufficiency): if `A` has a non-vanishing `r`-minor but
`G = [A, B]` has no non-vanishing `(r + 1)`-minor, then `A X = B` is
solvable. -/
theorem solvable_of_no_augmented_minor (m n r : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ) (hrA : HasNonzeroMinor A r)
    (hG : ¬ HasNonzeroMinor (augmentedColumn A B) (r + 1)) :
    ∃ X : Matrix (Fin n) (Fin 1) ℚ, A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ)) := by
  have hleG : ((augmentedColumn A B).map (fun x => (x : ℚ))).rank ≤ r :=
    rank_le_of_not_hasNonzeroMinor (augmentedColumn A B) hG
  have hleA : r ≤ (A.map (fun x => (x : ℚ))).rank := le_rank_of_hasNonzeroMinor A hrA
  have hrank : ((augmentedColumn A B).map (fun x => (x : ℚ))).rank =
      (A.map (fun x => (x : ℚ))).rank := by
    have hmono : (A.map (fun x => (x : ℚ))).rank ≤
        ((augmentedColumn A B).map (fun x => (x : ℚ))).rank := by
      rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
      apply Submodule.finrank_mono
      apply Submodule.span_mono
      rintro v ⟨jj, rfl⟩
      exact ⟨Fin.castSucc jj, by rw [aug_colG_left]⟩
    omega
  have hBspan : (fun p : Fin m => (B.map (fun x => (x : ℚ))) p 0) ∈
      (Submodule.span ℚ (Set.range (A.map fun x => (x : ℚ)).col) : Submodule ℚ (Fin m → ℚ)) := by
    have hcol : (fun p : Fin m => (B.map (fun x => (x : ℚ))) p 0) ∈
        (Submodule.span ℚ (Set.range ((augmentedColumn A B).map (fun x => (x : ℚ))).col) :
          Submodule ℚ (Fin m → ℚ)) := by
      have h : ((augmentedColumn A B).map (fun x => (x : ℚ))).col (Fin.last n) ∈
          Set.range ((augmentedColumn A B).map (fun x => (x : ℚ))).col :=
        Set.mem_range_self _
      rw [aug_colG_last] at h
      have h' : (fun p : Fin m => (B.map (fun x => (x : ℚ))) p 0) ∈
          Set.range ((augmentedColumn A B).map (fun x => (x : ℚ))).col := h
      exact Submodule.subset_span h' 
    have hle : (Submodule.span ℚ (Set.range (A.map fun x => (x : ℚ)).col) :
        Submodule ℚ (Fin m → ℚ)) ≤
        Submodule.span ℚ (Set.range ((augmentedColumn A B).map (fun x => (x : ℚ))).col) := by
      apply Submodule.span_mono
      rintro v ⟨jj, rfl⟩
      exact ⟨Fin.castSucc jj, by rw [aug_colG_left]⟩
    have hfin : Module.finrank ℚ
        (Submodule.span ℚ (Set.range ((augmentedColumn A B).map (fun x => (x : ℚ))).col)) =
        Module.finrank ℚ (Submodule.span ℚ (Set.range (A.map fun x => (x : ℚ)).col)) := by
      rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_cols, hrank]
    have heq : (Submodule.span ℚ (Set.range (A.map fun x => (x : ℚ)).col) :
        Submodule ℚ (Fin m → ℚ)) =
        Submodule.span ℚ (Set.range ((augmentedColumn A B).map (fun x => (x : ℚ))).col) :=
      Submodule.eq_of_le_of_finrank_eq hle hfin.symm
    rw [heq]
    exact hcol
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hBspan
  refine ⟨fun i _ => v i, ?_⟩
  ext p q
  have h1 := congrFun hv p
  simp only [Matrix.col_apply, Finset.sum_apply, smul_eq_mul] at h1
  have hq : q = 0 := Subsingleton.elim q 0
  rw [hq]
  simp only [Matrix.mul_apply, Fin.sum_univ_one]
  have h2 : (∑ c, (v c • (A.map fun x => (x : ℚ)).col c) p) = ∑ j, v j * (A.map fun x => (x : ℚ)) p j := by
    simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h3 : (∑ j, A.map (fun x => ↑x) p j * v j) = ∑ j, v j * A.map (fun x => ↑x) p j :=
    Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  exact h3.trans h1

/-! ## 7.15 The qualitative theory -/

/-- 7.15 Theorem: with maximal non-vanishing minor size `r` of `A`:
(1) if `G` has no non-vanishing `(r + 1)`-minor, `A X = B` is solvable
(non-unique if `r < n`, unique if `r = n`); (2) if `G` has a non-vanishing
`(r + 1)`-minor, it is unsolvable. -/
theorem qualitative_theory (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ) :
    let r := maxMinorSize A
    (¬ HasNonzeroMinor (augmentedColumn A B) (r + 1) →
        (∃ X : Matrix (Fin n) (Fin 1) ℚ,
            A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ))) ∧
        (r < n → ∃ X Y : Matrix (Fin n) (Fin 1) ℚ,
          X ≠ Y ∧ A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ)) ∧
            A.map (fun x => (x : ℚ)) * Y = B.map (fun x => (x : ℚ))) ∧
        (r = n → ∀ X Y : Matrix (Fin n) (Fin 1) ℚ,
          A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ)) →
            A.map (fun x => (x : ℚ)) * Y = B.map (fun x => (x : ℚ)) → X = Y)) ∧
      (HasNonzeroMinor (augmentedColumn A B) (r + 1) →
        ¬ ∃ X : Matrix (Fin n) (Fin 1) ℚ,
          A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ))) := by
  dsimp only
  constructor
  · intro hG
    have hrA : HasNonzeroMinor A (maxMinorSize A) :=
      hasNonzeroMinor_of_le_rank A (le_of_eq (maxMinorSize_eq_rank A))
    have hsol := solvable_of_no_augmented_minor m n (maxMinorSize A) A B hrA hG
    refine ⟨hsol, ?_, ?_⟩
    · intro hrn
      exact (solution_unique_of_max_minor m n A B hsol).1 hrn
    · intro hrn
      exact (solution_unique_of_max_minor m n A B hsol).2 hrn
  · intro hG ⟨X, hX⟩
    have h1 := augmented_rank_le A B X hX
    have h2 := le_rank_of_hasNonzeroMinor (augmentedColumn A B) hG
    have h3 := maxMinorSize_eq_rank A
    omega

private lemma parametric_solution_aux {n r : ℕ} (hrn : r ≤ n) (U : Matrix (Fin r) (Fin n) ℚ)
    (V : Matrix (Fin r) (Fin 1) ℚ) (j : Fin n → Fin n) (hj : Function.Injective j)
    (hT : (U.submatrix id (fun t => j (Fin.castLE hrn t))).det ≠ 0) :
    let T : Matrix (Fin r) (Fin r) ℚ := U.submatrix id (fun t => j (Fin.castLE hrn t))
    let E : Fin n ≃ Fin n := Equiv.ofBijective j hj.bijective_of_finite
    let x : (Fin n → ℚ) → Matrix (Fin n) (Fin 1) ℚ := fun (c : Fin n → ℚ) (k : Fin n) (_ : Fin 1) =>
      if h : ((E.symm k : Fin n) : ℕ) < r then
        (T.updateCol ⟨E.symm k, h⟩ (fun s => V s 0)).det / T.det +
          ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, c (E ℓ.1) *
            (-(T.updateCol ⟨E.symm k, h⟩ (fun s => U s (E ℓ.1))).det / T.det)
      else c k
    (∀ c : Fin n → ℚ, U * x c = V) ∧
      (∀ D : Matrix (Fin n) (Fin 1) ℚ, U * D = V → ∃ c : Fin n → ℚ, D = x c) := by
  intro T E x
  let p : Fin n → Prop := fun k => ((E.symm k : Fin n) : ℕ) < r
  have hTE : ∀ (a : Fin r) (t : Fin r), T a t = U a (E (Fin.castLE hrn t)) := fun a t => rfl
  -- Cramer over the invertible T
  have hcramer : ∀ y : Fin r → ℚ, T *ᵥ (fun s => (T.updateCol s y).det / T.det) = y := by
    intro y
    have h1 : (fun s => (T.updateCol s y).det / T.det) = T.det⁻¹ • (T.cramer y) := by
      funext s
      rw [Pi.smul_apply, smul_eq_mul, ← Matrix.cramer_apply]
      ring
    rw [h1, mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hT, one_smul]
  have hcramer_apply : ∀ (y : Fin r → ℚ) (a : Fin r), ∑ s : Fin r, T a s * ((T.updateCol s y).det / T.det) = y a := by
    intro y a
    have h := congrFun (hcramer y) a
    simpa [Matrix.mulVec, dotProduct] using h
  -- x on a pivot column
  have hxpiv : ∀ (c : Fin n → ℚ) (t : Fin r),
      x c (E (Fin.castLE hrn t)) 0
        = (T.updateCol t (fun s => V s 0)).det / T.det
          + ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, c (E ℓ.1) *
            (-(T.updateCol t (fun s => U s (E ℓ.1))).det / T.det) := by
    intro c t
    have hpE : E.symm (E (Fin.castLE hrn t)) = Fin.castLE hrn t := Equiv.symm_apply_apply E _
    have hcond : ((E.symm (E (Fin.castLE hrn t)) : Fin n) : ℕ) < r := by rw [hpE]; exact t.isLt
    have hidx : (⟨E.symm (E (Fin.castLE hrn t)), hcond⟩ : Fin r) = t := by
      apply Fin.ext
      rw [Fin.val_mk, hpE, Fin.coe_castLE]
    show (if h : ((E.symm (E (Fin.castLE hrn t)) : Fin n) : ℕ) < r then
        (T.updateCol ⟨E.symm (E (Fin.castLE hrn t)), h⟩ (fun s => V s 0)).det / T.det +
          ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, c (E ℓ.1) *
            (-(T.updateCol ⟨E.symm (E (Fin.castLE hrn t)), h⟩ (fun s => U s (E ℓ.1))).det / T.det)
      else c (E (Fin.castLE hrn t))) = _
    rw [dif_pos hcond, hidx]
  -- x on a pivot column, in the form indexed by k
  have hxpivk : ∀ (c : Fin n → ℚ) (k : Fin n) (hk : p k),
      x c k 0
        = (T.updateCol ⟨E.symm k, hk⟩ (fun s => V s 0)).det / T.det
          + ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, c (E ℓ.1) *
            (-(T.updateCol ⟨E.symm k, hk⟩ (fun s => U s (E ℓ.1))).det / T.det) := by
    intro c k hk
    exact dif_pos hk
  -- x on a free column
  have hxfree : ∀ (c : Fin n → ℚ) (k : Fin n), ¬ p k → x c k 0 = c k := by
    intro c k hk
    exact dif_neg hk
  have hnf : ∀ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, ¬ p (E ℓ.1) := by
    intro ℓ h
    have h' : ((E.symm (E ℓ.1) : Fin n) : ℕ) < r := h
    rw [Equiv.symm_apply_apply] at h'
    exact absurd h' (not_lt.mpr ℓ.2)
  -- reindex the pivot columns
  have hsum_piv : ∀ f : Fin n → ℚ,
      ∑ k ∈ Finset.univ.filter p, f k = ∑ t : Fin r, f (E (Fin.castLE hrn t)) := by
    intro f
    have hfilter : Finset.univ.filter p = (Finset.univ : Finset (Fin r)).image (fun t => E (Fin.castLE hrn t)) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · intro ⟨_, hk⟩
        refine ⟨⟨E.symm k, hk⟩, Finset.mem_univ _, ?_⟩
        rw [show (Fin.castLE hrn ⟨E.symm k, hk⟩ : Fin n) = E.symm k from Fin.ext (by rw [Fin.coe_castLE])]
        exact Equiv.apply_symm_apply E k
      · rintro ⟨t, _, rfl⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        show ((E.symm (E (Fin.castLE hrn t)) : Fin n) : ℕ) < r
        rw [Equiv.symm_apply_apply]
        exact t.isLt
    rw [hfilter, Finset.sum_image]
    intro t1 _ t2 _ h
    exact Fin.castLE_injective hrn (E.injective h)
  -- reindex the free columns
  have hsum_free : ∀ f : Fin n → ℚ,
      ∑ k ∈ Finset.univ.filter (fun k => ¬ p k), f k
        = ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, f (E ℓ.1) := by
    intro f
    have hfilter : Finset.univ.filter (fun k => ¬ p k)
        = (Finset.univ : Finset {ℓ : Fin n // r ≤ (ℓ : ℕ)}).image (fun ℓ => E ℓ.1) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · intro ⟨_, hk⟩
        exact ⟨⟨E.symm k, not_lt.mp hk⟩, Finset.mem_univ _, Equiv.apply_symm_apply E k⟩
      · rintro ⟨ℓ, _, rfl⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        show ¬ ((E.symm (E ℓ.1) : Fin n) : ℕ) < r
        rw [Equiv.symm_apply_apply]
        exact not_lt.mpr ℓ.2
    rw [hfilter, Finset.sum_image]
    intro ℓ1 _ ℓ2 _ h
    exact Subtype.ext (E.injective h)
  -- the pivot part of the forward identity
  have hPiv : ∀ (c : Fin n → ℚ) (a : Fin r),
      ∑ t : Fin r, T a t * x c (E (Fin.castLE hrn t)) 0
        = V a 0 - ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, U a (E ℓ.1) * c (E ℓ.1) := by
    intro c a
    have h1 : ∀ t : Fin r, T a t * x c (E (Fin.castLE hrn t)) 0
        = T a t * ((T.updateCol t (fun s => V s 0)).det / T.det)
          + ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, T a t *
              (c (E ℓ.1) * (-(T.updateCol t (fun s => U s (E ℓ.1))).det / T.det)) := by
      intro t
      rw [hxpiv, mul_add, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_add_distrib]
    have hV : ∑ t : Fin r, T a t * ((T.updateCol t (fun s => V s 0)).det / T.det) = V a 0 :=
      hcramer_apply (fun s => V s 0) a
    have hU : ∑ t : Fin r, ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, T a t *
          (c (E ℓ.1) * (-(T.updateCol t (fun s => U s (E ℓ.1))).det / T.det))
        = -∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, U a (E ℓ.1) * c (E ℓ.1) := by
      have hinner : ∀ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)},
          ∑ t : Fin r, T a t * (c (E ℓ.1) * (-(T.updateCol t (fun s => U s (E ℓ.1))).det / T.det))
            = -(U a (E ℓ.1) * c (E ℓ.1)) := by
        intro ℓ
        have h := hcramer_apply (fun s => U s (E ℓ.1)) a
        calc ∑ t : Fin r, T a t * (c (E ℓ.1) * (-(T.updateCol t (fun s => U s (E ℓ.1))).det / T.det))
            = c (E ℓ.1) * ∑ t : Fin r, -(T a t * ((T.updateCol t (fun s => U s (E ℓ.1))).det / T.det)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro t _
              ring
          _ = c (E ℓ.1) * (-U a (E ℓ.1)) := by
              rw [Finset.sum_neg_distrib, h]
          _ = -(U a (E ℓ.1) * c (E ℓ.1)) := by ring
      rw [Finset.sum_comm]
      rw [show ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, ∑ t : Fin r, T a t *
            (c (E ℓ.1) * (-(T.updateCol t (fun s => U s (E ℓ.1))).det / T.det))
          = ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, -(U a (E ℓ.1) * c (E ℓ.1)) from
        Finset.sum_congr rfl (fun ℓ _ => hinner ℓ)]
      rw [Finset.sum_neg_distrib]
    rw [hV, hU]
    ring
  constructor
  · intro c
    ext a b
    have hb : b = 0 := Subsingleton.elim b 0
    rw [hb, Matrix.mul_apply]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) p
      (fun k => U a k * x c k 0)
    rw [hsum_piv (fun k => U a k * x c k 0), hsum_free (fun k => U a k * x c k 0)] at hsplit
    have hf : ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, U a (E ℓ.1) * x c (E ℓ.1) 0
        = ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, U a (E ℓ.1) * c (E ℓ.1) := by
      apply Finset.sum_congr rfl
      intro ℓ _
      rw [hxfree c (E ℓ.1) (hnf ℓ)]
    rw [hf] at hsplit
    have hUsum : ∑ t : Fin r, U a (E (Fin.castLE hrn t)) * x c (E (Fin.castLE hrn t)) 0
        = ∑ t : Fin r, T a t * x c (E (Fin.castLE hrn t)) 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hTE]
    rw [← hsplit, hUsum, hPiv c a]
    ring
  · intro D hD
    refine ⟨fun k => D k 0, ?_⟩
    -- D on the pivot columns solves T *ᵥ z = V - U_free * D_free
    have hDsys : ∀ a : Fin r, ∑ t : Fin r, T a t * D (E (Fin.castLE hrn t)) 0
        = V a 0 - ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, U a (E ℓ.1) * D (E ℓ.1) 0 := by
      intro a
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) p
        (fun k => U a k * D k 0)
      rw [hsum_piv (fun k => U a k * D k 0), hsum_free (fun k => U a k * D k 0)] at hsplit
      have hsum_eq : ∑ k : Fin n, U a k * D k 0 = V a 0 := by
        rw [show (∑ k : Fin n, U a k * D k 0) = (U * D) a 0 from by
          simp [Matrix.mul_apply, Fin.sum_univ_one]]
        exact congrFun (congrFun hD a) 0
      have hAB : ∑ t : Fin r, T a t * D (E (Fin.castLE hrn t)) 0
          + ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, U a (E ℓ.1) * D (E ℓ.1) 0 = V a 0 := by
        rw [← hsum_eq, ← hsplit]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun t _ => by rw [hTE])) rfl
      linarith
    -- x on the pivot columns solves the same system
    have hXsys : ∀ a : Fin r, ∑ t : Fin r, T a t * x (fun k => D k 0) (E (Fin.castLE hrn t)) 0
        = V a 0 - ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, U a (E ℓ.1) * D (E ℓ.1) 0 :=
      fun a => hPiv (fun k => D k 0) a
    -- hence the pivot parts agree
    have hkey : ∀ t : Fin r,
        D (E (Fin.castLE hrn t)) 0 = x (fun k => D k 0) (E (Fin.castLE hrn t)) 0 := by
      have hz : (fun t : Fin r => D (E (Fin.castLE hrn t)) 0
          - x (fun k => D k 0) (E (Fin.castLE hrn t)) 0) = 0 := by
        have hmv : T *ᵥ (fun t : Fin r => D (E (Fin.castLE hrn t)) 0
              - x (fun k => D k 0) (E (Fin.castLE hrn t)) 0) = 0 := by
          funext a
          rw [show (T *ᵥ (fun t : Fin r => D (E (Fin.castLE hrn t)) 0
              - x (fun k => D k 0) (E (Fin.castLE hrn t)) 0)) a
              = ∑ t : Fin r, T a t * (D (E (Fin.castLE hrn t)) 0
                - x (fun k => D k 0) (E (Fin.castLE hrn t)) 0) from by
            simp [Matrix.mulVec, dotProduct]]
          rw [show (∑ t : Fin r, T a t * (D (E (Fin.castLE hrn t)) 0
              - x (fun k => D k 0) (E (Fin.castLE hrn t)) 0))
              = ∑ t : Fin r, T a t * D (E (Fin.castLE hrn t)) 0
                - ∑ t : Fin r, T a t * x (fun k => D k 0) (E (Fin.castLE hrn t)) 0 from by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro t _
            ring]
          rw [hDsys a, hXsys a, sub_self]
          rfl
        exact Matrix.eq_zero_of_mulVec_eq_zero hT hmv
      intro t
      have h := congrFun hz t
      exact sub_eq_zero.mp (by simpa using h)
    ext k b
    have hb : b = 0 := Subsingleton.elim b 0
    rw [hb]
    by_cases hk : p k
    · have hEk : E (Fin.castLE hrn ⟨E.symm k, hk⟩) = k := by
        rw [show (Fin.castLE hrn ⟨E.symm k, hk⟩ : Fin n) = E.symm k from Fin.ext (by rw [Fin.coe_castLE])]
        exact Equiv.apply_symm_apply E k
      have hkk := hkey ⟨E.symm k, hk⟩
      rw [hEk] at hkk
      exact hkk
    · rw [hxfree (fun k => D k 0) k hk]

/-! ## 7.16–7.17 Parametric solution form -/

/-- 7.16 Theorem: for `U` of size `r × n` with `r < n` and non-vanishing
`r`-minor `T` (on the columns `j 0, …, j (r-1)`): (1) the `C` with free
parameters `c_{j_{r+1}}, …, c_{j_n}` satisfies `U C = V`; (2) every solution
`D` of `U D = V` has that form.

**Encoding correction.** The book indexes the free parameters by the columns
outside the chosen `r` columns, so the parametric solution is a function
`x : (Fin n → ℚ) → Fin n → ℚ` of the parameter vector `c`, not a map indexed
by `Fin n` alone: for `k < r` (i.e. at the pivot `j k`)
`x c (j k) = det(T{k,V})/det T + ∑_ℓ c (j ℓ) (-det(T{k,u_{j ℓ}})/det T)`,
and `x c i = c i` for the remaining (free) `i`. Here `j` is packaged as the
permutation `E` of `Fin n`. The param of `U * x c = V` below is the column
`Matrix (Fin n) (Fin 1)` form of the book. -/
theorem parametric_solution {n r : ℕ} (hrn : r < n) (U : Matrix (Fin r) (Fin n) ℚ)
    (V : Matrix (Fin r) (Fin 1) ℚ) (j : Fin n → Fin n) (hj : Function.Injective j)
    (hT : (U.submatrix id (fun t => j (Fin.castLE hrn.le t))).det ≠ 0) :
    let T : Matrix (Fin r) (Fin r) ℚ := U.submatrix id (fun t => j (Fin.castLE hrn.le t))
    let E : Fin n ≃ Fin n := Equiv.ofBijective j hj.bijective_of_finite
    let x : (Fin n → ℚ) → Matrix (Fin n) (Fin 1) ℚ := fun (c : Fin n → ℚ) (k : Fin n) (_ : Fin 1) =>
      if h : ((E.symm k : Fin n) : ℕ) < r then
        (T.updateCol ⟨E.symm k, h⟩ (fun s => V s 0)).det / T.det +
          ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, c (E ℓ.1) *
            (-(T.updateCol ⟨E.symm k, h⟩ (fun s => U s (E ℓ.1))).det / T.det)
      else c k
    (∀ c : Fin n → ℚ, U * x c = V) ∧
      (∀ D : Matrix (Fin n) (Fin 1) ℚ, U * D = V → ∃ c : Fin n → ℚ, D = x c) := by
  exact parametric_solution_aux hrn.le U V j hj hT

/-- 7.17 Theorem: the unified formula for all solutions of `U X = V` when
`r ≤ n`: `x_{j_k} = det(T{k,V})/det(T) + ∑_{r<ℓ≤n} c_{j_ℓ} (-det(T{k,u_{j_ℓ}})/det(T))`
for `k ≤ r`, and `x_{j_k} = c_{j_k}` for `k > r`, with `c_{j_{r+1}}, …, c_{j_n}`
arbitrary.

**Encoding correction.** As for 7.16, the parameters `c` are indexed by the
free columns, so the solution is `x : (Fin n → ℚ) → Fin n → ℚ` (column form
below), with `x c i = c i` on the free indices and the Cramer expression on
the pivots. -/
theorem unified_solution_formula {n r : ℕ} (hrn : r ≤ n) (U : Matrix (Fin r) (Fin n) ℚ)
    (V : Matrix (Fin r) (Fin 1) ℚ) (j : Fin n → Fin n) (hj : Function.Injective j)
    (hT : (U.submatrix id (fun t => j (Fin.castLE hrn t))).det ≠ 0) :
    let T : Matrix (Fin r) (Fin r) ℚ := U.submatrix id (fun t => j (Fin.castLE hrn t))
    let E : Fin n ≃ Fin n := Equiv.ofBijective j hj.bijective_of_finite
    let x : (Fin n → ℚ) → Matrix (Fin n) (Fin 1) ℚ := fun (c : Fin n → ℚ) (k : Fin n) (_ : Fin 1) =>
      if h : ((E.symm k : Fin n) : ℕ) < r then
        (T.updateCol ⟨E.symm k, h⟩ (fun s => V s 0)).det / T.det +
          ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, c (E ℓ.1) *
            (-(T.updateCol ⟨E.symm k, h⟩ (fun s => U s (E ℓ.1))).det / T.det)
      else c k
    ∀ D : Matrix (Fin n) (Fin 1) ℚ, U * D = V ↔ ∃ c : Fin n → ℚ, D = x c := by
  intro T E x D
  constructor
  · exact (parametric_solution_aux hrn U V j hj hT).2 D
  · rintro ⟨c, rfl⟩
    exact (parametric_solution_aux hrn U V j hj hT).1 c

/-! ## 7.18 Final summary -/

/-- 7.18 Theorem: with `A` of maximal minor size `r` and `G = [A, B]` of
maximal minor size `s`, either `s = r` or `s > r`; `s > r` iff unsolvable;
`s = r` iff solvable (unique iff `r = n`); and when `s = r` the complete
solution formula is given through `U X = V` with `U` the `r × n` submatrix of
`A` on the rows `i₁, …, iᵣ`, `V` the corresponding rows of `B`.

**Encoding correction.** As in 7.16/7.17 the free parameters are indexed by
the free columns, so the parametric clause takes `j` as a permutation
`e : Fin n ≃ Fin n` of the columns (an injective self-map of `Fin n` is such a
permutation), and the solution is the map `x` of `unified_solution_formula`. -/
theorem final_summary (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ) (hrn : maxMinorSize A ≤ n) :
    let r := maxMinorSize A
    let s := maxMinorSize (augmentedColumn A B)
    (s = r ∨ r < s) ∧
      ((∃ X : Matrix (Fin n) (Fin 1) ℚ,
          A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ))) ↔ s = r) ∧
      (s = r →
        (r = n ↔ ∃! X : Matrix (Fin n) (Fin 1) ℚ,
          A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ)))) ∧
      (∀ (i : Fin r → Fin m) (e : Fin n ≃ Fin n),
        Function.Injective i →
          let U : Matrix (Fin r) (Fin n) ℚ :=
            (submatrixSel r n A i (fun t => t)).map (fun x => (x : ℚ))
          let V : Matrix (Fin r) (Fin 1) ℚ :=
            (submatrixSel r 1 B i (fun _ => 0)).map (fun x => (x : ℚ))
          let T : Matrix (Fin r) (Fin r) ℚ := U.submatrix id (fun t => e (Fin.castLE hrn t))
          T.det ≠ 0 →
            ∀ D : Matrix (Fin n) (Fin 1) ℚ, U * D = V ↔ ∃ c : Fin n → ℚ,
              D = fun (k : Fin n) (_ : Fin 1) =>
                if h : ((e.symm k : Fin n) : ℕ) < r then
                  (T.updateCol ⟨e.symm k, h⟩ (fun t => V t 0)).det / T.det +
                    ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, c (e ℓ.1) *
                      (-(T.updateCol ⟨e.symm k, h⟩ (fun t => U t (e ℓ.1))).det / T.det)
                else c k) := by
  classical
  intro r s
  have hrA : HasNonzeroMinor A r := hasNonzeroMinor_of_le_rank A (le_of_eq (maxMinorSize_eq_rank A))
  have hrle : r ≤ s := by
    have h1 : r ≤ (A.map (fun x => (x : ℚ))).rank := le_of_eq (maxMinorSize_eq_rank A)
    have h2 : (A.map (fun x => (x : ℚ))).rank ≤
        ((augmentedColumn A B).map (fun x => (x : ℚ))).rank := by
      rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
      apply Submodule.finrank_mono
      apply Submodule.span_mono
      rintro v ⟨jj, rfl⟩
      exact ⟨Fin.castSucc jj, by rw [aug_colG_left]⟩
    have h3 : ((augmentedColumn A B).map (fun x => (x : ℚ))).rank = s :=
      (maxMinorSize_eq_rank _).symm
    omega
  have hnotG : s = r → ¬ HasNonzeroMinor (augmentedColumn A B) (r + 1) := by
    intro hs hc
    have h1 : r + 1 ≤ ((augmentedColumn A B).map (fun x => (x : ℚ))).rank :=
      le_rank_of_hasNonzeroMinor _ hc
    have h3 : ((augmentedColumn A B).map (fun x => (x : ℚ))).rank = s :=
      (maxMinorSize_eq_rank _).symm
    have h5 : r + 1 ≤ r := by omega
    omega
  refine ⟨hrle.eq_or_lt.elim (fun h => Or.inl h.symm) Or.inr, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨X, hX⟩
      have h := augmented_rank_le A B X hX
      have h2 : ((augmentedColumn A B).map (fun x => (x : ℚ))).rank = s :=
        (maxMinorSize_eq_rank _).symm
      have h3 : (A.map (fun x => (x : ℚ))).rank = r := (maxMinorSize_eq_rank A).symm
      omega
    · intro hs
      exact solvable_of_no_augmented_minor m n r A B hrA (hnotG hs)
  · intro hs
    constructor
    · intro hrn'
      obtain ⟨X, hX⟩ := solvable_of_no_augmented_minor m n r A B hrA (hnotG hs)
      exact ⟨X, hX, fun Y hY =>
        (solution_unique_of_max_minor m n A B ⟨X, hX⟩).2 hrn' Y X hY hX⟩
    · rintro ⟨X, hX, huniq⟩
      by_contra hrn'
      obtain ⟨X', Y', hne, hX', hY'⟩ :=
        (solution_unique_of_max_minor m n A B ⟨X, hX⟩).1 (by omega)
      exact hne ((huniq X' hX').trans (huniq Y' hY').symm)
  · intro i e hi U V T hT D
    have hp := unified_solution_formula hrn U V e e.injective hT D
    have hE : Equiv.ofBijective (e : Fin n → Fin n) (Equiv.injective e).bijective_of_finite
        = e := by
      ext q
      rw [Equiv.ofBijective_apply]
    convert hp using 2
    · rw [hE]

/-- 7.18 Theorem, part (5) (solution-set equivalence): suppose `A` has a
non-vanishing `r`-minor on the rows `i` (with columns selected by the
permutation `e`) and the augmented matrix `G = [A, B]` has no non-vanishing
`(r+1)`-minor. Then `U X = V` has solutions and the solutions of `A X = B`
are exactly the solutions of `U X = V` (and hence given by the parametric
formula of 7.17). -/
theorem final_summary_solution_equiv (m n r : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin 1) ℤ) (hrn : r ≤ n)
    (i : Fin r → Fin m) (e : Fin n ≃ Fin n) (hi : Function.Injective i)
    (hG : ¬ HasNonzeroMinor (augmentedColumn A B) (r + 1)) :
    let U : Matrix (Fin r) (Fin n) ℚ :=
      (submatrixSel r n A i (fun t => t)).map (fun x => (x : ℚ))
    let V : Matrix (Fin r) (Fin 1) ℚ :=
      (submatrixSel r 1 B i (fun _ => 0)).map (fun x => (x : ℚ))
    let T : Matrix (Fin r) (Fin r) ℚ := U.submatrix id (fun t => e (Fin.castLE hrn t))
    T.det ≠ 0 →
      (∃ X : Matrix (Fin n) (Fin 1) ℚ, U * X = V) ∧
      (∀ D : Matrix (Fin n) (Fin 1) ℚ,
        A.map (fun x => (x : ℚ)) * D = B.map (fun x => (x : ℚ)) ↔ U * D = V) ∧
      (∀ D : Matrix (Fin n) (Fin 1) ℚ,
        A.map (fun x => (x : ℚ)) * D = B.map (fun x => (x : ℚ)) ↔
          ∃ c : Fin n → ℚ, D = fun (k : Fin n) (_ : Fin 1) =>
            if h : ((e.symm k : Fin n) : ℕ) < r then
              (T.updateCol ⟨e.symm k, h⟩ (fun t => V t 0)).det / T.det +
                ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, c (e ℓ.1) *
                  (-(T.updateCol ⟨e.symm k, h⟩ (fun t => U t (e ℓ.1))).det / T.det)
            else c k) := by
  classical
  intro U V T hT
  have hbridge : ∀ D : Matrix (Fin n) (Fin 1) ℚ,
      A.map (fun x => (x : ℚ)) * D = B.map (fun x => (x : ℚ)) ↔ U * D = V := by
    intro D
    constructor
    · intro hD
      ext a b
      have hb : b = 0 := Subsingleton.elim b 0
      subst hb
      have h := congrArg (fun M : Matrix (Fin m) (Fin 1) ℚ => M (i a) 0) hD
      simpa [Matrix.mul_apply, U, V, submatrixSel] using h
    · intro hUD
      have hminor : ∀ (rows' : Fin (r + 1) → Fin m) (cols' : Fin (r + 1) → Fin (n + 1)),
          Function.Injective rows' → Function.Injective cols' →
          (((augmentedColumn A B).map (fun x => (x : ℚ))).submatrix rows' cols').det = 0 := by
        intro rows' cols' hri' hci'
        by_contra hne
        apply hG
        refine ⟨rows', cols', hri', hci', ?_⟩
        have hentry : submatrixSel (r + 1) (r + 1) (augmentedColumn A B) rows' cols' =
            (augmentedColumn A B).submatrix rows' cols' := rfl
        have hdet : det (r + 1) ((augmentedColumn A B).submatrix rows' cols') =
            ((augmentedColumn A B).submatrix rows' cols').det := det_eq_mathlib _ _
        rw [hentry, hdet]
        have hmap : ((augmentedColumn A B).map (fun x => (x : ℚ))).submatrix rows' cols' =
            ((augmentedColumn A B).submatrix rows' cols').map (fun x => (x : ℚ)) := rfl
        rw [hmap, ← Int.cast_det] at hne
        exact_mod_cast hne
      have hjG : Function.Injective
          (fun t => Fin.castLE (Nat.le_add_right n 1) (e (Fin.castLE hrn t)) : Fin r → Fin (n + 1)) := by
        intro a b hab
        exact Fin.castLE_injective hrn (e.injective (Fin.castLE_injective _ hab))
      have hGT : ((augmentedColumn A B).map (fun x => (x : ℚ))).submatrix i
          (fun t => Fin.castLE (Nat.le_add_right n 1) (e (Fin.castLE hrn t))) = T := by
        ext a b
        exact congrArg (fun z : ℤ => (z : ℚ))
          (augmentedColumn_castLE A B (i a) (e (Fin.castLE hrn b)))
      have hdetsub : (((augmentedColumn A B).map (fun x => (x : ℚ))).submatrix i
          (fun t => Fin.castLE (Nat.le_add_right n 1) (e (Fin.castLE hrn t)))).det ≠ 0 := by
        rw [hGT]
        exact hT
      ext p b
      have hb : b = 0 := Subsingleton.elim b 0
      subst hb
      obtain ⟨d, hd⟩ := row_mem_span_of_forall_minor_eq_zero
        ((augmentedColumn A B).map (fun x => (x : ℚ))) hminor i _ hi hjG hdetsub p
      have hArow : ∀ k : Fin n, (A p k : ℚ) =
          ∑ s : Fin r, d s * (A (i s) k : ℚ) := by
        intro k
        simpa only [Matrix.map_apply, augmentedColumn_castLE] using
          hd (Fin.castLE (Nat.le_add_right n 1) k)
      have hBrow : (B p 0 : ℚ) = ∑ s : Fin r, d s * (B (i s) 0 : ℚ) := by
        have hGlast : ∀ q : Fin m, augmentedColumn A B q (Fin.last n) = B q 0 := by
          intro q
          simp only [augmentedColumn, Matrix.submatrix_apply, id_eq]
          rw [finSumFinEquiv_symm_last']
          rfl
        simpa only [Matrix.map_apply, hGlast] using hd (Fin.last n)
      have hUrow : ∀ s : Fin r, ∑ k : Fin n, (A (i s) k : ℚ) * D k 0 = (B (i s) 0 : ℚ) := by
        intro s
        have h := congrArg (fun M : Matrix (Fin r) (Fin 1) ℚ => M s 0) hUD
        simpa [Matrix.mul_apply, U, V, submatrixSel] using h
      calc (A.map (fun x => (x : ℚ)) * D) p 0
          = ∑ k : Fin n, (A p k : ℚ) * D k 0 := by rw [Matrix.mul_apply]; rfl
        _ = ∑ k : Fin n, (∑ s : Fin r, d s * (A (i s) k : ℚ)) * D k 0 := by
            apply Finset.sum_congr rfl
            intro k _
            rw [hArow k]
        _ = ∑ k : Fin n, ∑ s : Fin r, d s * (A (i s) k : ℚ) * D k 0 := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.sum_mul]
        _ = ∑ s : Fin r, ∑ k : Fin n, d s * (A (i s) k : ℚ) * D k 0 := Finset.sum_comm
        _ = ∑ s : Fin r, d s * (∑ k : Fin n, (A (i s) k : ℚ) * D k 0) := by
            apply Finset.sum_congr rfl
            intro s _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
        _ = ∑ s : Fin r, d s * (B (i s) 0 : ℚ) := by
            apply Finset.sum_congr rfl
            intro s _
            rw [hUrow s]
        _ = (B p 0 : ℚ) := by rw [hBrow]
        _ = (B.map (fun x => (x : ℚ))) p 0 := rfl
  have hparam : ∀ D : Matrix (Fin n) (Fin 1) ℚ, U * D = V ↔ ∃ c : Fin n → ℚ,
      D = fun (k : Fin n) (_ : Fin 1) =>
        if h : ((e.symm k : Fin n) : ℕ) < r then
          (T.updateCol ⟨e.symm k, h⟩ (fun t => V t 0)).det / T.det +
            ∑ ℓ : {ℓ : Fin n // r ≤ (ℓ : ℕ)}, c (e ℓ.1) *
              (-(T.updateCol ⟨e.symm k, h⟩ (fun t => U t (e ℓ.1))).det / T.det)
        else c k := by
    intro D
    have hp := unified_solution_formula hrn U V e e.injective hT D
    have hE : Equiv.ofBijective (e : Fin n → Fin n) (Equiv.injective e).bijective_of_finite
        = e := by
      ext q
      rw [Equiv.ofBijective_apply]
    convert hp using 2
    · rw [hE]
  refine ⟨?_, fun D => hbridge D, fun D => (hbridge D).trans (hparam D)⟩
  exact ⟨_, (hparam _).mpr ⟨0, rfl⟩⟩

end Det
