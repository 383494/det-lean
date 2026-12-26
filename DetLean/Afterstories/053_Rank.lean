import DetLean.Prelude
import DetLean.Matrix.Basic
import DetLean.Determinant.Definition
import Mathlib.Tactic

/-!
# Rank, row-echelon forms and systems of linear equations

Solvability of `AX = B` in terms of maximal nonzero minors, the rank of a matrix,
row-echelon forms (REF, SREF, RREF) with their pivots, and the uniqueness of the
reduced row-echelon form.
-/

namespace Det

open Matrix

/-! ## Auxiliary notions -/

/-- The `m × (n + t)` matrix `[A, B]` obtained by putting `B` to the right of `A`. -/
def blockConcat {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin t) ℚ) :
    Matrix (Fin m) (Fin (n + t)) ℚ :=
  (Matrix.fromCols A B).submatrix id (finSumFinEquiv.symm)

/-- The system `A X = B` has a solution `X`. -/
def eqSystem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin 1) ℚ) : Prop :=
  ∃ X : Matrix (Fin n) (Fin 1) ℚ, A * X = B

/-- Add `s` times row `p` to row `q`. -/
def rowAddSub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (p q : Fin m) (s : ℚ) :
    Matrix (Fin m) (Fin n) ℚ :=
  A.updateRow q (fun j => A q j + s * A p j)

/-- Multiply row `q` by `s`. -/
def rowMulSub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (q : Fin m) (s : ℚ) :
    Matrix (Fin m) (Fin n) ℚ :=
  A.updateRow q (fun j => s * A q j)

/-- The `r × r` submatrix on the rows `rows` and the columns `cols`. -/
private def minorMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ)
    (rows : Fin r → Fin m) (cols : Fin r → Fin n) : Matrix (Fin r) (Fin r) ℚ :=
  A.submatrix rows cols

/-- `A` has an `r × r` submatrix with nonzero determinant. -/
private def HasNonzeroMinor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) : Prop :=
  ∃ rows : Fin r → Fin m, ∃ cols : Fin r → Fin n,
    Function.Injective rows ∧ Function.Injective cols ∧ (minorMatrix A r rows cols).det ≠ 0

/-- Reachability by finitely many row additions. -/
private inductive RowAddReach {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℚ → Matrix (Fin m) (Fin n) ℚ → Prop
  | refl (A : Matrix (Fin m) (Fin n) ℚ) : RowAddReach A A
  | step {A B : Matrix (Fin m) (Fin n) ℚ} (h : RowAddReach A B)
      (p q : Fin m) (s : ℚ) (hpq : p ≠ q) :
      RowAddReach A (B.updateRow q (fun j => B q j + s * B p j))

private lemma RowAddReach.trans {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) ℚ}
    (h1 : RowAddReach A B) (h2 : RowAddReach B C) : RowAddReach A C := by
  induction h2 generalizing A with
  | refl => exact h1
  | step h p q s hpq ih => exact RowAddReach.step (ih h1) p q s hpq

/-- Reachability by finitely many row additions and nonzero row multiplications. -/
private inductive RowOpReach {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℚ → Matrix (Fin m) (Fin n) ℚ → Prop
  | add {A B : Matrix (Fin m) (Fin n) ℚ} (h : RowAddReach A B) : RowOpReach A B
  | mul {A B : Matrix (Fin m) (Fin n) ℚ} (h : RowOpReach A B)
      (q : Fin m) (s : ℚ) (hs : s ≠ 0) :
      RowOpReach A (B.updateRow q (fun j => s * B q j))

/-! ## Rank -/

/-- 3. Definition: the rank of `A` is the unique nonnegative `r` such that `A` has an
`r × r` submatrix of nonzero determinant but none of order `r + 1`; for `A = 0`, `r = 0`
(the `0`-order determinant is `1`). -/
noncomputable def rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  @Nat.findGreatest (fun r => HasNonzeroMinor A r) (Classical.decPred _) (min m n)
private lemma minorMatrix_transpose {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (rows : Fin r → Fin n) (cols : Fin r → Fin m) :
    minorMatrix Aᵀ r rows cols = (minorMatrix A r cols rows)ᵀ := by
  ext i j
  simp [minorMatrix]

private lemma hasNonzeroMinor_transpose {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    HasNonzeroMinor Aᵀ r ↔ HasNonzeroMinor A r := by
  constructor
  · rintro ⟨rows, cols, hr, hc, hdet⟩
    refine ⟨cols, rows, hc, hr, ?_⟩
    rw [minorMatrix_transpose, Matrix.det_transpose] at hdet
    exact hdet
  · rintro ⟨rows, cols, hr, hc, hdet⟩
    refine ⟨cols, rows, hc, hr, ?_⟩
    rw [minorMatrix_transpose, Matrix.det_transpose]
    exact hdet

private lemma finrank_span_eq {R M : Type*} [Field R] [AddCommGroup M] [Module R M]
    (s : Submodule R M) : Set.finrank R (s : Set M) = Module.finrank R s := by
  unfold Set.finrank
  rw [Submodule.span_eq]

private lemma hasNonzeroMinor_of_le_finrank {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (h : r ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col))) :
    HasNonzeroMinor A r := by
  classical
  -- a basis of the column span, consisting of columns of `A`
  obtain ⟨b, hb_mem, hb_card, hb_span, hb_ind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range A.col)
  -- pick `r` columns among the basis columns
  obtain ⟨c, hc_sub, hc_card⟩ :=
    Finset.exists_subset_card_eq (s := b) (n := r) (h.trans_eq hb_card.symm)
  have hc_ind : LinearIndependent ℚ ((↑) : c → Fin m → ℚ) :=
    (hb_ind.mono (Finset.coe_subset.mpr hc_sub)).linearIndependent
  -- indices of the chosen columns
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
  -- rows of `C` span everything
  have hrowtop : Submodule.span ℚ (Set.range C.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hCrank,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  -- extract `r` independent rows
  obtain ⟨t, ht_sub, ht_card, ht_span, ht_ind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℚ (Set.range C.row)
  rw [hrowtop] at ht_card
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at ht_card
  set et : Fin r ≃ {v // v ∈ t} := (Finset.equivFinOfCardEq ht_card).symm with het
  -- choose preimages of the rows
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
  -- rows of the submatrix are linearly independent
  have hsub : minorMatrix A r rows cols = C.submatrix rows id := by
    rw [hC]
    simp [minorMatrix, submatrix_submatrix]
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

private lemma det_ne_zero_of_rank_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ)
    (h : M.rank = N) : M.det ≠ 0 := by
  classical
  have hspan : Submodule.span ℚ (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, h, Module.finrank_fintype_fun_eq_card]
    simp
  have hli : LinearIndependent ℚ M.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, finrank_top,
      Module.finrank_fintype_fun_eq_card]
  have hunit : IsUnit M := Matrix.linearIndependent_cols_iff_isUnit.mp hli
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

private lemma det_eq_zero_of_rank_lt {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ)
    (h : M.rank < N) : M.det = 0 := by
  classical
  by_contra hdet
  have hli : LinearIndependent ℚ M.col := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hrank : M.rank = N := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  omega


private lemma rank_finrank_span {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    rank A = Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) := by
  classical
  have h1 : ∀ r, HasNonzeroMinor A r → r ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) := by
    intro r h
    obtain ⟨rows, cols, hri, hci, hdet⟩ := h
    have hD : LinearIndependent ℚ ((minorMatrix A r rows cols).col) :=
      Matrix.linearIndependent_cols_of_det_ne_zero hdet
    have hli : LinearIndependent ℚ (fun j : Fin r => A.col (cols j)) := by
      rw [Fintype.linearIndependent_iff] at hD ⊢
      intro g hsum
      apply hD g
      ext i
      have := congrArg (fun v : Fin m → ℚ => v (rows i)) hsum
      simpa [minorMatrix, Matrix.col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hsub : Set.range (fun j : Fin r => A.col (cols j)) ⊆
        (Submodule.span ℚ (Set.range A.col) : Set (Fin m → ℚ)) := by
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨cols j, rfl⟩
    have hcard : Fintype.card (Fin r) = Set.finrank ℚ (Set.range (fun j : Fin r => A.col (cols j))) :=
      linearIndependent_iff_card_eq_finrank_span.mp hli
    have hle : Set.finrank ℚ (Set.range (fun j : Fin r => A.col (cols j))) ≤
        Set.finrank ℚ (Submodule.span ℚ (Set.range A.col) : Set (Fin m → ℚ)) :=
      Set.finrank_mono hsub
    have h5 := finrank_span_eq (Submodule.span ℚ (Set.range A.col))
    simp only [Fintype.card_fin] at hcard
    omega
  have h2 : HasNonzeroMinor A (Module.finrank ℚ (Submodule.span ℚ (Set.range A.col))) :=
    hasNonzeroMinor_of_le_finrank A (le_refl _)
  have hN : Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) ≤ min m n := by
    have hle2 : Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) ≤ n := by
      have h7 := finrank_range_le_card (R := ℚ) (b := A.col)
      simp only [Fintype.card_fin] at h7
      exact h7
    have hle1 : Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) ≤ m := by
      have h6 : Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) ≤
          Module.finrank ℚ (⊤ : Submodule ℚ (Fin m → ℚ)) := Submodule.finrank_mono le_top
      simpa using h6
    omega
  have hFR : @Nat.findGreatest (fun r => HasNonzeroMinor A r) (Classical.decPred _) (min m n) ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) := by
    by_cases hz : @Nat.findGreatest (fun r => HasNonzeroMinor A r) (Classical.decPred _) (min m n) = 0
    · exact hz ▸ zero_le _
    · exact h1 _ (Nat.findGreatest_of_ne_zero rfl hz)
  have hRK : Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) ≤
      @Nat.findGreatest (fun r => HasNonzeroMinor A r) (Classical.decPred _) (min m n) := by
    by_contra hcon
    push_neg at hcon
    have hk1 : @Nat.findGreatest (fun r => HasNonzeroMinor A r) (Classical.decPred _) (min m n) + 1 ≤
        min m n := by
      have := @Nat.findGreatest_le (fun r => HasNonzeroMinor A r) (Classical.decPred _) (min m n)
      omega
    have hP : HasNonzeroMinor A
        (@Nat.findGreatest (fun r => HasNonzeroMinor A r) (Classical.decPred _) (min m n) + 1) :=
      hasNonzeroMinor_of_le_finrank A hcon
    have hle : @Nat.findGreatest (fun r => HasNonzeroMinor A r) (Classical.decPred _) (min m n) + 1 ≤
        @Nat.findGreatest (fun r => HasNonzeroMinor A r) (Classical.decPred _) (min m n) :=
      Nat.le_findGreatest hk1 hP
    omega
  unfold rank
  exact Nat.le_antisymm hFR hRK

/-- 4. Theorem: `rank([A, AC]) = rank(A)`. -/
theorem rank_blockConcat_mul (m n t : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (C : Matrix (Fin n) (Fin t) ℚ) :
    rank (blockConcat A (A * C)) = rank A := by
  rw [rank_finrank_span (blockConcat A (A * C)), rank_finrank_span A]
  apply le_antisymm
  · exact Submodule.finrank_mono (by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      cases h : finSumFinEquiv.symm j with
      | inl i =>
        have hvec : (blockConcat A (A * C)).col j = A.col i := by
          funext x
          simp [blockConcat, Matrix.col, h]
        rw [hvec]
        exact Submodule.subset_span ⟨i, rfl⟩
      | inr k =>
        have hvec : (blockConcat A (A * C)).col j = (A * C).col k := by
          funext x
          simp [blockConcat, Matrix.col, h]
        rw [hvec, show (A * C).col k = ∑ i, C i k • A.col i from by
          funext x
          simp only [Matrix.col, Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  · exact Submodule.finrank_mono (by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨finSumFinEquiv (Sum.inl i), ?_⟩
      have hs : (finSumFinEquiv (m := n) (n := t)).symm (finSumFinEquiv (Sum.inl i)) = Sum.inl i :=
        finSumFinEquiv.symm_apply_apply (Sum.inl i)
      have hvec : (blockConcat A (A * C)).col (finSumFinEquiv (Sum.inl i)) = A.col i := by
        funext x
        simp [blockConcat, Matrix.col, hs]
      exact hvec)

/-- 5. Theorem: `rank(A) = rank(Aᵀ)`. -/
theorem rank_transpose (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) :
    rank A = rank Aᵀ := by
  classical
  have h : ∀ r, HasNonzeroMinor Aᵀ r ↔ HasNonzeroMinor A r := fun r => hasNonzeroMinor_transpose A
  unfold rank
  rw [Nat.min_comm n m]
  apply le_antisymm
  · exact Nat.findGreatest_mono_left (P := fun r => HasNonzeroMinor A r)
      (Q := fun r => HasNonzeroMinor Aᵀ r) (fun r => (h r).mpr) _
  · exact Nat.findGreatest_mono_left (P := fun r => HasNonzeroMinor Aᵀ r)
      (Q := fun r => HasNonzeroMinor A r) (fun r => (h r).mp) _

/-- 6. Theorem: `rank(AC) ≤ rank(A)`. -/
theorem rank_mul_le_left (m n t : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (C : Matrix (Fin n) (Fin t) ℚ) :
    rank (A * C) ≤ rank A := by
  rw [rank_finrank_span (A * C), rank_finrank_span A]
  exact Submodule.finrank_mono (by
    rw [← Matrix.range_mulVecLin (A * C), ← Matrix.range_mulVecLin A, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _)

/-- 7. Theorem: `rank(AC) ≤ rank(A)` and `rank(AC) ≤ rank(C)`. -/
theorem rank_mul_le_both (m n t : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (C : Matrix (Fin n) (Fin t) ℚ) :
    rank (A * C) ≤ rank A ∧ rank (A * C) ≤ rank C := by
  constructor
  · exact rank_mul_le_left m n t A C
  · have h1 := rank_mul_le_left t n m Cᵀ Aᵀ
    rw [← Matrix.transpose_mul] at h1
    rw [← rank_transpose (m := n) (n := t) (A := C),
      ← rank_transpose (m := m) (n := t) (A := A * C)] at h1
    exact h1

/-- 8. Theorem: if `det(P) ≠ 0` and `det(Q) ≠ 0`, then `rank(QAP) = rank(A)`. -/
theorem rank_sandwich (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (P : Matrix (Fin n) (Fin n) ℚ) (Q : Matrix (Fin m) (Fin m) ℚ)
    (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) :
    rank (Q * A * P) = rank A := by
  have hbridge : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ), rank A = A.rank := by
    intro m n A
    rw [rank_finrank_span, Matrix.rank_eq_finrank_span_cols]
  rw [hbridge, hbridge A,
    Matrix.rank_mul_eq_left_of_isUnit_det P (Q * A) (isUnit_iff_ne_zero.mpr hP),
    Matrix.rank_mul_eq_right_of_isUnit_det Q A (isUnit_iff_ne_zero.mpr hQ)]

/-- 9. Example: for a matrix `D` that is diagonal on indices `i₁ < ⋯ < i_r` with nonzero
entries there and zero diagonal entries elsewhere (and zero off the diagonal),
`rank(D) = r`. -/
theorem rank_diagonal_example (m n r : ℕ) (D : Matrix (Fin m) (Fin n) ℚ)
    (i : Fin r → Fin m) (hi : StrictMono i) (hin : ∀ k, (i k : ℕ) < n)
    (hoff : ∀ (a : Fin m) (b : Fin n), (a : ℕ) ≠ (b : ℕ) → D a b = 0)
    (hdiag : ∀ k : Fin r, D (i k) ⟨(i k : ℕ), hin k⟩ ≠ 0)
    (hother : ∀ (a : Fin m) (b : Fin n), (a : ℕ) = (b : ℕ) → (∀ k, a ≠ i k) → D a b = 0) :
    rank D = r := by
  classical
  have hP : HasNonzeroMinor D r := by
    refine ⟨i, (fun k => ⟨(i k : ℕ), hin k⟩), hi.injective, ?_, ?_⟩
    · intro a b hab
      have h : (i a : ℕ) = (i b : ℕ) := congrArg (fun x : Fin n => (x : ℕ)) hab
      exact hi.injective (Fin.ext h)
    · have hsub : minorMatrix D r i (fun k => ⟨(i k : ℕ), hin k⟩) =
          Matrix.diagonal (fun k => D (i k) ⟨(i k : ℕ), hin k⟩) := by
        ext a b
        simp only [minorMatrix, Matrix.submatrix_apply, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl]
        · rw [if_neg hab]
          exact hoff (i a) ⟨(i b : ℕ), hin b⟩ (by
            simp only [Fin.val_mk]
            intro h
            exact hab (hi.injective (Fin.ext h)))
      rw [hsub, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun k _ => hdiag k)
  have hmax : ∀ r', r < r' → ¬ HasNonzeroMinor D r' := by
    intro r' hr' h
    obtain ⟨rows, cols, hri, hci, hdet⟩ := h
    have hex : ∀ k : Fin r', ∃ t : Fin r, rows k = i t := by
      intro k
      by_contra hno
      push_neg at hno
      apply hdet
      apply Matrix.det_eq_zero_of_row_eq_zero k
      intro l
      simp only [minorMatrix, Matrix.submatrix_apply]
      by_cases h : ((rows k : Fin m) : ℕ) = ((cols l : Fin n) : ℕ)
      · exact hother _ _ h hno
      · exact hoff _ _ h
    choose t ht using hex
    have htinj : Function.Injective t := by
      intro a b hab
      apply hri
      calc rows a = i (t a) := ht a
        _ = i (t b) := by rw [hab]
        _ = rows b := (ht b).symm
    have hcard := Fintype.card_le_of_injective t htinj
    simp only [Fintype.card_fin] at hcard
    omega
  unfold rank
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : r ≤ m := by simpa using Fintype.card_le_of_injective i hi.injective
    have h2 : r ≤ n := by
      simpa using Fintype.card_le_of_injective (fun k : Fin r => (⟨(i k : ℕ), hin k⟩ : Fin n))
        (fun a b hab => hi.injective (Fin.ext (by simpa using hab)))
    omega
  · intro _
    exact hP
  · intro r' hr' _
    exact hmax r' hr'

/-! ## The Tiānyī symbol and pivots -/

/-- 10. Definition: the Tiānyī symbol is `∞`; `∞ ≠ x`, `∞ > x`, `x < ∞` for every
integer `x`, and `∞ = ∞`. -/
def tianyi : WithTop ℕ := ⊤

/-- 11. Definition: the pivot of row `i` is `∞` when the row is zero, and otherwise
the first column index `kᵢ` with `[A]_{i,kᵢ} ≠ 0` and `[A]_{i,j} = 0` for `j < kᵢ`.
`A` is in row-echelon form (`IsREF`) when for some `r ≤ m` the pivots of the first `r`
rows are finite and strictly increasing, and the pivots of all remaining rows are `∞`. -/
def pivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) : WithTop ℕ :=
  if h : ∃ j : Fin n, A i j ≠ 0 then
    ((Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' (by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) : ℕ)
  else ⊤

/-- `A` is a matrix in row-echelon form (REF): for some `r ≤ m` the pivots of rows
`1, …, r` are finite and strictly increasing, and the pivots of rows above `r` are
`∞`. -/
def IsREF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Prop :=
  ∃ r : ℕ, ∃ hr : r ≤ m,
    (∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤) ∧
    (∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩) ∧
    (∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot A ⟨i, hi⟩ = ⊤)

private lemma pivot_eq_top_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    pivot A i = ⊤ ↔ ∀ j, A i j = 0 := by
  by_cases h : ∃ j : Fin n, A i j ≠ 0
  · rw [pivot, dif_pos h]
    constructor
    · intro hc
      exact absurd hc (by exact_mod_cast WithTop.coe_ne_top)
    · intro hj
      exact absurd (hj h.choose) h.choose_spec
  · rw [pivot, dif_neg h]
    constructor
    · intro _ j
      by_contra hj
      exact h ⟨j, hj⟩
    · intro _; rfl

private def pivotN {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : ℕ) : WithTop ℕ :=
  if h : i < m then pivot A ⟨i, h⟩ else ⊤

private lemma pivotN_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) {i : ℕ} (h : i < m) :
    pivotN A i = pivot A ⟨i, h⟩ := dif_pos h

private lemma IsREF_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    IsREF A ↔ ∃ r ≤ m, (∀ i : Fin m, (i : ℕ) < r → pivotN A i < ⊤) ∧
      (∀ i : Fin m, (i : ℕ) + 1 < r → pivotN A i < pivotN A ((i : ℕ) + 1)) ∧
      (∀ i : Fin m, r ≤ (i : ℕ) → pivotN A i = ⊤) := by
  constructor
  · rintro ⟨r, hr, h1, h2, h3⟩
    refine ⟨r, hr, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [pivotN_of_lt A i.isLt]; exact h1 i hi
    · rw [pivotN_of_lt A i.isLt, pivotN_of_lt A (by omega)]; exact h2 i hi
    · rw [pivotN_of_lt A i.isLt]; exact h3 i hi i.isLt
  · rintro ⟨r, hr, h1, h2, h3⟩
    refine ⟨r, hr, fun i hi => ?_, fun i hi => ?_, fun i hi hm => ?_⟩
    · rw [← pivotN_of_lt A (lt_of_lt_of_le hi hr)]; exact h1 ⟨i, lt_of_lt_of_le hi hr⟩ hi
    · rw [← pivotN_of_lt A (by omega), ← pivotN_of_lt A (by omega)]
      exact h2 ⟨i, by omega⟩ hi
    · rw [← pivotN_of_lt A hm]; exact h3 ⟨i, hm⟩ hi

private lemma IsREF_decide {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    IsREF A ↔
      ((List.range (m + 1)).any fun r => decide (
        (∀ i : Fin m, (i : ℕ) < r → pivotN A i < ⊤) ∧
        (∀ i : Fin m, (i : ℕ) + 1 < r → pivotN A i < pivotN A ((i : ℕ) + 1)) ∧
        (∀ i : Fin m, r ≤ (i : ℕ) → pivotN A i = ⊤))) = true := by
  rw [IsREF_iff]
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, h1, h2, h3⟩; exact ⟨r, by omega, h1, h2, h3⟩
  · rintro ⟨r, hr, h1, h2, h3⟩; exact ⟨r, by omega, h1, h2, h3⟩

private lemma pivot_eq_of_ne_zero_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    {k : Fin n} (hk : A i k ≠ 0) (hlt : ∀ j : Fin n, (j : ℕ) < (k : ℕ) → A i j = 0) :
    pivot A i = (k : WithTop ℕ) := by
  have hp : ∃ j, A i j ≠ 0 := ⟨k, hk⟩
  have hne : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  rw [pivot, dif_pos hp]
  have hmin : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne = k := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    · apply Finset.le_min'
      intro j hj
      rw [Finset.mem_filter] at hj
      by_contra hcon
      push_neg at hcon
      exact hj.2 (hlt j hcon)
  have hcast : (((Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne : ℕ) : WithTop ℕ) =
      ((k : ℕ) : WithTop ℕ) := by rw [hmin]
  simpa using hcast

private lemma pivot_lt_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) {k : Fin n}
    (hk : A i k ≠ 0) (hlt : ∀ j : Fin n, (j : ℕ) < (k : ℕ) → A i j = 0) :
    pivot A i < ⊤ := by
  rw [pivot_eq_of_ne_zero_of_lt A i hk hlt]
  exact WithTop.coe_lt_top _



/-- The row space of `A`: the span of its row vectors. -/
def matrixRowSpan {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (Set.range A.row)

private lemma span_range_update_smul {ι M : Type*} [AddCommGroup M] [Module ℚ M]
    [DecidableEq ι] (v : ι → M) (i : ι) (s : ℚ) (hs : s ≠ 0) :
    Submodule.span ℚ (Set.range (Function.update v i (s • v i))) = Submodule.span ℚ (Set.range v) := by
  have h1 : s • v i ∈ Submodule.span ℚ (Set.range v) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : v i ∈ Submodule.span ℚ (Set.range (Function.update v i (s • v i))) := by
    have h4 : s⁻¹ • (s • v i) ∈ Submodule.span ℚ (Set.range (Function.update v i (s • v i))) :=
      Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, Function.update_self i (s • v i) v⟩)
    rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at h4
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, hj⟩
    by_cases h : j = i
    · subst h
      rw [Function.update_self] at hj
      exact hj ▸ h1
    · rw [Function.update_of_ne h] at hj
      exact hj ▸ Submodule.subset_span ⟨j, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases h : j = i
    · subst h
      exact h2
    · exact Submodule.subset_span ⟨j, Function.update_of_ne h (s • v i) v⟩

private lemma rowSpan_updateRow_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (p q : Fin m) (hpq : p ≠ q) (s : ℚ) :
    matrixRowSpan (A.updateRow q (fun j => A q j + s * A p j)) = matrixRowSpan A := by
  unfold matrixRowSpan
  have hrow : (A.updateRow q (fun j => A q j + s * A p j)).row =
      Function.update A.row q (A.row q + s • A.row p) := by
    funext i j
    by_cases h : i = q
    · subst h
      simp [Matrix.row, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · rw [Matrix.row, Matrix.row, Matrix.updateRow_ne h, Function.update_of_ne h]
  rw [hrow, Submodule.span_range_update_add_smul hpq]


/-! ### leads -/

private lemma exists_ne_zero_of_pivot_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    (h : pivot A i < ⊤) : ∃ j, A i j ≠ 0 := by
  by_contra hc
  push_neg at hc
  exact absurd ((pivot_eq_top_iff A i).mpr hc) h.ne

private noncomputable def leadOf {n : ℕ} (v : Fin n → ℚ) (hv : ∃ j, v j ≠ 0) : Fin n :=
  (Finset.univ.filter (fun j => v j ≠ 0)).min' ⟨hv.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.choose_spec⟩⟩

private lemma exists_ne_zero_of_ne_zero {n : ℕ} {v : Fin n → ℚ} (hv : v ≠ 0) : ∃ j, v j ≠ 0 := by
  by_contra hc
  push_neg at hc
  exact hv (funext fun x => by simpa using hc x)

private lemma leadOf_mem {n : ℕ} (v : Fin n → ℚ) (hv : ∃ j, v j ≠ 0) : v (leadOf v hv) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j => v j ≠ 0)) _)).2

private lemma leadOf_min {n : ℕ} (v : Fin n → ℚ) (hv : ∃ j, v j ≠ 0) {j : Fin n}
    (h : j < leadOf v hv) : v j = 0 := by
  by_contra hc
  have h2 := Finset.min'_le (Finset.univ.filter (fun j => v j ≠ 0)) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
  exact absurd h2 (not_le.mpr h)

private lemma pivot_eq_coe_leadOf {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    (h : pivot A i < ⊤) :
    pivot A i = ((leadOf (A i) (exists_ne_zero_of_pivot_lt A i h) : ℕ) : WithTop ℕ) := by
  have hv := exists_ne_zero_of_pivot_lt A i h
  exact pivot_eq_of_ne_zero_of_lt A i (leadOf_mem _ _) (fun j hj => leadOf_min _ _ hj)

/-! ### vanishing before the pivot -/

private lemma pivot_le_of_ne_zero_early {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    (j : Fin n) (h : A i j ≠ 0) : pivot A i ≤ (j : WithTop ℕ) := by
  have hp : ∃ j, A i j ≠ 0 := ⟨j, h⟩
  rw [pivot, dif_pos hp]
  have hmem : j ∈ Finset.univ.filter (fun j : Fin n => A i j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
  exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ hmem)

private lemma eq_zero_of_lt_pivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    {j : Fin n} (h : (j : WithTop ℕ) < pivot A i) : A i j = 0 := by
  by_contra hc
  exact absurd (pivot_le_of_ne_zero_early A i j hc) (not_le.mpr h)

private lemma pivot_lt_pivot_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) (hr : r ≤ m)
    (hmono : ∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩)
    {i s : ℕ} (his : i < s) (hs : s < r) :
    pivot A ⟨i, lt_of_lt_of_le (lt_trans his hs) hr⟩ < pivot A ⟨s, lt_of_lt_of_le hs hr⟩ := by
  induction s with
  | zero => omega
  | succ s ih =>
    have hs' : s < r := by omega
    by_cases h : i < s
    · exact lt_trans (ih h hs') (hmono s (by omega))
    · have hie : i = s := by omega
      subst hie
      exact hmono i (by omega)

/-! ### pivot columns -/

private noncomputable def kcol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤) (i : Fin r) : Fin n :=
  leadOf (A ⟨i, i.isLt.trans_le hr⟩) (exists_ne_zero_of_pivot_lt _ _ (hpiv i i.isLt))

private lemma pivot_eq_kcol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤) (i : Fin r) :
    pivot A ⟨i, i.isLt.trans_le hr⟩ = ((kcol A r hr hpiv i : ℕ) : WithTop ℕ) :=
  pivot_eq_coe_leadOf A _ (hpiv i i.isLt)

private lemma kcol_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤) (i : Fin r) :
    A ⟨i, i.isLt.trans_le hr⟩ (kcol A r hr hpiv i) ≠ 0 :=
  leadOf_mem _ _

private lemma kcol_strictMono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤)
    (hmono : ∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩) :
    StrictMono (kcol A r hr hpiv) := by
  intro a b hab
  show (kcol A r hr hpiv a : ℕ) < (kcol A r hr hpiv b : ℕ)
  have h := pivot_lt_pivot_of_lt A r hr hmono hab b.isLt
  rw [pivot_eq_kcol A r hr hpiv a, pivot_eq_kcol A r hr hpiv b] at h
  exact_mod_cast h

private lemma eq_zero_of_lt_kcol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤) (i : Fin r) {j : Fin n}
    (h : (j : ℕ) < (kcol A r hr hpiv i : ℕ)) : A ⟨i, i.isLt.trans_le hr⟩ j = 0 := by
  apply eq_zero_of_lt_pivot
  rw [pivot_eq_kcol]
  exact WithTop.coe_lt_coe.mpr h

/-! ### rank bound for REF matrices -/

private lemma exists_least_ne_zero {r : ℕ} (c : Fin r → ℚ) (h : ∃ x, c x ≠ 0) :
    ∃ a : Fin r, c a ≠ 0 ∧ ∀ x : Fin r, x < a → c x = 0 := by
  classical
  set S := Finset.univ.filter (fun x : Fin r => c x ≠ 0) with hS
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  refine ⟨S.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, ?_⟩
  intro x hx
  by_contra hc
  have h2 := Finset.min'_le S x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc⟩)
  exact absurd h2 (not_le.mpr hx)

private lemma pivot_le_pivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) (hr : r ≤ m)
    (hmono : ∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩)
    (hzero : ∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot A ⟨i, hi⟩ = ⊤)
    {a b : Fin m} (hab : a ≤ b) (ha : (a : ℕ) < r) :
    pivot A a ≤ pivot A b := by
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · by_cases hb : (b : ℕ) < r
    · exact le_of_lt (pivot_lt_pivot_of_lt A r hr hmono h hb)
    · push_neg at hb
      rw [hzero b hb b.isLt]
      exact le_top

private lemma pivot_lt_pivot_of_lt_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ)
    (hr : r ≤ m)
    (hmono : ∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩)
    (hzero : ∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot A ⟨i, hi⟩ = ⊤)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤)
    {a b : Fin m} (hab : a < b) (ha : (a : ℕ) < r) :
    pivot A a < pivot A b := by
  by_cases hb : (b : ℕ) < r
  · exact pivot_lt_pivot_of_lt A r hr hmono hab hb
  · push_neg at hb
    rw [hzero b hb b.isLt]
    exact hpiv a ha

/-! ### leading position of row-space vectors -/

private def S {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : ℕ) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (A.row '' {x : Fin m | (x : ℕ) < a})

private lemma mem_S_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) {a b : ℕ} (hab : a ≤ b) :
    S A a ≤ S A b :=
  Submodule.span_mono (Set.image_mono (fun x hx => lt_of_lt_of_le hx hab))

private lemma S_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) {a : ℕ} (ha : a < m) :
    S A (a + 1) = Submodule.span ℚ {A.row ⟨a, ha⟩} ⊔ S A a := by
  unfold S
  have himg : A.row '' {x : Fin m | (x : ℕ) < a + 1} =
      insert (A.row ⟨a, ha⟩) (A.row '' {x : Fin m | (x : ℕ) < a}) := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases h : (x : ℕ) < a
      · right; exact ⟨x, h, rfl⟩
      · left
        have hxa : (x : ℕ) = a := by
          have h1 : (x : ℕ) < a + 1 := hx
          omega
        have hx' : x = ⟨a, ha⟩ := Fin.ext hxa
        rw [hx']
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨⟨a, ha⟩, by simp, rfl⟩
      · have hx' : (x : ℕ) < a := hx
        exact ⟨x, by show (x : ℕ) < a + 1; omega, rfl⟩
  rw [himg, Submodule.span_insert]

private lemma S_m_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : S A m = matrixRowSpan A := by
  unfold S matrixRowSpan
  congr 1
  ext v
  constructor
  · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, x.isLt, rfl⟩

private lemma leadOf_congr {n : ℕ} {v w : Fin n → ℚ} (hv : ∃ j, v j ≠ 0) (hw : ∃ j, w j ≠ 0)
    (h : ∀ j, v j ≠ 0 ↔ w j ≠ 0) : leadOf v hv = leadOf w hw := by
  unfold leadOf
  have key : ∀ y : Fin n, y ∈ Finset.univ.filter (fun j => v j ≠ 0) ↔
      y ∈ Finset.univ.filter (fun j => w j ≠ 0) := fun y => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h y
  apply le_antisymm
  · exact Finset.min'_le _ _ ((key _).mpr (Finset.min'_mem _ _))
  · exact Finset.min'_le _ _ ((key _).mp (Finset.min'_mem _ _))

private lemma lead_smul {n : ℕ} (v : Fin n → ℚ) (hv : ∃ j, v j ≠ 0) (t : ℚ) (ht : t ≠ 0) :
    leadOf (t • v) ⟨hv.choose, by
        rw [Pi.smul_apply, smul_eq_mul]
        exact mul_ne_zero ht hv.choose_spec⟩ = leadOf v hv := by
  apply leadOf_congr
  intro j
  rw [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩

/-- The least nonzero entry position of a nonzero vector in the span of the first `a` rows
is a pivot column of one of those rows. -/
private lemma lead_mem_pivots {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (r : ℕ) (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤)
    (hmono : ∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩)
    (hzero : ∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot A ⟨i, hi⟩ = ⊤)
    {a : ℕ} {v : Fin n → ℚ} (ham : a ≤ m) (hv : v ∈ S A a) (hvn : v ≠ 0) :
    ∃ x : Fin m, (x : ℕ) < a ∧ pivot A x = ((leadOf v (by
      by_contra hc
      push_neg at hc
      exact hvn (funext hc)) : ℕ) : WithTop ℕ) := by
  classical
  revert v
  induction a with
  | zero =>
    intro v hv hvn
    exfalso
    have h0 : S A 0 = ⊥ := by
      unfold S
      rw [show A.row '' {x : Fin m | (x : ℕ) < 0} = (∅ : Set (Fin n → ℚ)) from by simp,
        Submodule.span_empty]
    rw [h0] at hv
    exact hvn (by simpa using hv)
  | succ a ih =>
    intro v hv hvn
    have ha : a < m := by omega
    have hv' : v ∈ Submodule.span ℚ {A.row ⟨a, ha⟩} ⊔ S A a := by
      rw [← S_succ A ha]; exact hv
    rw [Submodule.mem_sup] at hv'
    obtain ⟨t, ht, w, hw, htw⟩ := hv'
    rw [Submodule.mem_span_singleton] at ht
    obtain ⟨c, rfl⟩ := ht
    by_cases har : a < r
    · have hpiva : pivot A ⟨a, ha⟩ < ⊤ := hpiv a har
      by_cases hc : c = 0
      · rw [hc, zero_smul, zero_add] at htw
        subst htw
        by_cases hw0 : w = 0
        · rw [hw0] at hvn
          exact absurd rfl hvn
        · obtain ⟨x, hx, hpx⟩ := ih (by omega) hw hw0
          exact ⟨x, by omega, hpx⟩
      · by_cases hw0 : w = 0
        · rw [hw0, add_zero] at htw
          subst htw
          refine ⟨⟨a, ha⟩, by show a < a + 1; omega, ?_⟩
          rw [pivot_eq_coe_leadOf A ⟨a, ha⟩ hpiva]
          exact congrArg (fun k : Fin n => (k : WithTop ℕ)) (lead_smul _ _ c hc).symm
        · obtain ⟨x, hx, hpx⟩ := ih (by omega) hw hw0
          have hxlt : (x : ℕ) < r := by omega
          have hplt : pivot A x < pivot A ⟨a, ha⟩ :=
            pivot_lt_pivot_of_lt A r hr hmono hx har
          have hwne : ∃ j, w j ≠ 0 := exists_ne_zero_of_ne_zero hw0
          have hvne : ∃ j, v j ≠ 0 := exists_ne_zero_of_ne_zero hvn
          have hpxw : pivot A x = ((leadOf w hwne : ℕ) : WithTop ℕ) := hpx
          have hkvanish : ∀ j : Fin n, j < leadOf w hwne → v j = 0 := by
            intro j hj
            have hwj : w j = 0 := leadOf_min w hwne hj
            have hja : (j : WithTop ℕ) < pivot A ⟨a, ha⟩ := by
              calc (j : WithTop ℕ) < ((leadOf w hwne : ℕ) : WithTop ℕ) :=
                    WithTop.coe_lt_coe.mpr hj
                _ = pivot A x := hpxw.symm
                _ < _ := hplt
            have haj : A ⟨a, ha⟩ j = 0 := eq_zero_of_lt_pivot A _ hja
            have hvj : v j = w j + c * A ⟨a, ha⟩ j := by
              rw [← congrFun htw j]
              simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm]
            rw [hvj, hwj, haj, mul_zero, add_zero]
          have hkvne : v (leadOf w hwne) ≠ 0 := by
            have hwj : w (leadOf w hwne) ≠ 0 := leadOf_mem w hwne
            have hja : ((leadOf w hwne : ℕ) : WithTop ℕ) < pivot A ⟨a, ha⟩ := by
              rw [← hpxw]
              exact hplt
            have haj : A ⟨a, ha⟩ (leadOf w hwne) = 0 := eq_zero_of_lt_pivot A _ hja
            have hvj : v (leadOf w hwne) =
                w (leadOf w hwne) + c * A ⟨a, ha⟩ (leadOf w hwne) := by
              rw [← congrFun htw _]
              simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_comm]
            rw [hvj, haj, mul_zero, add_zero]
            exact hwj
          have hlead : leadOf v hvne = leadOf w hwne := by
            apply le_antisymm
            · apply Finset.min'_le
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkvne⟩
            · apply Finset.le_min'
              intro j hj
              rw [Finset.mem_filter] at hj
              by_contra hcon
              push_neg at hcon
              exact hj.2 (hkvanish j hcon)
          exact ⟨x, by omega, by rw [hpx, hlead]⟩
    · have hrow : ∀ j, A ⟨a, ha⟩ j = 0 := (pivot_eq_top_iff A _).mp (hzero a (by omega) ha)
      have hzero_row : (c • A.row ⟨a, ha⟩) = 0 := by
        funext j
        simp [hrow]
      rw [hzero_row, zero_add] at htw
      subst htw
      obtain ⟨x, hx, hpx⟩ := ih (by omega) hw hvn
      exact ⟨x, by omega, hpx⟩


private lemma isREF_zero (m n : ℕ) : IsREF (0 : Matrix (Fin m) (Fin n) ℚ) := by
  refine ⟨0, by omega, ?_, ?_, ?_⟩
  · intro i hi
    omega
  · intro i hi
    omega
  · intro i hi hi'
    rw [pivot_eq_top_iff]
    intro j
    simp

private lemma isREF_one_row (n : ℕ) (A : Matrix (Fin 1) (Fin n) ℚ) : IsREF A := by
  by_cases h : ∀ j, A 0 j = 0
  · refine ⟨0, by omega, ?_, ?_, ?_⟩
    · intro i hi
      omega
    · intro i hi
      omega
    · intro i hi hi'
      rw [pivot_eq_top_iff]
      have hi0 : i = 0 := by omega
      subst hi0
      exact h
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    have hex : ∃ j : Fin n, A ⟨0, by omega⟩ j ≠ 0 := ⟨j, hj⟩
    refine ⟨1, by omega, ?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [pivot, dif_pos hex]
      exact WithTop.coe_lt_top _
    · intro i hi
      omega
    · intro i hi hi'
      omega

/-- 12. Example: the zero matrix and `1 × n` matrices are REF; several concrete
matrices are REF and several others are not. -/
theorem example_ref_matrices (m n : ℕ) (A : Matrix (Fin 1) (Fin n) ℚ) :
    IsREF (0 : Matrix (Fin m) (Fin n) ℚ) ∧
    IsREF A ∧
    IsREF (!![6, 8, 15; 0, 4, 15; 0, 0, 15] : Matrix (Fin 3) (Fin 3) ℚ) ∧
    IsREF (!![37, 0, 73, 0, 1; 0, 39, 54, 93, 0; 0, 0, 0, 86, 20; 0, 0, 0, 0, 0] :
      Matrix (Fin 4) (Fin 5) ℚ) ∧
    IsREF (!![0, 6, 2, 8; 0, 0, 0, 3; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] :
      Matrix (Fin 6) (Fin 4) ℚ) ∧
    ¬ IsREF (!![1; 0; 1] : Matrix (Fin 3) (Fin 1) ℚ) ∧
    ¬ IsREF (!![37, 73, 0, 0; 0, 39, 0, 93; 0, 86, 20, 0; 0, 0, 0, 0] :
      Matrix (Fin 4) (Fin 4) ℚ) ∧
    ¬ IsREF (!![0, 0, 0, 6; 0, 0, 2, 0; 0, 8, 0, 0] : Matrix (Fin 3) (Fin 4) ℚ) := by
  refine ⟨isREF_zero m n, isREF_one_row n A, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [IsREF_decide] <;> decide

private lemma rowAddReach_swap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (p q : Fin m)
    (hpq : p ≠ q) :
    ∃ B, RowAddReach A B ∧ B p = -A q ∧ B q = A p ∧ ∀ i, i ≠ p → i ≠ q → B i = A i := by
  classical
  set A1 := A.updateRow q (fun j => A q j + A p j)
  set A2 := A1.updateRow p (fun j => A1 p j - A1 q j)
  set A3 := A2.updateRow q (fun j => A2 q j + A2 p j)
  have h1 : RowAddReach A A1 := by
    have := RowAddReach.step (RowAddReach.refl (m := m) (n := n) A) p q 1 hpq
    simpa [A1, one_mul] using this
  have h2 : RowAddReach A A2 := by
    have := RowAddReach.step h1 q p (-1) hpq.symm
    simpa [A2, sub_eq_add_neg] using this
  have h3 : RowAddReach A A3 := by
    have := RowAddReach.step h2 p q 1 hpq
    simpa [A3, one_mul] using this
  have hp : A3 p = -A q := by
    funext j
    simp [A3, A2, A1, Matrix.updateRow_apply, hpq, hpq.symm]
  have hq : A3 q = A p := by
    funext j
    simp [A3, A2, A1, Matrix.updateRow_apply, hpq, hpq.symm]
  refine ⟨A3, h3, hp, hq, ?_⟩
  intro i hip hiq
  simp [A3, A2, A1, Matrix.updateRow_apply, hip, hiq, hpq, hpq.symm]

private lemma clear_below {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (q : Fin m) (k : Fin n)
    (hk : A q k ≠ 0) (hqk : ∀ j : Fin n, (j:ℕ) < (k:ℕ) → A q j = 0)
    (hfix : ∀ l : Fin m, (q:ℕ) < (l:ℕ) → ∀ j : Fin n, (j:ℕ) < (k:ℕ) → A l j = 0) :
    ∃ B, RowAddReach A B ∧ (∀ l : Fin m, (q:ℕ) < (l:ℕ) → B l k = 0) ∧
      (∀ l : Fin m, (l:ℕ) ≤ (q:ℕ) → B l = A l) ∧
      (∀ l : Fin m, (q:ℕ) < (l:ℕ) → ∀ j : Fin n, (j:ℕ) < (k:ℕ) → B l j = 0) := by
  classical
  suffices key : ∀ c : ℕ, ∀ (A : Matrix (Fin m) (Fin n) ℚ),
      A q k ≠ 0 →
      (∀ j : Fin n, (j:ℕ) < (k:ℕ) → A q j = 0) →
      (∀ l : Fin m, (q:ℕ) < (l:ℕ) → ∀ j : Fin n, (j:ℕ) < (k:ℕ) → A l j = 0) →
      (Finset.univ.filter (fun l : Fin m => (q:ℕ) < (l:ℕ) ∧ A l k ≠ 0)).card = c →
      ∃ B, RowAddReach A B ∧ (∀ l : Fin m, (q:ℕ) < (l:ℕ) → B l k = 0) ∧
        (∀ l : Fin m, (l:ℕ) ≤ (q:ℕ) → B l = A l) ∧
        (∀ l : Fin m, (q:ℕ) < (l:ℕ) → ∀ j : Fin n, (j:ℕ) < (k:ℕ) → B l j = 0) by
    exact key _ A hk hqk hfix rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro A hk hqk hfix hcard
    set S := Finset.univ.filter (fun l : Fin m => (q:ℕ) < (l:ℕ) ∧ A l k ≠ 0) with hS
    by_cases hSc : S.Nonempty
    · obtain ⟨l, hl⟩ := hSc
      have hl' : (q:ℕ) < (l:ℕ) ∧ A l k ≠ 0 := by
        simpa [hS] using hl
      set A' := A.updateRow l (fun j => A l j + (-(A l k) / (A q k)) * A q j) with hA'
      have hA'k : A' l k = 0 := by
        rw [hA']
        simp only [Matrix.updateRow_self]
        have h1 : -(A l k) / (A q k) * A q k = -(A l k) := by
          rw [div_mul_cancel₀]
          exact hk
        rw [h1]
        ring
      have hA'q : A' q = A q := by
        rw [hA']
        exact Matrix.updateRow_ne (by omega)
      have hA'l : ∀ l' : Fin m, l' ≠ l → A' l' = A l' := by
        intro l' h
        rw [hA']
        exact Matrix.updateRow_ne h
      have hqk' : ∀ j : Fin n, (j:ℕ) < (k:ℕ) → A' q j = 0 := by
        intro j hj; rw [hA'q]; exact hqk j hj
      have hk' : A' q k ≠ 0 := by rwa [hA'q]
      have hfix' : ∀ l' : Fin m, (q:ℕ) < (l':ℕ) → ∀ j : Fin n, (j:ℕ) < (k:ℕ) → A' l' j = 0 := by
        intro l' hl'' j hj
        by_cases h : l' = l
        · subst h
          rw [hA']
          simp only [Matrix.updateRow_self]
          rw [hfix l' hl'' j hj, hqk j hj]
          ring
        · rw [hA'l l' h]; exact hfix l' hl'' j hj
      have hcard' : (Finset.univ.filter (fun l : Fin m => (q:ℕ) < (l:ℕ) ∧ A' l k ≠ 0)).card < c := by
        rw [← hcard]
        have hsub : Finset.univ.filter (fun l : Fin m => (q:ℕ) < (l:ℕ) ∧ A' l k ≠ 0) ⊆
            Finset.univ.filter (fun l : Fin m => (q:ℕ) < (l:ℕ) ∧ A l k ≠ 0) := by
          intro l' hl''
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'' ⊢
          refine ⟨hl''.1, ?_⟩
          by_cases h : l' = l
          · rw [h] at hl'' ⊢
            rw [hA'k] at hl''
            exact absurd hl''.2 (by
              intro hc
              exact hc rfl)
          · rw [hA'l l' h] at hl''
            exact hl''.2
        have hne : Finset.univ.filter (fun l : Fin m => (q:ℕ) < (l:ℕ) ∧ A' l k ≠ 0) ≠
            Finset.univ.filter (fun l : Fin m => (q:ℕ) < (l:ℕ) ∧ A l k ≠ 0) := by
          intro heq
          have hmemA : l ∈ Finset.univ.filter (fun l : Fin m => (q:ℕ) < (l:ℕ) ∧ A l k ≠ 0) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hl'
          have hmemA' : l ∈ Finset.univ.filter (fun l : Fin m => (q:ℕ) < (l:ℕ) ∧ A' l k ≠ 0) := by
            rw [heq]; exact hmemA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmemA'
          exact hmemA'.2 hA'k
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        exact this
      obtain ⟨B, hB, hBk, hBq, hBj⟩ := ih _ hcard' A' hk' hqk' hfix' rfl
      have hstep : RowAddReach A A' := by
        rw [hA']
        exact RowAddReach.step (RowAddReach.refl _) q l (-(A l k) / (A q k)) (by omega)
      refine ⟨B, hstep.trans hB, hBk, ?_, hBj⟩
      intro l' hl''
      rw [hBq l' hl'', hA'l l' (by omega)]
    · refine ⟨A, RowAddReach.refl _, ?_, fun l hl => rfl, ?_⟩
      · intro l hl
        by_contra hc
        exact hSc ⟨l, by simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hl, hc⟩⟩
      · exact hfix

private lemma search_col {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (c r : ℕ)
    (h : ∃ (b : Fin m) (j : Fin n), r ≤ (b:ℕ) ∧ c ≤ (j:ℕ) ∧ A b j ≠ 0) :
    ∃ j : Fin n, c ≤ (j:ℕ) ∧ (∃ b : Fin m, r ≤ (b:ℕ) ∧ A b j ≠ 0) ∧
      ∀ j' : Fin n, c ≤ (j':ℕ) → (j':ℕ) < (j:ℕ) → ∀ b : Fin m, r ≤ (b:ℕ) → A b j' = 0 := by
  classical
  set S := Finset.univ.filter (fun j : Fin n => c ≤ (j:ℕ) ∧ ∃ b : Fin m, r ≤ (b:ℕ) ∧ A b j ≠ 0) with hS
  have hne : S.Nonempty := by
    obtain ⟨b, j, hb, hj, hbj⟩ := h
    exact ⟨j, by simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, b, hb, hbj⟩⟩
  have hmem0 : S.min' hne ∈ S := Finset.min'_mem S hne
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hmem0
  have hmem : c ≤ ((S.min' hne: Fin n):ℕ) ∧ ∃ b : Fin m, r ≤ (b:ℕ) ∧ A b (S.min' hne) ≠ 0 := hmem0
  refine ⟨S.min' hne, hmem.1, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hmem.2
    exact ⟨b, hb⟩
  intro j' hj'c hj'lt b hbr
  by_contra hc'
  have hmem2 : j' ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj'c, b, hbr, hc'⟩
  have := Finset.min'_le S j' hmem2
  omega

private lemma pivot_congr {m n : ℕ} {A A' : Matrix (Fin m) (Fin n) ℚ} {i : Fin m}
    (h : A i = A' i) : pivot A i = pivot A' i := by
  have hset : Finset.univ.filter (fun j : Fin n => A i j ≠ 0) =
      Finset.univ.filter (fun j : Fin n => A' i j ≠ 0) := by
    apply Finset.filter_congr
    intro j _
    rw [h]
  by_cases hh : ∃ j, A i j ≠ 0
  · have hh2 : ∃ j, A' i j ≠ 0 := by
      obtain ⟨j, hj⟩ := hh
      exact ⟨j, by rwa [← h]⟩
    have hp : pivot A i = ((Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' (by
        obtain ⟨j, hj⟩ := hh
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) : WithTop ℕ) := dif_pos hh
    have hp2 : pivot A' i = ((Finset.univ.filter (fun j : Fin n => A' i j ≠ 0)).min' (by
        obtain ⟨j, hj⟩ := hh2
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) : WithTop ℕ) := dif_pos hh2
    rw [hp, hp2]
    have H1 : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).Nonempty := by
      obtain ⟨j, hj⟩ := hh
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have H2 : (Finset.univ.filter (fun j : Fin n => A' i j ≠ 0)).Nonempty := by
      obtain ⟨j, hj⟩ := hh2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hle : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' H1 ≤
        (Finset.univ.filter (fun j : Fin n => A' i j ≠ 0)).min' H2 := by
      apply Finset.min'_le
      rw [hset]
      exact Finset.min'_mem _ _
    have hle2 : (Finset.univ.filter (fun j : Fin n => A' i j ≠ 0)).min' H2 ≤
        (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' H1 := by
      apply Finset.min'_le
      rw [← hset]
      exact Finset.min'_mem _ _
    rw [le_antisymm hle2 hle]
  · have hh2 : ¬ ∃ j, A' i j ≠ 0 := by
      rintro ⟨j, hj⟩
      exact hh ⟨j, by rw [h]; exact hj⟩
    rw [pivot, pivot, dif_neg hh, dif_neg hh2]

set_option linter.unusedVariables false in
private lemma ref_aux {m n : ℕ} (d : ℕ) : ∀ (i r : ℕ) (hr : r ≤ m) (hi : i ≤ n) (hid : n - i = d)
    (A : Matrix (Fin m) (Fin n) ℚ)
    (ha : ∀ (i : ℕ) (hi : i < r), pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤)
    (hb : ∀ (i : ℕ) (hi : i + 1 < r),
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩)
    (hc : ∀ a : Fin m, (a:ℕ) < r → pivot A a < ((i:ℕ) : WithTop ℕ))
    (hd : ∀ b : Fin m, r ≤ (b:ℕ) → ∀ j : Fin n, (j:ℕ) < i → A b j = 0),
    ∃ B, RowAddReach A B ∧ IsREF B := by
  intro i r hr hi hid A ha hb hc hd
  rcases eq_or_lt_of_le hi with h | h
  · exact ⟨A, RowAddReach.refl _, r, hr, ha, hb, fun b hbr hm => by
      rw [pivot_eq_top_iff]
      intro j
      exact hd ⟨b, hm⟩ hbr j (by omega)⟩
  · by_cases hzero : ∀ b : Fin m, r ≤ (b:ℕ) → ∀ j : Fin n, A b j = 0
    · exact ⟨A, RowAddReach.refl _, r, hr, ha, hb, fun b hbr hm => by
        rw [pivot_eq_top_iff]
        exact hzero ⟨b, hm⟩ hbr⟩
    · push_neg at hzero
      obtain ⟨b0, hb0r, j0, hb0j⟩ := hzero
      have hex : ∃ (b : Fin m) (j : Fin n), r ≤ (b:ℕ) ∧ i ≤ (j:ℕ) ∧ A b j ≠ 0 := by
        have hij : i ≤ (j0:ℕ) := by
          by_contra hcon
          push_neg at hcon
          exact hb0j (hd b0 hb0r j0 (by omega))
        exact ⟨b0, j0, hb0r, hij, hb0j⟩
      obtain ⟨kk, hkc, ⟨q, hqr, hqk⟩, hkmin⟩ := search_col A i r hex
      -- A1: rows below r have zeros before kk, row r is nonzero at kk
      have hmain : ∃ A1 : Matrix (Fin m) (Fin n) ℚ, RowAddReach A A1 ∧
          (∀ j : Fin n, (j:ℕ) < (kk:ℕ) → A1 ⟨r, by omega⟩ j = 0) ∧
          A1 ⟨r, by omega⟩ kk ≠ 0 ∧
          (∀ l : Fin m, (⟨r, by omega⟩ : Fin m) < l → ∀ j : Fin n, (j:ℕ) < (kk:ℕ) → A1 l j = 0) ∧
          (∀ a : Fin m, a < (⟨r, by omega⟩ : Fin m) → A1 a = A a) := by
        by_cases hq : q = ⟨r, by omega⟩
        · have hqr' : r ≤ (q:ℕ) := hqr
          have hzq : ∀ j : Fin n, (j:ℕ) < (kk:ℕ) → A ⟨r, by omega⟩ j = 0 := by
            intro j hj
            rcases Nat.lt_or_ge (j:ℕ) i with hji | hji
            · exact hd ⟨r, by omega⟩ (le_refl _) j hji
            · have hzk := hkmin j hji hj q hqr'
              rw [hq] at hzk
              exact hzk
          refine ⟨A, RowAddReach.refl _, hzq, ?_, ?_, fun a ha => rfl⟩
          · have h1 : A q kk = A ⟨r, by omega⟩ kk := congrArg (fun x => A x kk) hq
            rw [← h1]
            exact hqk
          · intro l hl j hj
            rcases Nat.lt_or_ge (j:ℕ) i with hji | hji
            · exact hd l (by omega) j hji
            · exact hkmin j hji hj l (by omega)
        · obtain ⟨A1, hR1, hA1q, hA1r, hA1other⟩ := rowAddReach_swap A q ⟨r, by omega⟩ hq
          have hne : ∀ a : Fin m, a < (⟨r, by omega⟩ : Fin m) → a ≠ q := by
            intro a ha hc
            have h4 : r ≤ (q:ℕ) := hqr
            have h2 : (q:ℕ) < ((⟨r, by omega⟩ : Fin m) : ℕ) := by
              have h3 : (a:ℕ) < ((⟨r, by omega⟩ : Fin m) : ℕ) := ha
              rwa [hc] at h3
            have h5 : ((⟨r, by omega⟩ : Fin m) : ℕ) = r := rfl
            omega
          have hk1' : A1 ⟨r, by omega⟩ kk ≠ 0 := by
            rw [hA1r]
            exact hqk
          refine ⟨A1, hR1, fun j hj => ?_, hk1', ?_, ?_⟩
          · rw [hA1r]
            rcases Nat.lt_or_ge (j:ℕ) i with hji | hji
            · exact hd q (by omega) j hji
            · exact hkmin j hji hj q hqr
          · intro l hl j hj
            by_cases h : l = q
            · have h1 : A1 l j = -A ⟨r, by omega⟩ j := by
                rw [h]
                exact congrFun hA1q j
              rw [h1]
              have hz : A ⟨r, by omega⟩ j = 0 := by
                rcases Nat.lt_or_ge (j:ℕ) i with hji | hji
                · exact hd ⟨r, by omega⟩ (le_refl _) j hji
                · exact hkmin j hji hj ⟨r, by omega⟩ (le_refl _)
              show -A ⟨r, by omega⟩ j = 0
              rw [hz]
              rfl
            · have hlq : l ≠ q := h
              have hlr : (⟨r, by omega⟩ : Fin m) ≠ l := by
                intro hc'
                have h2 : ((⟨r, by omega⟩ : Fin m) : ℕ) = (l:ℕ) := congrArg Fin.val hc'
                have h3 : r = (l:ℕ) := by rw [← h2]
                have h4 : r < (l:ℕ) := hl
                omega
              rw [hA1other l hlq (Ne.symm hlr)]
              rcases Nat.lt_or_ge (j:ℕ) i with hji | hji
              · have hlr' : r ≤ (l:ℕ) := by
                  have h5 : ((⟨r, by omega⟩ : Fin m) : ℕ) ≤ (l:ℕ) := Nat.le_of_lt hl
                  simpa using h5
                exact hd l hlr' j hji
              · have hlr' : r ≤ (l:ℕ) := by
                  have h5 : ((⟨r, by omega⟩ : Fin m) : ℕ) ≤ (l:ℕ) := Nat.le_of_lt hl
                  simpa using h5
                exact hkmin j hji hj l hlr'
          · intro a ha
            have hlt : a < (⟨r, by omega⟩ : Fin m) := ha
            have hne' : a ≠ (⟨r, by omega⟩ : Fin m) := by
              intro hc'
              rw [hc'] at hlt
              exact absurd hlt (Fin.lt_irrefl _)
            refine hA1other a ?_ hne'
            intro hc'
            have h6 : (q:ℕ) < ((⟨r, by omega⟩ : Fin m) : ℕ) := by rw [hc'] at ha; exact ha
            have h6' : ((⟨r, by omega⟩ : Fin m) : ℕ) = r := rfl
            have h7 : r ≤ (q:ℕ) := hqr
            rw [h6'] at h6
            omega
      obtain ⟨A1, hR1, hz1r, hk1, hz1other, hA1same⟩ := hmain
      obtain ⟨A2, hR2, hA2k, hA2same, hA2fix⟩ := clear_below A1 ⟨r, by omega⟩ kk hk1 hz1r hz1other
      have hA2r : A2 ⟨r, by omega⟩ = A1 ⟨r, by omega⟩ := hA2same ⟨r, by omega⟩ (by omega)
      have hpivr : pivot A2 ⟨r, by omega⟩ = ((kk:ℕ) : WithTop ℕ) :=
        pivot_eq_of_ne_zero_of_lt A2 _ (by rw [hA2r]; exact hk1) (fun j hj => by rw [hA2r]; exact hz1r j hj)
      have ha2 : ∀ (i : ℕ) (hi : i < r + 1), pivot A2 ⟨i, lt_of_lt_of_le hi (by omega)⟩ < ⊤ := by
        intro i hi
        rcases Nat.lt_or_ge i r with hr' | hr'
        · have him : i < m := by omega
          have h1 : (i:ℕ) ≤ r := Nat.le_of_lt hr'
          have h2 : A2 ⟨i, him⟩ = A1 ⟨i, him⟩ := hA2same ⟨i, him⟩ h1
          have h3 : A1 ⟨i, him⟩ = A ⟨i, him⟩ := hA1same ⟨i, him⟩ hr'
          have h4 : pivot A2 ⟨i, him⟩ = pivot A ⟨i, him⟩ := pivot_congr (h2.trans h3)
          rw [h4]
          exact ha i hr'
        · have haa' : i = r := by omega
          have hei : (⟨i, lt_of_lt_of_le hi (by omega)⟩ : Fin m) = (⟨r, by omega⟩ : Fin m) := Fin.ext haa'
          rw [hei]
          show pivot A2 ⟨r, by omega⟩ < ⊤
          rw [hpivr]
          exact WithTop.coe_lt_top _
      have hb2 : ∀ (c : ℕ) (hi : c + 1 < r + 1),
          pivot A2 ⟨c, lt_of_lt_of_le (Nat.le_of_lt hi) (by omega)⟩ <
            pivot A2 ⟨c + 1, lt_of_lt_of_le hi (by omega)⟩ := by
        intro c hi
        rcases Nat.lt_or_ge (c + 1) r with hr' | hr'
        · have himc : c < m := by omega
          have himc1 : c + 1 < m := by omega
          have h1 : A2 ⟨c, himc⟩ = A1 ⟨c, himc⟩ :=
            hA2same ⟨c, himc⟩ (by simp only [Fin.val_mk]; omega)
          have hcr : c < r := by omega
          have h2 : A1 ⟨c, himc⟩ = A ⟨c, himc⟩ := hA1same ⟨c, himc⟩ hcr
          have h3 : A2 ⟨c+1, himc1⟩ = A1 ⟨c+1, himc1⟩ :=
            hA2same ⟨c+1, himc1⟩ (by simp only [Fin.val_mk]; omega)
          have h4 : A1 ⟨c+1, himc1⟩ = A ⟨c+1, himc1⟩ := hA1same ⟨c+1, himc1⟩ (by omega)
          have hp1 : pivot A2 ⟨c, _⟩ = pivot A ⟨c, himc⟩ := pivot_congr (h1.trans h2)
          have hp2 : pivot A2 ⟨c+1, _⟩ = pivot A ⟨c+1, himc1⟩ := pivot_congr (h3.trans h4)
          rw [hp1, hp2]
          exact hb c hr'
        · have hc1 : c + 1 = r := by omega
          have hcr : c < r := by omega
          have himc : c < m := by omega
          have heqc1 : (⟨c + 1, lt_of_lt_of_le hi (by omega)⟩ : Fin m) = ⟨r, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_mk]; omega)
          have hpivr' : pivot A2 ⟨r, by omega⟩ = ((kk:ℕ) : WithTop ℕ) := hpivr
          rw [heqc1, hpivr']
          have h1 : A2 ⟨c, lt_of_lt_of_le (Nat.le_of_lt hi) (by omega)⟩ = A1 ⟨c, himc⟩ :=
            hA2same _ (by simp only [Fin.val_mk]; omega)
          have h2 : A1 ⟨c, himc⟩ = A ⟨c, himc⟩ := hA1same _ hcr
          have hp1 : pivot A2 ⟨c, lt_of_lt_of_le (Nat.le_of_lt hi) (by omega)⟩ =
              pivot A ⟨c, himc⟩ := pivot_congr (h1.trans h2)
          rw [hp1]
          exact lt_of_lt_of_le (hc ⟨c, himc⟩ hcr) (by exact_mod_cast hkc)
      have hc2 : ∀ (c : ℕ) (hi : c < r + 1), pivot A2 ⟨c, lt_of_lt_of_le hi (by omega)⟩ <
          (((kk+1):ℕ) : WithTop ℕ) := by
        intro c hi
        rcases Nat.lt_or_ge c r with hr' | hr'
        · have himc : c < m := by omega
          have h1 : A2 ⟨c, himc⟩ = A1 ⟨c, himc⟩ := hA2same ⟨c, himc⟩ (by simp only [Fin.val_mk]; omega)
          have h2 : A1 ⟨c, himc⟩ = A ⟨c, himc⟩ := hA1same ⟨c, himc⟩ hr'
          have hp1 : pivot A2 ⟨c, _⟩ = pivot A ⟨c, himc⟩ := pivot_congr (h1.trans h2)
          rw [hp1]
          exact lt_of_lt_of_le (hc ⟨c, himc⟩ hr') (by exact_mod_cast Nat.le_succ_of_le hkc)
        · have heqc : (⟨c, lt_of_lt_of_le hi (by omega)⟩ : Fin m) = ⟨r, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_mk]; omega)
          rw [heqc, hpivr]
          exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self _)
      have hd2 : ∀ b : Fin m, r + 1 ≤ (b:ℕ) → ∀ j : Fin n, (j:ℕ) < kk + 1 → A2 b j = 0 := by
        intro b hbr j hj
        have hbr' : (⟨r, by omega⟩ : Fin m) < b := by
          show r < (b:ℕ)
          omega
        rcases Nat.lt_or_eq_of_le (by omega : (j:ℕ) ≤ (kk:ℕ)) with hlt | heq
        · exact hA2fix b hbr' j hlt
        · have hje : j = kk := Fin.ext heq
          rw [hje]
          exact hA2k b hbr'
      obtain ⟨B, hB, hBref⟩ := ref_aux (n - (kk+1)) (kk+1) (r+1) (by omega) (by omega) (by omega) A2 ha2 hb2 (fun a ha => hc2 a ha) hd2
      exact ⟨B, hR1.trans (hR2.trans hB), hBref⟩


/-- 13. Theorem: row additions can turn any `A` into some REF matrix `B`. -/
theorem exists_ref_of_rowAddReach (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) :
    ∃ B, RowAddReach A B ∧ IsREF B := by
  exact ref_aux n 0 0 (by omega) (by omega) (by omega) A
    (fun a h => absurd h (by omega)) (fun a h => absurd h (by omega))
    (fun a h => absurd h (by omega)) (fun b h j hj => absurd hj (by omega))


/-- 14. Example: on several matrices, row additions are used to turn them into REF. -/
theorem example_ref_reach :
    (RowAddReach (!![1; 0; 1] : Matrix (Fin 3) (Fin 1) ℚ) !![1; 0; 0] ∧
      IsREF (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℚ)) ∧
    (RowAddReach (!![37, 73, 0, 0; 0, 39, 0, 93; 0, 86, 20, 0; 0, 0, 0, 0] :
        Matrix (Fin 4) (Fin 4) ℚ) !![37, 73, 0, 0; 0, 39, 0, 93; 0, 0, 20, -2666/13; 0, 0, 0, 0] ∧
      IsREF (!![37, 73, 0, 0; 0, 39, 0, 93; 0, 0, 20, -2666/13; 0, 0, 0, 0] :
        Matrix (Fin 4) (Fin 4) ℚ)) ∧
    (RowAddReach (!![0, 0, 0, 6; 0, 0, 2, 0; 0, 8, 0, 0] : Matrix (Fin 3) (Fin 4) ℚ)
        !![0, 8, 0, 0; 0, 0, 2, 0; 0, 0, 0, -6] ∧
      IsREF (!![0, 8, 0, 0; 0, 0, 2, 0; 0, 0, 0, -6] : Matrix (Fin 3) (Fin 4) ℚ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h : (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℚ) =
        ((!![1; 0; 1] : Matrix (Fin 3) (Fin 1) ℚ).updateRow 2
          (fun j => (!![1; 0; 1] : Matrix (Fin 3) (Fin 1) ℚ) 2 j +
            (-1) * (!![1; 0; 1] : Matrix (Fin 3) (Fin 1) ℚ) 0 j)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply] <;> norm_num
    rw [h]
    exact RowAddReach.step (RowAddReach.refl _) 0 2 (-1) (by decide)
  · refine ⟨1, by omega, ?_, ?_, ?_⟩
    · intro i hi
      interval_cases i
      · show pivot _ (0 : Fin 3) < ⊤
        decide
    · intro i hi
      exact absurd hi (by omega)
    · intro i hi hi'
      have : i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl
      · show pivot _ (1 : Fin 3) = ⊤
        decide
      · show pivot _ (2 : Fin 3) = ⊤
        decide
  · have h : (!![37, 73, 0, 0; 0, 39, 0, 93; 0, 0, 20, -2666/13; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ) =
        ((!![37, 73, 0, 0; 0, 39, 0, 93; 0, 86, 20, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ).updateRow 2
          (fun j => (!![37, 73, 0, 0; 0, 39, 0, 93; 0, 86, 20, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ) 2 j +
            (-86/39) * (!![37, 73, 0, 0; 0, 39, 0, 93; 0, 86, 20, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℚ) 1 j)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply] <;> norm_num
    rw [h]
    exact RowAddReach.step (RowAddReach.refl _) 1 2 (-86/39) (by decide)
  · refine ⟨3, by omega, ?_, ?_, ?_⟩
    · intro i hi
      have hi2 : i < 3 := hi
      interval_cases i
      · exact pivot_lt_of_lt _ _ (k := (0 : Fin 4)) (by show (37:ℚ) ≠ 0; norm_num) (by
          intro j hj; fin_cases j <;> simp_all <;> omega)
      · exact pivot_lt_of_lt _ _ (k := (1 : Fin 4)) (by show (39:ℚ) ≠ 0; norm_num) (by
          intro j hj; fin_cases j <;> simp_all <;> omega)
      · exact pivot_lt_of_lt _ _ (k := (2 : Fin 4)) (by show (20:ℚ) ≠ 0; norm_num) (by
          intro j hj; fin_cases j <;> simp_all <;> omega)
    · intro i hi
      have hi2 : i < 2 := by omega
      interval_cases i
      · rw [pivot_eq_of_ne_zero_of_lt _ _ (k := (0 : Fin 4)) (by show (37:ℚ) ≠ 0; norm_num) (by
          intro j hj; fin_cases j <;> simp_all <;> omega),
          pivot_eq_of_ne_zero_of_lt _ _ (k := (1 : Fin 4)) (by show (39:ℚ) ≠ 0; norm_num) (by
          intro j hj; fin_cases j <;> simp_all <;> omega)]
        exact WithTop.coe_lt_coe.mpr (by decide)
      · rw [pivot_eq_of_ne_zero_of_lt _ _ (k := (1 : Fin 4)) (by show (39:ℚ) ≠ 0; norm_num) (by
          intro j hj; fin_cases j <;> simp_all <;> omega),
          pivot_eq_of_ne_zero_of_lt _ _ (k := (2 : Fin 4)) (by show (20:ℚ) ≠ 0; norm_num) (by
          intro j hj; fin_cases j <;> simp_all <;> omega)]
        exact WithTop.coe_lt_coe.mpr (by decide)
    · intro i hi hi'
      have : i = 3 := by omega
      subst this
      show pivot _ (3 : Fin 4) = ⊤
      rw [pivot]
      simp
      intro j
      fin_cases j <;> rfl
  · have hreach : RowAddReach (!![0, 0, 0, 6; 0, 0, 2, 0; 0, 8, 0, 0] : Matrix (Fin 3) (Fin 4) ℚ)
        (!![0, 8, 0, 0; 0, 0, 2, 0; 0, 0, 0, -6] : Matrix (Fin 3) (Fin 4) ℚ) := by
      let A : Matrix (Fin 3) (Fin 4) ℚ := !![0, 0, 0, 6; 0, 0, 2, 0; 0, 8, 0, 0]
      let A1 : Matrix (Fin 3) (Fin 4) ℚ := A.updateRow 0 (fun j => A 0 j + 1 * A 2 j)
      let A2 : Matrix (Fin 3) (Fin 4) ℚ := A1.updateRow 2 (fun j => A1 2 j + (-1) * A1 0 j)
      let A3 : Matrix (Fin 3) (Fin 4) ℚ := A2.updateRow 0 (fun j => A2 0 j + 1 * A2 2 j)
      have h : RowAddReach A A3 :=
        RowAddReach.step (RowAddReach.step (RowAddReach.step (RowAddReach.refl A) 2 0 1 (by decide))
          0 2 (-1) (by decide)) 2 0 1 (by decide)
      have hA : A = (!![0, 0, 0, 6; 0, 0, 2, 0; 0, 8, 0, 0] : Matrix (Fin 3) (Fin 4) ℚ) := rfl
      have hA3 : A3 = (!![0, 8, 0, 0; 0, 0, 2, 0; 0, 0, 0, -6] : Matrix (Fin 3) (Fin 4) ℚ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A3, A2, A1, A, Matrix.updateRow_apply] <;> norm_num
      rw [hA, hA3] at h
      exact h
    exact hreach
  · rw [IsREF_decide]; decide

private lemma example_ref_five_by_six_g2_e1 :
    (!![4, 0, 4, 4, 4, 60; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
      0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) =
    (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
      0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 0
        (fun j => (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
          0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) 0 j +
        4 * (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
          0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) 1 j) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply] <;> norm_num

private lemma example_ref_five_by_six_g2_e2 :
    (!![4, 0, 0, 4, 4, 48; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
      0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) =
    (!![4, 0, 4, 4, 4, 60; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
      0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 0
        (fun j => (!![4, 0, 4, 4, 4, 60; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
          0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) 0 j +
        4 * (!![4, 0, 4, 4, 4, 60; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
          0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) 2 j) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply] <;> norm_num

private lemma example_ref_five_by_six_g2_e3 :
    (!![4, 0, 0, 0, 4, 28; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
      0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) =
    (!![4, 0, 0, 4, 4, 48; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
      0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 0
        (fun j => (!![4, 0, 0, 4, 4, 48; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
          0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) 0 j +
        4 * (!![4, 0, 0, 4, 4, 48; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
          0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) 3 j) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply] <;> norm_num

private lemma example_ref_five_by_six_g2_e4 :
    (!![4, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
      0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) =
    (!![4, 0, 0, 0, 4, 28; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
      0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 0
        (fun j => (!![4, 0, 0, 0, 4, 28; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
          0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) 0 j +
        4 * (!![4, 0, 0, 0, 4, 28; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
          0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) 4 j) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply] <;> norm_num

/-- 15. Example: the `5 × 6` matrix `G` is reduced by row additions to the REF matrix
`G₁` by adding rows `2, …, 5` to row 1 and then subtracting a quarter of row 1 from
rows `2, …, 5`; adding `4` times rows `2, …, 5` of `G₁` to row `1` gives the REF matrix `G₂`. -/
theorem example_ref_five_by_six_explicit :
    RowAddReach (!![0, 1, 1, 1, 1, 17; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14;
        1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ)
      (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
        0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) ∧
    IsREF (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
      0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) ∧
    (RowAddReach (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
        0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ)
      (!![4, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
        0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) ∧
      IsREF (!![4, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
        0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have h1 : RowAddReach (!![0, 1, 1, 1, 1, 17; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) (!![1, 1, 2, 2, 2, 32; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) := by
      rw [show (!![1, 1, 2, 2, 2, 32; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) = (!![0, 1, 1, 1, 1, 17; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 0
        (fun j => (!![0, 1, 1, 1, 1, 17; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 0 j + 1 * (!![0, 1, 1, 1, 1, 17; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 1 j) from by native_decide]
      exact RowAddReach.step (RowAddReach.refl _) 1 0 1 (by decide)
    have h2 : RowAddReach (!![1, 1, 2, 2, 2, 32; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) (!![2, 2, 2, 3, 3, 46; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) := by
      rw [show (!![2, 2, 2, 3, 3, 46; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) = (!![1, 1, 2, 2, 2, 32; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 0
        (fun j => (!![1, 1, 2, 2, 2, 32; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 0 j + 1 * (!![1, 1, 2, 2, 2, 32; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 2 j) from by native_decide]
      exact RowAddReach.step (RowAddReach.refl _) 2 0 1 (by decide)
    have h3 : RowAddReach (!![2, 2, 2, 3, 3, 46; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) (!![3, 3, 3, 3, 4, 58; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) := by
      rw [show (!![3, 3, 3, 3, 4, 58; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) = (!![2, 2, 2, 3, 3, 46; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 0
        (fun j => (!![2, 2, 2, 3, 3, 46; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 0 j + 1 * (!![2, 2, 2, 3, 3, 46; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 3 j) from by native_decide]
      exact RowAddReach.step (RowAddReach.refl _) 3 0 1 (by decide)
    have h4 : RowAddReach (!![3, 3, 3, 3, 4, 58; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) (!![4, 4, 4, 4, 4, 68; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) := by
      rw [show (!![4, 4, 4, 4, 4, 68; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) = (!![3, 3, 3, 3, 4, 58; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 0
        (fun j => (!![3, 3, 3, 3, 4, 58; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 0 j + 1 * (!![3, 3, 3, 3, 4, 58; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 4 j) from by native_decide]
      exact RowAddReach.step (RowAddReach.refl _) 4 0 1 (by decide)
    have h5 : RowAddReach (!![4, 4, 4, 4, 4, 68; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) := by
      rw [show (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) = (!![4, 4, 4, 4, 4, 68; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 1
        (fun j => (!![4, 4, 4, 4, 4, 68; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 1 j + (-1/4) * (!![4, 4, 4, 4, 4, 68; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 0 j) from by native_decide]
      exact RowAddReach.step (RowAddReach.refl _) 0 1 (-1/4) (by decide)
    have h6 : RowAddReach (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) := by
      rw [show (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) = (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 2
        (fun j => (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 2 j + (-1/4) * (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 1, 1, 0, 1, 1, 14; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 0 j) from by native_decide]
      exact RowAddReach.step (RowAddReach.refl _) 0 2 (-1/4) (by decide)
    have h7 : RowAddReach (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 0, 0, 0, -1, 0, -5; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) := by
      rw [show (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 0, 0, 0, -1, 0, -5; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) = (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 3
        (fun j => (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 3 j + (-1/4) * (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 0 j) from by native_decide]
      exact RowAddReach.step (RowAddReach.refl _) 0 3 (-1/4) (by decide)
    have h8 : RowAddReach (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 0, 0, 0, -1, 0, -5; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) := by
      rw [show (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) = (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 0, 0, 0, -1, 0, -5; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ).updateRow 4
        (fun j => (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 0, 0, 0, -1, 0, -5; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 4 j + (-1/4) * (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3; 0, 0, 0, -1, 0, -5; 1, 1, 1, 1, 0, 10] : Matrix (Fin 5) (Fin 6) ℚ) 0 j) from by native_decide]
      exact RowAddReach.step (RowAddReach.refl _) 0 4 (-1/4) (by decide)
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))
  · rw [IsREF_decide]; decide
  · rw [example_ref_five_by_six_g2_e4]
    refine RowAddReach.step ?_ 4 0 4 (by decide)
    rw [example_ref_five_by_six_g2_e3]
    refine RowAddReach.step ?_ 3 0 4 (by decide)
    rw [example_ref_five_by_six_g2_e2]
    refine RowAddReach.step ?_ 2 0 4 (by decide)
    rw [example_ref_five_by_six_g2_e1]
    exact RowAddReach.step (RowAddReach.refl _) 1 0 4 (by decide)
  · rw [IsREF_decide]; decide

/-- Summary of `example_ref_five_by_six_explicit` (item 15): `G` reduces by row
additions to a REF matrix (namely `G₁`), which is itself REF. -/
theorem example_ref_five_by_six :
    let G : Matrix (Fin 5) (Fin 6) ℚ :=
      !![0, 1, 1, 1, 1, 17; 1, 0, 1, 1, 1, 15; 1, 1, 0, 1, 1, 14;
         1, 1, 1, 0, 1, 12; 1, 1, 1, 1, 0, 10]
    (∃ B : Matrix (Fin 5) (Fin 6) ℚ, RowAddReach G B ∧ IsREF B) ∧
    IsREF (!![4, 4, 4, 4, 4, 68; 0, -1, 0, 0, 0, -2; 0, 0, -1, 0, 0, -3;
      0, 0, 0, -1, 0, -5; 0, 0, 0, 0, -1, -7] : Matrix (Fin 5) (Fin 6) ℚ) := by
  intro G
  obtain ⟨hGG₁, hG₁, -⟩ := example_ref_five_by_six_explicit
  exact ⟨⟨_, hGG₁, hG₁⟩, hG₁⟩

/-! ## Systems of linear equations -/

/-- 16. Theorem: adding `s` times equation `p` to equation `q` (leaving the others)
gives a system with exactly the same solutions. -/
theorem solutions_invariant_of_rowAdd (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin 1) ℚ) (p q : Fin m) (hpq : p ≠ q) (s : ℚ)
    (X : Matrix (Fin n) (Fin 1) ℚ) :
    (A * X = B ↔ rowAddSub A p q s * X = rowAddSub B p q s) := by
  have eA : ((fun j => A q j + s * A p j) ᵥ* X) =
      fun k => (A * X) q k + s * (A * X) p k := by
    funext k
    simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.sum_add_distrib, add_mul,
      Finset.sum_mul]
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => mul_assoc s (A p j) (X j k))]
  have hmain : A * X = B ↔ (A * X).updateRow q (fun k => (A * X) q k + s * (A * X) p k) =
      B.updateRow q (fun k => B q k + s * B p k) := by
    constructor
    · intro h; rw [h]
    · intro h
      ext i j
      by_cases hi : i = q
      · subst hi
        have hy : (A * X) p j = B p j := by
          have := congrFun (congrFun h p) j
          rw [Matrix.updateRow_ne hpq, Matrix.updateRow_ne hpq] at this
          exact this
        have hq : (A * X) i j + s * (A * X) p j = B i j + s * B p j := by
          have := congrFun (congrFun h i) j
          rw [Matrix.updateRow_self, Matrix.updateRow_self] at this
          exact this
        rw [hy] at hq
        exact add_right_cancel hq
      · have := congrFun (congrFun h i) j
        rwa [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi] at this
  convert hmain using 2
  · rw [rowAddSub, Matrix.updateRow_mul, eA]

private lemma pivot_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (c : Fin n)
    (h : pivot A i = ((c:ℕ) : WithTop ℕ)) : A i c ≠ 0 := by
  have hp : ∃ j, A i j ≠ 0 := by
    by_contra hcon
    rw [pivot, dif_neg hcon] at h
    exact absurd h (by simp)
  have hpne : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).Nonempty := by
    obtain ⟨j, hj⟩ := hp
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hm : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hpne ∈
      Finset.univ.filter (fun j : Fin n => A i j ≠ 0) := Finset.min'_mem _ _
  have hpiv : pivot A i = (((Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hpne : Fin n) : WithTop ℕ) := dif_pos hp
  rw [hpiv] at h
  have hc : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hpne = c := by
    exact Fin.ext (WithTop.coe_inj.mp h)
  rw [hc] at hm
  simpa using hm

private lemma exists_nonpivot_col {n r : ℕ} (hrn : r < n) (k : Fin r → Fin n)
    (hk : StrictMono k) : ∃ s : Fin n, ∀ i : Fin r, k i ≠ s := by
  by_contra hcon
  push_neg at hcon
  choose i hi using hcon
  have hinj : Function.Injective i := by
    intro a b hab
    have h1 : k (i a) = k (i b) := by rw [hab]
    rw [hi a, hi b] at h1
    exact h1
  have hcard := Fintype.card_le_of_injective i hinj
  simp at hcard
  omega

private lemma forward_subst {m n r : ℕ} (hr : r ≤ m) (F : Matrix (Fin m) (Fin (n+1)) ℚ) (k : Fin r → Fin n)
    (hk : StrictMono k)
    (hprev : ∀ (i : Fin r) (j : Fin n), (j:ℕ) < (k i : ℕ) → F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc j) = 0)
    (hk1 : ∀ i : Fin r, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc (k i)) ≠ 0) :
    ∃ X : Matrix (Fin n) (Fin 1) ℚ,
      (∀ j : Fin n, (∀ i : Fin r, k i ≠ j) → X j 0 = 0) ∧
      ∀ i : Fin r, ∑ j, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc j) * X j 0 =
        F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.last n) := by
  classical
  let rhs : Matrix (Fin r) (Fin 1) ℚ := fun i _ => F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.last n)
  set P := F.submatrix (fun i : Fin r => ⟨i, lt_of_lt_of_le i.isLt hr⟩) (fun i : Fin r => Fin.castSucc (k i))
  have hPdet : P.det ≠ 0 := by
    have htri : Matrix.BlockTriangular P (id : Fin r → Fin r) := by
      intro a b hab
      exact hprev a (k b) (hk hab)
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => hk1 a)
  let Y : Matrix (Fin r) (Fin 1) ℚ := P⁻¹ * rhs
  have hY : P * Y = rhs := by
    have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
    show P * (P⁻¹ * rhs) = rhs
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  let X : Matrix (Fin n) (Fin 1) ℚ := fun j _ =>
    if h : ∃ i : Fin r, k i = j then Y (Classical.choose h) 0 else 0
  have hXs : ∀ j : Fin n, (∀ i : Fin r, k i ≠ j) → X j 0 = 0 := by
    intro j hj
    simp only [X]
    rw [dif_neg]
    rintro ⟨i, hi⟩
    exact hj i hi
  refine ⟨X, hXs, ?_⟩
  intro i
  have hsum : ∑ j, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc j) * X j 0 =
      ∑ i', F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc (k i')) * X (k i') 0 := by
    have h2 : ∀ j : Fin n, j ∉ Finset.univ.image k → F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc j) * X j 0 = 0 := by
      intro j hj
      rw [hXs j (by
        intro i' hi'
        exact hj (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', hi'⟩)), mul_zero]
    have h3 : ∑ j, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc j) * X j 0 =
        ∑ j ∈ Finset.univ.image k, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc j) * X j 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      exact h2 x hx
    rw [h3, Finset.sum_image (fun a _ b _ hab => hk.injective hab)]
  rw [hsum]
  have h4 : ∀ i' : Fin r, X (k i') 0 = Y i' 0 := by
    intro i'
    have hex' : ∃ i : Fin r, k i = k i' := ⟨i', rfl⟩
    have hXk : X (k i') 0 = Y (Classical.choose hex') 0 := by
      simp only [X]
      rw [dif_pos hex']
    rw [hXk]
    have hidx : Classical.choose hex' = i' :=
      hk.injective (Classical.choose_spec hex')
    exact congrArg (fun i => Y i 0) hidx
  simp only [h4]
  have h5 : ∑ i', F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc (k i')) * Y i' 0 =
      (P * Y) i 0 := by
    simp only [P]
    rw [Matrix.mul_apply]
    rfl
  rw [h5, hY]

private lemma kernel_vec {m n r : ℕ} (hr : r ≤ m) (F : Matrix (Fin m) (Fin (n+1)) ℚ) (k : Fin r → Fin n)
    (hk : StrictMono k)
    (hprev : ∀ (i : Fin r) (j : Fin n), (j:ℕ) < (k i : ℕ) → F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc j) = 0)
    (hk1 : ∀ i : Fin r, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc (k i)) ≠ 0)
    (s : Fin n) (hs : ∀ i : Fin r, k i ≠ s) :
    ∃ z : Fin r → ℚ,
      ∀ i : Fin r, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc s) +
        ∑ i', F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc (k i')) * z i' = 0 := by
  classical
  set P : Matrix (Fin r) (Fin r) ℚ :=
    F.submatrix (fun i : Fin r => ⟨i, lt_of_lt_of_le i.isLt hr⟩) (fun i : Fin r => Fin.castSucc (k i)) with hP
  have hPdet : P.det ≠ 0 := by
    have htri : Matrix.BlockTriangular P (id : Fin r → Fin r) := by
      intro a b hab
      exact hprev a (k b) (hk hab)
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => hk1 a)
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  let c : Fin r → ℚ := fun i => F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc s)
  let z : Fin r → ℚ := fun i => (P⁻¹ *ᵥ (-c)) i
  refine ⟨z, ?_⟩
  intro i
  have h1 : (P *ᵥ z) i = (-c) i := by
    have : P *ᵥ z = P *ᵥ (P⁻¹ *ᵥ (-c)) := rfl
    rw [this, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  simp only [Matrix.mulVec, dotProduct, hP, Matrix.submatrix_apply] at h1
  simp only [c, Pi.neg_apply] at h1
  rw [← neg_eq_iff_add_eq_zero]
  rw [← h1]

private lemma k_surjective {n r : ℕ} (hrn : r = n) (k : Fin r → Fin n) (hk : StrictMono k) :
    ∀ j : Fin n, ∃ i : Fin r, k i = j := by
  subst hrn
  have himg : Finset.image k Finset.univ = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ hk.injective]
  intro j
  have : j ∈ Finset.image k Finset.univ := by rw [himg]; exact Finset.mem_univ j
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp this
  exact ⟨i, hi⟩

private lemma uniq_sol {m n r : ℕ} (hr : r ≤ m) (F : Matrix (Fin m) (Fin (n+1)) ℚ) (k : Fin r → Fin n)
    (hk : StrictMono k) (hsurj : ∀ j : Fin n, ∃ i : Fin r, k i = j)
    (hprev : ∀ (i : Fin r) (j : Fin n), (j:ℕ) < (k i : ℕ) → F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc j) = 0)
    (hk1 : ∀ i : Fin r, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc (k i)) ≠ 0)
    (W : Matrix (Fin n) (Fin 1) ℚ) (hW : F.submatrix id Fin.castSucc * W = 0) : W = 0 := by
  classical
  set P : Matrix (Fin r) (Fin r) ℚ :=
    F.submatrix (fun i : Fin r => ⟨i, lt_of_lt_of_le i.isLt hr⟩) (fun i : Fin r => Fin.castSucc (k i)) with hP
  have hPdet : P.det ≠ 0 := by
    have htri : Matrix.BlockTriangular P (id : Fin r → Fin r) := by
      intro a b hab
      exact hprev a (k b) (hk hab)
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => hk1 a)
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hPdet
  let W' : Matrix (Fin r) (Fin 1) ℚ := fun i _ => W (k i) 0
  have hPW' : P * W' = 0 := by
    ext i jj
    fin_cases jj
    rw [Matrix.zero_apply]
    have hrow := congrFun (congrFun hW ⟨i, lt_of_lt_of_le i.isLt hr⟩) 0
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.zero_apply] at hrow
    show ∑ x, P i x * W' x 0 = 0
    simp only [P, W', Matrix.submatrix_apply]
    have hrow2 : ∑ x : Fin n, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc x) * W x 0 = 0 := hrow
    have himg2 : Finset.image k Finset.univ = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ hk.injective]
      have hcard' : Fintype.card (Fin n) ≤ Fintype.card (Fin r) :=
        Fintype.card_le_of_surjective k hsurj
      simpa using hcard'
    have h3 : ∑ x : Fin n, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc x) * W x 0 =
        ∑ x ∈ Finset.image k Finset.univ,
          F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc x) * W x 0 := by
      rw [himg2]
    rw [h3, Finset.sum_image (fun aa _ bb _ hab => hk.injective hab)] at hrow2
    exact hrow2
  have hW' : W' = 0 := by
    have h1 : P⁻¹ * (P * W') = P⁻¹ * (0 : Matrix (Fin r) (Fin 1) ℚ) := by rw [hPW']
    have h2 : P⁻¹ * (P * W') = (P⁻¹ * P) * W' := (Matrix.mul_assoc _ _ _).symm
    rw [h2, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_zero] at h1
    exact h1
  ext j jj
  fin_cases jj
  obtain ⟨i, hi⟩ := hsurj j
  rw [Matrix.zero_apply]
  have := congrFun (congrFun hW' i) ⟨0, by omega⟩
  rw [← hi]
  simpa [W'] using this
/-- 17. Theorem: for a system reduced by equation additions to a REF-type form with
`r` pivots in columns `k₁ < ⋯ < k_r ≤ n`: if `b'_{r+1} ≠ 0` it is unsolvable; if
`b'_{r+1} = 0` it is solvable, uniquely if `r = n` and non-uniquely if `r < n`.

Encoding: `r ≤ m` throughout; when `r = m` the row `r + 1` does not exist, so the
equation `0 = b'_{r+1}` does not appear -- this is encoded by the branch `r = m`, in
which the system is always solvable. In the branch `r < m` the row `r + 1` exists and
the statement is the one above (with `r < n` or `r = n` splitting uniqueness). -/
theorem solvability_of_ref_system (m n r : ℕ) (hr : r ≤ m)
    (F : Matrix (Fin m) (Fin (n + 1)) ℚ) (k : Fin r → Fin n) (hk : StrictMono k)
    (hF : IsREF F)
    (hpiv : ∀ i : Fin r, pivot F ⟨i, lt_of_lt_of_le i.isLt hr⟩ = ((k i : ℕ) : WithTop ℕ))
    (hzero : ∀ (i : ℕ) (hi : r ≤ i) (hj : i < m) (j : Fin n), F ⟨i, hj⟩ (Fin.castSucc j) = 0) :
    (∀ hrm : r < m,
        (F ⟨r, hrm⟩ (Fin.last n) ≠ 0 →
            ¬ eqSystem (F.submatrix id Fin.castSucc) (F.submatrix id (fun _ : Fin 1 => Fin.last n))) ∧
        (F ⟨r, hrm⟩ (Fin.last n) = 0 →
            eqSystem (F.submatrix id Fin.castSucc) (F.submatrix id (fun _ : Fin 1 => Fin.last n)) ∧
            (r = n → ∀ X Y : Matrix (Fin n) (Fin 1) ℚ,
              F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n) →
              F.submatrix id Fin.castSucc * Y = F.submatrix id (fun _ : Fin 1 => Fin.last n) →
                X = Y) ∧
            (r < n → ∃ X Y : Matrix (Fin n) (Fin 1) ℚ, X ≠ Y ∧
              F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n) ∧
              F.submatrix id Fin.castSucc * Y = F.submatrix id (fun _ : Fin 1 => Fin.last n)))) ∧
    (∀ hrm : r = m,
        eqSystem (F.submatrix id Fin.castSucc) (F.submatrix id (fun _ : Fin 1 => Fin.last n)) ∧
        (r = n → ∀ X Y : Matrix (Fin n) (Fin 1) ℚ,
          F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n) →
          F.submatrix id Fin.castSucc * Y = F.submatrix id (fun _ : Fin 1 => Fin.last n) →
            X = Y) ∧
        (r < n → ∃ X Y : Matrix (Fin n) (Fin 1) ℚ, X ≠ Y ∧
          F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n) ∧
          F.submatrix id Fin.castSucc * Y = F.submatrix id (fun _ : Fin 1 => Fin.last n))) := by
  classical
  constructor
  · intro hrm
    have hr' : r < m := hrm
    constructor
    · intro hb
      rintro ⟨X, hX⟩
      have h1 := congrFun (congrFun hX ⟨r, hr'⟩) ⟨0, by omega⟩
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at h1
      have hhalf : ∑ j : Fin n,
          F ⟨r, hr'⟩ (Fin.castSucc j) * X j ⟨0, by omega⟩ = 0 := by
        rw [Finset.sum_eq_zero]
        intro j _
        rw [hzero r (by omega) hr' j, zero_mul]
      rw [hhalf] at h1
      exact hb h1.symm
    · -- (2) r < m and b'_{r+1} = 0
      intro hb
      have hk1 : ∀ i : Fin r, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc (k i)) ≠ 0 :=
        fun i => pivot_pos F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc (k i)) (hpiv i)
      have hprev : ∀ (i : Fin r) (j : Fin n), (j:ℕ) < (k i : ℕ) →
          F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc j) = 0 := by
        intro i j hj
        by_contra hcontra
        have h0 : pivot F ⟨i, lt_of_lt_of_le i.isLt hr⟩ ≤ ((j : Fin n) : WithTop ℕ) := by
          have hp : ∃ c : Fin (n+1), F ⟨i, lt_of_lt_of_le i.isLt hr⟩ c ≠ 0 := ⟨Fin.castSucc j, hcontra⟩
          rw [pivot, dif_pos hp]
          have hmem : Fin.castSucc j ∈ Finset.univ.filter
              (fun c : Fin (n+1) => F ⟨i, lt_of_lt_of_le i.isLt hr⟩ c ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcontra⟩
          exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ hmem)
        rw [hpiv i] at h0
        exact absurd (WithTop.coe_le_coe.mp h0) (not_le.mpr hj)
      obtain ⟨X, hXs, hX⟩ := forward_subst hr F k hk hprev hk1
      have hX' : ∀ i : Fin r, ∑ j : Fin n, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.castSucc j) * X j 0 =
          F ⟨i, lt_of_lt_of_le i.isLt hr⟩ (Fin.last n) := hX
      obtain ⟨rt, hrt, h1, h2, h3⟩ := hF
      have hrowr : ∀ j, F ⟨r, hr'⟩ j = 0 := by
        intro j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · exact hzero r (le_refl _) hr' j'
        · exact hb
      have hpivr_top : pivot F ⟨r, hr'⟩ = ⊤ :=
        (pivot_eq_top_iff F _).mpr hrowr
      have hrt_le : rt ≤ r := by
        by_contra hlt
        have hlt' : r < rt := not_le.mp hlt
        have hcontra := h1 r hlt'
        rw [hpivr_top] at hcontra
        exact absurd hcontra (lt_irrefl _)
      have hrowzero : ∀ (i : ℕ) (hi : r ≤ i) (hm : i < m) (j : Fin (n+1)), F ⟨i, hm⟩ j = 0 := by
        intro i hi hm j
        have htop := h3 i (le_trans hrt_le hi) hm
        exact (pivot_eq_top_iff F _).mp htop j
      have hXsol : F.submatrix id Fin.castSucc * X =
          F.submatrix id (fun _ : Fin 1 => Fin.last n) := by
        ext i jj
        fin_cases jj
        by_cases hi : (i:ℕ) < r
        · have hxi := hX' ⟨i, hi⟩
          simpa [Matrix.mul_apply, Matrix.submatrix_apply] using hxi
        · have h1' : ∑ j, F i (Fin.castSucc j) * X j 0 = 0 := by
            rw [Finset.sum_eq_zero]
            intro j _
            rw [hrowzero i (by omega) i.isLt (Fin.castSucc j), zero_mul]
          have h2' : F i (Fin.last n) = 0 := hrowzero i (by omega) i.isLt (Fin.last n)
          show ∑ j, F i j.castSucc * X j 0 = F i (Fin.last n)
          rw [h1', h2']
      refine ⟨⟨X, hXsol⟩, ?_, ?_⟩
      · intro hrn Y Z hY hZ
        have hdiff : F.submatrix id Fin.castSucc * (Y - Z) = 0 := by
          rw [Matrix.mul_sub, hY, hZ, sub_self]
        have hYZ : Y - Z = 0 := uniq_sol hr F k hk (k_surjective hrn k hk) hprev hk1 _ hdiff
        rw [sub_eq_zero] at hYZ
        exact hYZ
      · intro hrn
        obtain ⟨s, hs⟩ := exists_nonpivot_col hrn k hk
        obtain ⟨z, hz⟩ := kernel_vec hr F k hk hprev hk1 s hs
        let v : Matrix (Fin n) (Fin 1) ℚ := fun j _ =>
          if j = s then 1 else ∑ i : Fin r, if k i = j then z i else 0
        have hv0 : v ≠ 0 := by
          intro hc
          have := congrFun (congrFun hc s) ⟨0, by omega⟩
          simp [v] at this
        have hvker : F.submatrix id Fin.castSucc * v = 0 := by
          ext i jj
          fin_cases jj
          rw [Matrix.zero_apply]
          show ∑ j, F i (Fin.castSucc j) * v j 0 = 0
          by_cases hi : (i:ℕ) < r
          · have hvs : v s 0 = 1 := by simp [v]
            have hvk : ∀ i' : Fin r, v (k i') 0 = z i' := by
              intro i'
              have hnks : k i' ≠ s := hs i'
              have hsum : (∑ a : Fin r, if k a = k i' then z a else 0) = z i' := by
                rw [Finset.sum_eq_single i']
                · rw [if_pos rfl]
                · intro b _ hb
                  rw [if_neg (fun hc => hb (hk.injective hc))]
                · intro hc
                  exact absurd (Finset.mem_univ i') hc
              simp only [v, if_neg hnks, hsum]
            have hother : ∀ j : Fin n, j ≠ s → (∀ i' : Fin r, k i' ≠ j) → v j 0 = 0 := by
              intro j hjs hjk
              simp only [v]
              rw [if_neg hjs]
              apply Finset.sum_eq_zero
              intro a _
              rw [if_neg]
              intro hc
              exact hjk a hc
            have hsum_split : ∑ j, F i (Fin.castSucc j) * v j 0 =
                F i (Fin.castSucc s) * v s 0 +
                  ∑ i' : Fin r, F i (Fin.castSucc (k i')) * v (k i') 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
              congr 1
              have h1 : ∑ j ∈ Finset.univ.erase s, F i (Fin.castSucc j) * v j 0 =
                  ∑ j ∈ Finset.univ.image k, F i (Fin.castSucc j) * v j 0 := by
                symm
                apply Finset.sum_subset
                · intro x hx
                  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
                  exact Finset.mem_erase.mpr ⟨hs a, Finset.mem_univ _⟩
                · intro x hx hx'
                  have hx'' : x ≠ s ∧ ∀ a : Fin r, k a ≠ x := by
                    rw [Finset.mem_erase] at hx
                    exact ⟨hx.1, fun a ha => hx' (ha ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)⟩
                  rw [hother x hx''.1 hx''.2, mul_zero]
              rw [h1, Finset.sum_image (fun a _ b _ hab => hk.injective hab)]
            rw [hsum_split, hvs, mul_one, ← Finset.sum_congr rfl (fun i' _ => by rw [hvk i'])]
            exact hz ⟨i, hi⟩
          · rw [Finset.sum_eq_zero]
            intro j _
            rw [hzero i (by omega) i.isLt j, zero_mul]
        refine ⟨X, X + v, ?_, hXsol, ?_⟩
        · intro hc
          apply hv0
          have := congrArg (fun M => M - X) hc
          simpa using this.symm
        · rw [Matrix.mul_add, hXsol, hvker, add_zero]
  · intro hrm
    subst hrm
    have hk1 : ∀ i : Fin r, F ⟨i, i.isLt⟩ (Fin.castSucc (k i)) ≠ 0 :=
      fun i => pivot_pos F i (Fin.castSucc (k i)) (hpiv i)
    have hprev : ∀ (i : Fin r) (j : Fin n), (j:ℕ) < (k i : ℕ) →
        F ⟨i, i.isLt⟩ (Fin.castSucc j) = 0 := by
      intro i j hj
      by_contra hcontra
      have h0 : pivot F i ≤ ((j : Fin n) : WithTop ℕ) := by
        have hp : ∃ c : Fin (n+1), F i c ≠ 0 := ⟨Fin.castSucc j, hcontra⟩
        rw [pivot, dif_pos hp]
        have hmem : Fin.castSucc j ∈ Finset.univ.filter
            (fun c : Fin (n+1) => F i c ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcontra⟩
        exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ hmem)
      rw [hpiv i] at h0
      exact absurd (WithTop.coe_le_coe.mp h0) (not_le.mpr hj)
    obtain ⟨X, hXs, hX⟩ := forward_subst (le_refl r) F k hk hprev hk1
    have hX' : ∀ i : Fin r, ∑ j : Fin n, F ⟨i, i.isLt⟩ (Fin.castSucc j) * X j 0 =
        F ⟨i, i.isLt⟩ (Fin.last n) := hX
    have hXsol : F.submatrix id Fin.castSucc * X =
        F.submatrix id (fun _ : Fin 1 => Fin.last n) := by
      ext i jj
      fin_cases jj
      simpa [Matrix.mul_apply, Matrix.submatrix_apply] using hX' i
    refine ⟨⟨X, hXsol⟩, ?_, ?_⟩
    · intro hrn Y Z hY hZ
      have hdiff : F.submatrix id Fin.castSucc * (Y - Z) = 0 := by
        rw [Matrix.mul_sub, hY, hZ, sub_self]
      have hYZ : Y - Z = 0 := uniq_sol (le_refl r) F k hk (k_surjective hrn k hk) hprev hk1 _ hdiff
      rw [sub_eq_zero] at hYZ
      exact hYZ
    · intro hrn
      obtain ⟨s, hs⟩ := exists_nonpivot_col hrn k hk
      obtain ⟨z, hz⟩ := kernel_vec (le_refl r) F k hk hprev hk1 s hs
      let v : Matrix (Fin n) (Fin 1) ℚ := fun j _ =>
        if j = s then 1 else ∑ i : Fin r, if k i = j then z i else 0
      have hv0 : v ≠ 0 := by
        intro hc
        have := congrFun (congrFun hc s) ⟨0, by omega⟩
        simp [v] at this
      have hvker : F.submatrix id Fin.castSucc * v = 0 := by
        ext i jj
        fin_cases jj
        rw [Matrix.zero_apply]
        show ∑ j, F i (Fin.castSucc j) * v j 0 = 0
        have hvs : v s 0 = 1 := by simp [v]
        have hvk : ∀ i' : Fin r, v (k i') 0 = z i' := by
          intro i'
          have hnks : k i' ≠ s := hs i'
          have hsum : (∑ a : Fin r, if k a = k i' then z a else 0) = z i' := by
            rw [Finset.sum_eq_single i']
            · rw [if_pos rfl]
            · intro b _ hb
              rw [if_neg (fun hc => hb (hk.injective hc))]
            · intro hc
              exact absurd (Finset.mem_univ i') hc
          simp only [v, if_neg hnks, hsum]
        have hother : ∀ j : Fin n, j ≠ s → (∀ i' : Fin r, k i' ≠ j) → v j 0 = 0 := by
          intro j hjs hjk
          simp only [v]
          rw [if_neg hjs]
          apply Finset.sum_eq_zero
          intro a _
          rw [if_neg]
          intro hc
          exact hjk a hc
        have hsum_split : ∑ j, F i (Fin.castSucc j) * v j 0 =
            F i (Fin.castSucc s) * v s 0 +
              ∑ i' : Fin r, F i (Fin.castSucc (k i')) * v (k i') 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
          congr 1
          have h1 : ∑ j ∈ Finset.univ.erase s, F i (Fin.castSucc j) * v j 0 =
              ∑ j ∈ Finset.univ.image k, F i (Fin.castSucc j) * v j 0 := by
            symm
            apply Finset.sum_subset
            · intro x hx
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_erase.mpr ⟨hs a, Finset.mem_univ _⟩
            · intro x hx hx'
              have hx'' : x ≠ s ∧ ∀ a : Fin r, k a ≠ x := by
                rw [Finset.mem_erase] at hx
                exact ⟨hx.1, fun a ha => hx' (ha ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)⟩
              rw [hother x hx''.1 hx''.2, mul_zero]
          rw [h1, Finset.sum_image (fun a _ b _ hab => hk.injective hab)]
        rw [hsum_split, hvs, mul_one, ← Finset.sum_congr rfl (fun i' _ => by rw [hvk i'])]
        exact hz i
      refine ⟨X, X + v, ?_, hXsol, ?_⟩
      · intro hc
        apply hv0
        have := congrArg (fun M => M - X) hc
        simpa using this.symm
      · rw [Matrix.mul_add, hXsol, hvker, add_zero]

private lemma eqSystem_submatrix_iff_of_rowAddReach {m n : ℕ}
    {G F : Matrix (Fin m) (Fin (n + 1)) ℚ} (h : RowAddReach G F)
    (X : Matrix (Fin n) (Fin 1) ℚ) :
    (G.submatrix id Fin.castSucc * X = G.submatrix id (fun _ : Fin 1 => Fin.last n) ↔
      F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n)) := by
  induction h with
  | refl => exact Iff.rfl
  | step h p q s hpq ih =>
    rename_i H
    have hL : (H.updateRow q (fun j => H q j + s * H p j)).submatrix id Fin.castSucc =
        rowAddSub (H.submatrix id Fin.castSucc) p q s := by
      ext i j
      by_cases hi : i = q <;>
        simp [rowAddSub, Matrix.submatrix_apply, Matrix.updateRow_apply, hi]
    have hR : (H.updateRow q (fun j => H q j + s * H p j)).submatrix
        id (fun _ : Fin 1 => Fin.last n) =
        rowAddSub (H.submatrix id (fun _ : Fin 1 => Fin.last n)) p q s := by
      ext i j
      fin_cases j
      by_cases hi : i = q <;>
        simp [rowAddSub, Matrix.submatrix_apply, Matrix.updateRow_apply, hi]
    rw [hL, hR]
    exact ih.trans (solutions_invariant_of_rowAdd m n _ _ p q hpq s X)

/-- Companion to `solvability_of_ref_system` covering the reduction clause of
item 17: if row additions reduce the augmented matrix `G = [A, B]` to the REF matrix
`F` (with pivots in columns `k₁ < ⋯ < k_r ≤ n` and zero rows below row `r`), then the
original system `A X = B` and the REF system encoded by `F` have exactly the same
solutions, and the solvability/uniqueness conclusions hold for that common system. -/
theorem solvability_of_ref_system_from_matrix (m n r : ℕ) (hr : r ≤ m)
    (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin 1) ℚ)
    (F : Matrix (Fin m) (Fin (n + 1)) ℚ) (k : Fin r → Fin n) (hk : StrictMono k)
    (hreach : RowAddReach (blockConcat A B) F)
    (hF : IsREF F)
    (hpiv : ∀ i : Fin r, pivot F ⟨i, lt_of_lt_of_le i.isLt hr⟩ = ((k i : ℕ) : WithTop ℕ))
    (hzero : ∀ (i : ℕ) (hi : r ≤ i) (hj : i < m) (j : Fin n), F ⟨i, hj⟩ (Fin.castSucc j) = 0) :
    (∀ X : Matrix (Fin n) (Fin 1) ℚ, (A * X = B ↔
      F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n))) ∧
    (∀ hrm : r < m,
        (F ⟨r, hrm⟩ (Fin.last n) ≠ 0 →
            ¬ eqSystem (F.submatrix id Fin.castSucc) (F.submatrix id (fun _ : Fin 1 => Fin.last n))) ∧
        (F ⟨r, hrm⟩ (Fin.last n) = 0 →
            eqSystem (F.submatrix id Fin.castSucc) (F.submatrix id (fun _ : Fin 1 => Fin.last n)) ∧
            (r = n → ∀ X Y : Matrix (Fin n) (Fin 1) ℚ,
              F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n) →
              F.submatrix id Fin.castSucc * Y = F.submatrix id (fun _ : Fin 1 => Fin.last n) →
                X = Y) ∧
            (r < n → ∃ X Y : Matrix (Fin n) (Fin 1) ℚ, X ≠ Y ∧
              F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n) ∧
              F.submatrix id Fin.castSucc * Y = F.submatrix id (fun _ : Fin 1 => Fin.last n)))) ∧
    (∀ hrm : r = m,
        eqSystem (F.submatrix id Fin.castSucc) (F.submatrix id (fun _ : Fin 1 => Fin.last n)) ∧
        (r = n → ∀ X Y : Matrix (Fin n) (Fin 1) ℚ,
          F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n) →
          F.submatrix id Fin.castSucc * Y = F.submatrix id (fun _ : Fin 1 => Fin.last n) →
            X = Y) ∧
        (r < n → ∃ X Y : Matrix (Fin n) (Fin 1) ℚ, X ≠ Y ∧
          F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n) ∧
          F.submatrix id Fin.castSucc * Y = F.submatrix id (fun _ : Fin 1 => Fin.last n))) := by
  have hbcA : (blockConcat A B).submatrix id Fin.castSucc = A := by
    ext i j
    have h : finSumFinEquiv.symm j.castSucc = Sum.inl j := finSumFinEquiv_symm_apply_castAdd j
    simp only [blockConcat, Matrix.submatrix_apply, id, h]
    rfl
  have hbcB : (blockConcat A B).submatrix id (fun _ : Fin 1 => Fin.last n) = B := by
    ext i j
    fin_cases j
    have h : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := finSumFinEquiv_symm_last
    simp only [blockConcat, Matrix.submatrix_apply, id, h]
    rfl
  have hequiv : ∀ X : Matrix (Fin n) (Fin 1) ℚ,
      (A * X = B ↔ F.submatrix id Fin.castSucc * X =
        F.submatrix id (fun _ : Fin 1 => Fin.last n)) := by
    intro X
    have hinv := eqSystem_submatrix_iff_of_rowAddReach hreach X
    rw [hbcA, hbcB] at hinv
    exact hinv
  exact ⟨hequiv, solvability_of_ref_system m n r hr F k hk hF hpiv hzero⟩

/-- Existence part of the reduction clause of item 17: the augmented matrix
`[A, B]` can always be reduced by finitely many row additions to some REF matrix `F`,
so `solvability_of_ref_system_from_matrix` applies to such an `F`. -/
theorem exists_ref_reduction_of_eqSystem (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin 1) ℚ) :
    ∃ F : Matrix (Fin m) (Fin (n + 1)) ℚ, RowAddReach (blockConcat A B) F ∧ IsREF F :=
  exists_ref_of_rowAddReach m (n + 1) (blockConcat A B)

/-- 18. Theorem: for a REF matrix `F` with `r` nonzero rows, `rank(F) = r`. -/
theorem rank_of_ref (m n r : ℕ) (F : Matrix (Fin m) (Fin n) ℚ) (hr : r ≤ m)
    (hF : IsREF F)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot F ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤)
    (hmono : ∀ i : ℕ, (hi : i + 1 < r) →
      pivot F ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ <
        pivot F ⟨i + 1, lt_of_lt_of_le hi hr⟩)
    (hzero : ∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot F ⟨i, hi⟩ = ⊤) :
    rank F = r := by
  classical
  -- choose the pivot column of each of the first r rows
  have hex : ∀ i : Fin r, ∃ k : Fin n, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ k ≠ 0 ∧
      (∀ j : Fin n, (j:ℕ) < (k:ℕ) → F ⟨i, lt_of_lt_of_le i.isLt hr⟩ j = 0) := by
    intro i
    have hpi : pivot F ⟨i, lt_of_lt_of_le i.isLt hr⟩ < ⊤ := hpiv i i.isLt
    have hne : ∃ j : Fin n, F ⟨i, lt_of_lt_of_le i.isLt hr⟩ j ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact absurd ((pivot_eq_top_iff F ⟨i, _⟩).mpr hc) hpi.ne
    obtain ⟨j, hj⟩ := hne
    set S := Finset.univ.filter (fun j : Fin n => F ⟨i, lt_of_lt_of_le i.isLt hr⟩ j ≠ 0) with hS
    have hSne : S.Nonempty := ⟨j, by simp [hS, hj]⟩
    have hmem := Finset.min'_mem S hSne
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    refine ⟨S.min' hSne, hmem, ?_⟩
    intro j hj
    by_contra hc
    have hmem2 : j ∈ S := by
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc
    have h1 := Finset.min'_le S j hmem2
    omega
  choose k hkne hkmin using hex
  have hmono' : ∀ (a : ℕ) (ha : a < r) (b : ℕ) (hb : b < r), a < b →
      pivot F ⟨a, lt_of_lt_of_le ha hr⟩ < pivot F ⟨b, lt_of_lt_of_le hb hr⟩ := by
    intro a ha b hb hab
    induction b, hab using Nat.le_induction with
    | base => exact hmono a (by omega)
    | succ b hab ih =>
      exact lt_trans (ih (by omega)) (hmono b (by omega))
  have hchain : ∀ (a : ℕ) (ha : a < r) (b : ℕ) (hb : b < r), a < b →
      pivot F ⟨a, lt_of_lt_of_le ha hr⟩ < pivot F ⟨b, lt_of_lt_of_le hb hr⟩ := by
    intro a ha b hb hab
    exact hmono' a ha b hb hab
  have hkmono : StrictMono k := by
    intro a b hab
    have hlt := hchain a a.isLt b b.isLt hab
    rw [pivot_eq_of_ne_zero_of_lt F _ (hkne a) (hkmin a), 
        pivot_eq_of_ne_zero_of_lt F _ (hkne b) (hkmin b)] at hlt
    exact_mod_cast hlt
  -- lower bound: the pivot columns are linearly independent
  have hli : LinearIndependent ℚ (fun b : Fin r => F.col (k b)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    set v0 : Fin m → ℚ := 0 with hv0
    have hsum' : ∑ i, g i • F.col (k i) = v0 := hsum
    have hdet : (F.submatrix (fun a : Fin r => ⟨a, lt_of_lt_of_le a.isLt hr⟩) k).det ≠ (0 : ℚ) := by
      have htri : Matrix.BlockTriangular
          (F.submatrix (fun a : Fin r => ⟨a, lt_of_lt_of_le a.isLt hr⟩) k) (id : Fin r → Fin r) := by
        intro a b hab
        exact hkmin a (k b) (by simpa using hkmono hab)
      rw [Matrix.det_of_upperTriangular htri]
      exact Finset.prod_ne_zero_iff.mpr (fun a _ => hkne a)
    have hD := Matrix.linearIndependent_cols_of_det_ne_zero hdet
    rw [Fintype.linearIndependent_iff] at hD
    intro b
    have hgoal := hD g ?_ b
    · exact hgoal
    · ext a
      have := congrFun hsum' ⟨a, lt_of_lt_of_le a.isLt hr⟩
      simpa [Matrix.col, Matrix.submatrix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hlow : r ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range F.col)) := by
    have hcard : Fintype.card (Fin r) = Set.finrank ℚ (Set.range (fun b : Fin r => F.col (k b))) :=
      linearIndependent_iff_card_eq_finrank_span.mp hli
    have hsub : Set.range (fun b : Fin r => F.col (k b)) ⊆
        (Submodule.span ℚ (Set.range F.col) : Set (Fin m → ℚ)) := by
      rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨k b, rfl⟩
    have hle : Set.finrank ℚ (Set.range (fun b : Fin r => F.col (k b))) ≤
        Set.finrank ℚ (Submodule.span ℚ (Set.range F.col) : Set (Fin m → ℚ)) :=
      Set.finrank_mono hsub
    have h5 := finrank_span_eq (Submodule.span ℚ (Set.range F.col))
    simp only [Fintype.card_fin] at hcard
    omega
  -- upper bound via the transpose: only r nonzero rows
  have hrow : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, F i j = 0 := by
    intro i hi j
    exact (pivot_eq_top_iff F i).mp (hzero i hi i.isLt) j
  have hup : Module.finrank ℚ (Submodule.span ℚ (Set.range F.col)) ≤ r := by
    have htrans := rank_transpose m n F
    -- work with Fᵀ
    have hspan : Submodule.span ℚ (Set.range Fᵀ.col) =
        Submodule.span ℚ (Set.range (fun i : Fin r => Fᵀ.col ⟨i, lt_of_lt_of_le i.isLt hr⟩)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : (i:ℕ) < r
        · exact Submodule.subset_span ⟨⟨i, hi⟩, by simp⟩
        · push_neg at hi
          have hz : Fᵀ.col i = 0 := by
            funext a
            simp only [Matrix.col, Matrix.transpose_apply]
            exact hrow i hi a
          rw [hz]
          exact Submodule.zero_mem _
      · apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨i, lt_of_lt_of_le i.isLt hr⟩, by simp⟩
    have hfin := finrank_span_eq (Submodule.span ℚ (Set.range Fᵀ.col))
    have h7 := finrank_range_le_card (R := ℚ) (b := fun i : Fin r => Fᵀ.col ⟨i, lt_of_lt_of_le i.isLt hr⟩)
    simp only [Fintype.card_fin] at h7
    calc Module.finrank ℚ (Submodule.span ℚ (Set.range F.col))
        = Module.finrank ℚ (Submodule.span ℚ (Set.range Fᵀ.col)) := by
          rw [← rank_finrank_span F, htrans, rank_finrank_span Fᵀ]
      _ = Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i : Fin r => Fᵀ.col ⟨i, lt_of_lt_of_le i.isLt hr⟩))) := by
          rw [hspan]
      _ ≤ r := h7
  rw [rank_finrank_span F]
  exact le_antisymm hup hlow

private lemma bc_cast19 (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin 1) ℚ)
    (i : Fin m) (j : Fin n) : blockConcat A B i j.castSucc = A i j := by
  have h : finSumFinEquiv.symm j.castSucc = Sum.inl j := finSumFinEquiv_symm_apply_castAdd j
  simp only [blockConcat, Matrix.submatrix_apply, id, h]
  rfl

private lemma bc_last19 (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin 1) ℚ)
    (i : Fin m) : blockConcat A B i (Fin.last n) = B i 0 := by
  have h : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := finSumFinEquiv_symm_last
  simp only [blockConcat, Matrix.submatrix_apply, id, h]
  rfl

private lemma rowAddReach_sub_cast19 {m n : ℕ} {X Y : Matrix (Fin m) (Fin (n + 1)) ℚ}
    (h : RowAddReach X Y) :
    RowAddReach (X.submatrix id Fin.castSucc) (Y.submatrix id Fin.castSucc) := by
  induction h with
  | refl => exact RowAddReach.refl _
  | step hab p q s hpq ih =>
    rename_i Z
    have hupd : (Z.updateRow q (fun j => Z q j + s * Z p j)).submatrix id Fin.castSucc =
        (Z.submatrix id Fin.castSucc).updateRow q
          (fun j => (Z.submatrix id Fin.castSucc) q j + s * (Z.submatrix id Fin.castSucc) p j) := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, id]
    rw [hupd]
    exact RowAddReach.step ih p q s hpq

private lemma rowAddReach_rank_eq19 {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℚ}
    (h : RowAddReach A B) : rank A = rank B := by
  have hbridge : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ), rank A = A.rank := by
    intro m n A
    rw [rank_finrank_span, Matrix.rank_eq_finrank_span_cols]
  have hstep : ∀ {X Y : Matrix (Fin m) (Fin n) ℚ}, RowAddReach X Y → rank Y = rank X := by
    intro X Y hXY
    induction hXY with
    | refl => rfl
    | step hab p q s hpq ih =>
      rename_i Z
      have hdet : ((1 : Matrix (Fin m) (Fin m) ℚ).updateRow q
          (fun j => (1 : Matrix (Fin m) (Fin m) ℚ) q j + s * (1 : Matrix (Fin m) (Fin m) ℚ) p j)).det = 1 := by
        have := Matrix.det_updateRow_add_smul_self (1 : Matrix (Fin m) (Fin m) ℚ) hpq.symm s
        simpa using this
      have hvec : ((fun j => (1 : Matrix (Fin m) (Fin m) ℚ) q j + s * (1 : Matrix (Fin m) (Fin m) ℚ) p j) ᵥ* Z)
          = fun j => Z q j + s * Z p j := by
        ext j
        simp only [Matrix.vecMul, dotProduct, Matrix.one_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, add_mul]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single q]
          · simp
          · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
          · intro h; exact absurd (Finset.mem_univ q) h
        · rw [Finset.sum_eq_single p]
          · simp
          · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
          · intro h; exact absurd (Finset.mem_univ p) h
      have hmul : (1 : Matrix (Fin m) (Fin m) ℚ).updateRow q
            (fun j => (1 : Matrix (Fin m) (Fin m) ℚ) q j + s * (1 : Matrix (Fin m) (Fin m) ℚ) p j) * Z
          = Z.updateRow q (fun j => Z q j + s * Z p j) := by
        rw [Matrix.updateRow_mul, Matrix.one_mul, hvec]
      have h2 : (Z.updateRow q (fun j => Z q j + s * Z p j)).rank = Z.rank := by
        rw [← hmul]
        exact Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [hdet]; exact isUnit_one)
      rw [hbridge, h2, ← hbridge Z]
      exact ih
  exact (hstep h).symm

private lemma rowAddReach_blockConcat19 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {B : Matrix (Fin m) (Fin 1) ℚ} {G' : Matrix (Fin m) (Fin (n + 1)) ℚ}
    (hG : RowAddReach (blockConcat A B) G') : RowAddReach A (G'.submatrix id Fin.castSucc) := by
  have h := rowAddReach_sub_cast19 hG
  have hfr : (blockConcat A B).submatrix id Fin.castSucc = A := by
    ext i j
    exact bc_cast19 m n A B i j
  rw [hfr] at h
  exact h

private lemma pivot_sub_eq19 {m n : ℕ} (G' : Matrix (Fin m) (Fin (n + 1)) ℚ) (i : Fin m)
    (h : pivot G' i < ((n : ℕ) : WithTop ℕ)) :
    pivot (G'.submatrix id Fin.castSucc) i = pivot G' i := by
  have hne : pivot G' i ≠ ⊤ := ne_of_lt (lt_of_lt_of_le h le_top)
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨k, hk⟩
  have hkn : k < n := WithTop.coe_lt_coe.mp (hk ▸ h)
  set kk : Fin n := ⟨k, hkn⟩ with hkk
  have hk2 : pivot G' i = (((kk : Fin n).castSucc) : WithTop ℕ) := by
    rw [← hk]
    rfl
  have hne0 : G' i kk.castSucc ≠ 0 := pivot_pos G' i kk.castSucc hk2
  have hzero : ∀ j : Fin n, (j:ℕ) < (kk:ℕ) →
      (G'.submatrix id Fin.castSucc) i j = 0 := by
    intro j hj
    have h2 : ((Fin.castSucc j : Fin (n+1)) : WithTop ℕ) < pivot G' i := by
      rw [hk2]; exact WithTop.coe_lt_coe.mpr hj
    have := eq_zero_of_lt_pivot G' i h2
    simpa [Matrix.submatrix_apply] using this
  have hne0' : (G'.submatrix id Fin.castSucc) i kk ≠ 0 := by
    simpa [Matrix.submatrix_apply] using hne0
  have h1 := pivot_eq_of_ne_zero_of_lt (G'.submatrix id Fin.castSucc) i hne0' hzero
  rw [h1, hk2]
  rfl

private lemma lt_of_pivot_ne_top19 {m n : ℕ} (G' : Matrix (Fin m) (Fin (n + 1)) ℚ)
    {rt : ℕ} (h3 : ∀ i : ℕ, rt ≤ i → (hi : i < m) → pivot G' ⟨i, hi⟩ = ⊤)
    {i : ℕ} (hi : i < m) (h : pivot G' ⟨i, hi⟩ < ⊤) : i < rt := by
  cases lt_or_ge i rt with
  | inl hlt => exact hlt
  | inr hge =>
    rw [h3 i hge hi] at h
    exact absurd h (lt_irrefl _)

private lemma isREF_sub_cast19 {m n r : ℕ} (G' : Matrix (Fin m) (Fin (n + 1)) ℚ) (hF : IsREF G')
    (hr : r ≤ m) (hpivr : ∀ i : ℕ, r ≤ i → (hi : i < m) → pivot G' ⟨i, hi⟩ = ⊤)
    (hpivn : ∀ i : ℕ, (hi : i < r) → pivot G' ⟨i, lt_of_lt_of_le hi hr⟩ < ((n : ℕ) : WithTop ℕ)) :
    IsREF (G'.submatrix id Fin.castSucc) := by
  obtain ⟨rt, hrt, h1, h2, h3⟩ := hF
  have hlt : ∀ (i : ℕ) (hi : i < rt), pivot G' ⟨i, lt_of_lt_of_le hi hrt⟩ < ((n : ℕ) : WithTop ℕ) := by
    intro i hi
    by_cases hir : i < r
    · exact hpivn i hir
    · push_neg at hir
      have hz := h1 i hi
      rw [hpivr i hir _] at hz
      exact absurd hz (lt_irrefl _)
  refine ⟨rt, hrt, ?_, ?_, ?_⟩
  · intro i hi
    have hin := hlt i hi
    rw [pivot_sub_eq19 G' ⟨i, lt_of_lt_of_le hi hrt⟩ hin]
    exact lt_of_lt_of_le hin le_top
  · intro i hi
    have hin1 := hlt i (by omega)
    have hin2 := hlt (i+1) hi
    rw [pivot_sub_eq19 G' ⟨i, by omega⟩ hin1, pivot_sub_eq19 G' ⟨i+1, by omega⟩ hin2]
    exact h2 i hi
  · intro i hi hm
    have hzi : pivot G' ⟨i, hm⟩ = ⊤ := h3 i hi hm
    have hrow : ∀ j, G' ⟨i, hm⟩ j = 0 := (pivot_eq_top_iff G' _).mp hzi
    rw [pivot_eq_top_iff]
    intro j
    simpa [Matrix.submatrix_apply] using hrow (Fin.castSucc j)

private lemma A_mul_kernel19 {m n r : ℕ} (hr : r < m) (F : Matrix (Fin m) (Fin (n+1)) ℚ)
    (k : Fin r → Fin n) (hk : StrictMono k)
    (hpiv : ∀ i : Fin r, pivot F ⟨i, lt_trans i.isLt hr⟩ = ((k i : ℕ) : WithTop ℕ))
    (hpivr : ∀ i : ℕ, r ≤ i → (hi : i < m) → pivot F ⟨i, hi⟩ = ⊤) :
    ∃ X : Matrix (Fin n) (Fin 1) ℚ,
      F.submatrix id Fin.castSucc * X = F.submatrix id (fun _ : Fin 1 => Fin.last n) := by
  have hk1 : ∀ i : Fin r, F ⟨i, lt_trans i.isLt hr⟩ (Fin.castSucc (k i)) ≠ 0 :=
    fun i => pivot_pos F ⟨i, lt_trans i.isLt hr⟩ (Fin.castSucc (k i)) (hpiv i)
  have hprev : ∀ (i : Fin r) (j : Fin n), (j:ℕ) < (k i : ℕ) →
      F ⟨i, lt_trans i.isLt hr⟩ (Fin.castSucc j) = 0 := by
    intro i j hj
    have h1 : ((Fin.castSucc j : Fin (n+1)) : ℕ) < (k i : ℕ) := by simpa using hj
    have hpiv' : pivot F ⟨i, lt_trans i.isLt hr⟩ = (((Fin.castSucc (k i)) : Fin (n+1)) : WithTop ℕ) := by
      rw [hpiv i]; rfl
    have h2 : ((Fin.castSucc j : Fin (n+1)) : WithTop ℕ) < pivot F ⟨i, lt_trans i.isLt hr⟩ := by
      rw [hpiv']; exact WithTop.coe_lt_coe.mpr h1
    exact eq_zero_of_lt_pivot F ⟨i, lt_trans i.isLt hr⟩ h2
  obtain ⟨X, hXs, hX⟩ := forward_subst (Nat.le_of_lt hr) F k hk hprev hk1
  refine ⟨X, ?_⟩
  ext i jj
  fin_cases jj
  by_cases hi : (i:ℕ) < r
  · have hxi := hX ⟨i, hi⟩
    simpa [Matrix.mul_apply, Matrix.submatrix_apply] using hxi
  · push_neg at hi
    have hrow : F i = 0 := funext (fun j =>
      (pivot_eq_top_iff F i).mp (hpivr i hi i.isLt) j)
    have h1 : ∑ j, F i (Fin.castSucc j) * X j 0 = 0 := by
      rw [Finset.sum_eq_zero]
      intro j _
      rw [congrFun hrow (Fin.castSucc j)]
      exact zero_mul _
    have h2 : F i (Fin.last n) = 0 := congrFun hrow (Fin.last n)
    show ∑ j, F i j.castSucc * X j 0 = F i (Fin.last n)
    rw [h1, h2]

private lemma rank_eq_of_ref_rows19 {m n r : ℕ} (G' : Matrix (Fin m) (Fin n) ℚ)
    (hr : r ≤ m) (hF : IsREF G')
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot G' ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤)
    (hpivr : ∀ i : ℕ, r ≤ i → (hi : i < m) → pivot G' ⟨i, hi⟩ = ⊤) :
    rank G' = r := by
  obtain ⟨rt, hrt, h1, h2, h3⟩ := hF
  have hrt_le : rt ≤ r := by
    by_contra hcon
    have hlt : r < rt := not_le.mp hcon
    have hrm : r < m := lt_of_lt_of_le hlt hrt
    have := h1 r hlt
    rw [hpivr r (le_refl _) hrm] at this
    exact absurd this (lt_irrefl _)
  have hrt_ge : r ≤ rt := by
    by_contra hcon
    have hlt : rt < r := not_le.mp hcon
    have hrtm : rt < m := lt_of_lt_of_le hlt hr
    have hz := h3 rt (le_refl _) hrtm
    have hp := hpiv rt hlt
    rw [hz] at hp
    exact absurd hp (lt_irrefl _)
  have hrt_eq : rt = r := le_antisymm hrt_le hrt_ge
  exact rank_of_ref m n r G' hr ⟨rt, hrt, h1, h2, h3⟩
    (fun i hi => by
      have := h1 i (hrt_eq ▸ hi)
      simpa using this)
    (fun i hi => by
      have := h2 i (hrt_eq ▸ hi)
      simpa using this)
    hpivr

/-- 19. Theorem: with `G = [A, B]` reduced by row additions to REF `G'`, where `r` is the
number of pivots of `G'` in the first `n` (coefficient) columns and `G'` has no further
pivot in a coefficient column: the matrix `A'` of the first `n` columns is REF and
reachable from `A`; `rank(A) = rank(A') = r` and `rank(G) = rank(G')`;
`[G']_{r+1,n+1} ≠ 0` corresponds to `rank(G) > rank(A)`, and `[G']_{r+1,n+1} = 0` to
`rank(G) = rank(A)`. When `r = m` the entry `[G']_{r+1,n+1}` does not exist: it is read
as `0`, and the last equivalence still gives `rank(G) = rank(A)`.

Encoding: `hpivn` places the first `r` pivots in coefficient columns, and `hrowr` says
row `r` (when it exists) has no coefficient-column entries. Rows after `r` are zero
automatically: a `G'` in REF with more than `r + 1` finite pivots would have its
`(r + 2)`-th pivot beyond the coefficient columns, contradicting `hpivn` and `hrowr`.
Row `r` itself may have a nonzero entry in the last (`B`) column -- that entry is
exactly `[G']_{r+1,n+1}` -- so it is not forced to be zero. -/
theorem rank_analysis_of_ref (m n r : ℕ) (hr : r ≤ m) (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin 1) ℚ) (G' : Matrix (Fin m) (Fin (n + 1)) ℚ)
    (hG : RowAddReach (blockConcat A B) G') (hF : IsREF G')
    (hpiv : ∀ i : Fin r, pivot G' ⟨i, lt_of_lt_of_le i.isLt hr⟩ < ⊤)
    (hpivn : ∀ i : Fin r, pivot G' ⟨i, lt_of_lt_of_le i.isLt hr⟩ < ((n : ℕ) : WithTop ℕ))
    (hrowr : ∀ (hr' : r < m) (j : Fin n), G' ⟨r, hr'⟩ (Fin.castSucc j) = 0) :
    IsREF (G'.submatrix id Fin.castSucc) ∧
    RowAddReach A (G'.submatrix id Fin.castSucc) ∧
    rank A = rank (G'.submatrix id Fin.castSucc) ∧
    rank (G'.submatrix id Fin.castSucc) = r ∧
    rank (blockConcat A B) = rank G' ∧
    ((if h : r < m then G' ⟨r, h⟩ (Fin.last n) else 0) ≠ 0 ↔
      rank G' > rank (G'.submatrix id Fin.castSucc)) ∧
    ((if h : r < m then G' ⟨r, h⟩ (Fin.last n) else 0) = 0 ↔
      rank G' = rank (G'.submatrix id Fin.castSucc)) := by
  have hF0 := hF
  obtain ⟨rt, hrt, h1, h2, h3⟩ := hF
  have hpivn' : ∀ i : ℕ, (hi : i < r) →
      pivot G' ⟨i, lt_of_lt_of_le hi hr⟩ < ((n : ℕ) : WithTop ℕ) :=
    fun i hi => hpivn ⟨i, hi⟩
  have hpiv_le_last : ∀ (i : Fin m), pivot G' i < ⊤ → pivot G' i ≤ ((n : ℕ) : WithTop ℕ) := by
    intro i h
    rw [pivot_eq_coe_leadOf G' i h]
    exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp (leadOf _ _).isLt)
  have hrt_ge : r ≤ rt := by
    by_contra hcon
    have hlt : rt < r := not_le.mp hcon
    have hrtm : rt < m := lt_of_lt_of_le hlt hr
    have hz : pivot G' ⟨rt, lt_of_lt_of_le hlt hr⟩ = ⊤ :=
      h3 rt (le_refl _) hrtm
    have hp := hpivn' rt hlt
    rw [hz] at hp
    exact absurd hp (not_lt.mpr le_top)
  have hpiv_ge_r : ∀ (hrm : r < m), ((n : ℕ) : WithTop ℕ) ≤ pivot G' ⟨r, hrm⟩ := by
    intro hrm
    by_cases h : pivot G' ⟨r, hrm⟩ = ⊤
    · rw [h]; exact le_top
    · have hlt : pivot G' ⟨r, hrm⟩ < ⊤ := lt_top_iff_ne_top.mpr h
      have hk' : pivot G' ⟨r, hrm⟩ = ((leadOf (G' ⟨r, hrm⟩)
          (exists_ne_zero_of_pivot_lt G' ⟨r, hrm⟩ hlt) : ℕ) : WithTop ℕ) :=
        pivot_eq_coe_leadOf G' ⟨r, hrm⟩ hlt
      set kk := leadOf (G' ⟨r, hrm⟩) (exists_ne_zero_of_pivot_lt G' ⟨r, hrm⟩ hlt) with hkk
      have hkpos : G' ⟨r, hrm⟩ kk ≠ 0 := leadOf_mem _ _
      have hkn : n ≤ (kk : ℕ) := by
        by_contra hkn
        rcases Fin.eq_castSucc_or_eq_last kk with ⟨j, hj⟩ | hlast
        · rw [hj] at hkpos
          exact hkpos (hrowr hrm j)
        · rw [hlast] at hkn
          simp at hkn
      rw [hk']
      exact WithTop.coe_le_coe.mpr hkn
  have hprefix_row : ∀ (i : ℕ) (hi : r ≤ i) (hm : i < m) (j : Fin n),
      (G'.submatrix id Fin.castSucc) ⟨i, hm⟩ j = 0 := by
    intro i hi hm j
    by_cases hij : i = r
    · subst hij
      simpa [Matrix.submatrix_apply] using hrowr hm j
    · have hri : r < i := by omega
      have hpi_top : pivot G' ⟨i, hm⟩ = ⊤ := by
        by_contra hne
        have hlt : pivot G' ⟨i, hm⟩ < ⊤ := lt_top_iff_ne_top.mpr hne
        have hirt : i < rt := by
          by_contra hcon'
          rw [h3 i (not_lt.mp hcon') hm] at hlt
          exact absurd hlt (lt_irrefl _)
        have hmono := pivot_lt_pivot_of_lt G' rt hrt h2 hri hirt
        have hle := hpiv_le_last ⟨i, hm⟩ hlt
        exact absurd hmono (not_lt.mpr (le_trans hle (hpiv_ge_r (lt_trans hri hm))))
      have hrow : ∀ c, G' ⟨i, hm⟩ c = 0 := (pivot_eq_top_iff G' _).mp hpi_top
      simpa [Matrix.submatrix_apply] using hrow (Fin.castSucc j)
  have hREF' : IsREF (G'.submatrix id Fin.castSucc) := by
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · intro i hi
      have hin := hpivn' i hi
      rw [pivot_sub_eq19 G' ⟨i, lt_of_lt_of_le hi hr⟩ hin]
      exact lt_of_lt_of_le hin le_top
    · intro i hi
      have hin1 := hpivn' i (by omega)
      have hin2 := hpivn' (i + 1) hi
      rw [pivot_sub_eq19 G' ⟨i, by omega⟩ hin1, pivot_sub_eq19 G' ⟨i + 1, by omega⟩ hin2]
      exact h2 i (lt_of_lt_of_le hi hrt_ge)
    · intro i hi hm
      rw [pivot_eq_top_iff]
      exact hprefix_row i hi hm
  have hA' : RowAddReach A (G'.submatrix id Fin.castSucc) := rowAddReach_blockConcat19 hG
  have hrankA : rank A = rank (G'.submatrix id Fin.castSucc) := rowAddReach_rank_eq19 hA'
  have hrankG : rank (blockConcat A B) = rank G' := rowAddReach_rank_eq19 hG
  have hrankA' : rank (G'.submatrix id Fin.castSucc) = r := by
    apply rank_eq_of_ref_rows19 _ hr hREF'
    · intro i hi
      have hin := hpivn' i hi
      rw [pivot_sub_eq19 G' ⟨i, lt_of_lt_of_le hi hr⟩ hin]
      exact lt_of_lt_of_le hin le_top
    · intro i hi hm
      rw [pivot_eq_top_iff]
      exact hprefix_row i hi hm
  have hrankG' : rank G' = rt := rank_of_ref m (n + 1) rt G' hrt hF0 h1 h2 h3
  by_cases hrm : r < m
  · have hrt_le : rt ≤ r + 1 := by
      by_contra hcon
      have hlt : r + 1 < rt := by omega
      have hlt' := h2 r hlt
      have hle := hpiv_le_last ⟨r + 1, lt_of_lt_of_le hlt hrt⟩ (h1 (r + 1) hlt)
      exact absurd hlt' (not_lt.mpr (le_trans hle (hpiv_ge_r hrm)))
    have hb_iff : G' ⟨r, hrm⟩ (Fin.last n) ≠ 0 ↔ rt = r + 1 := by
      constructor
      · intro hb
        have hpivlt : pivot G' ⟨r, hrm⟩ < ⊤ := by
          have hp : ∃ c, G' ⟨r, hrm⟩ c ≠ 0 := ⟨Fin.last n, hb⟩
          rw [pivot, dif_pos hp]
          exact WithTop.coe_lt_top _
        by_contra hne
        have hle : rt ≤ r := by omega
        rw [h3 r hle hrm] at hpivlt
        exact absurd hpivlt (lt_irrefl _)
      · intro hrt'
        have hpivlt : pivot G' ⟨r, hrm⟩ < ⊤ := h1 r (by omega)
        have hex : ∃ c, G' ⟨r, hrm⟩ c ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          rw [(pivot_eq_top_iff G' _).mpr hcon] at hpivlt
          exact absurd hpivlt (lt_irrefl _)
        obtain ⟨c, hc⟩ := hex
        rcases Fin.eq_castSucc_or_eq_last c with ⟨j, rfl⟩ | rfl
        · exact absurd (hrowr hrm j) hc
        · exact hc
    have h0iff : G' ⟨r, hrm⟩ (Fin.last n) = 0 ↔ rt = r := by
      constructor
      · intro hb
        by_contra hne
        have hcase : rt = r + 1 := by omega
        exact (hb_iff.mpr hcase) (by simpa using hb)
      · intro h
        by_contra hne
        have : rt = r + 1 := hb_iff.mp hne
        omega
    refine ⟨hREF', hA', hrankA, hrankA', hrankG, ?_, ?_⟩
    · rw [dif_pos hrm, hb_iff, hrankG', hrankA']
      omega
    · rw [dif_pos hrm, h0iff, hrankG', hrankA']
  · have hle : m ≤ r := not_lt.mp hrm
    have hrt_eq : rt = r := le_antisymm (le_trans hrt hle) hrt_ge
    have hif : (if h : r < m then G' ⟨r, h⟩ (Fin.last n) else 0) = 0 := dif_neg hrm
    refine ⟨hREF', hA', hrankA, hrankA', hrankG, ?_, ?_⟩
    · rw [hif, hrankG', hrankA', hrt_eq]
      simp
    · rw [hif, hrankG', hrankA', hrt_eq]
      simp

private lemma col_bc_left20 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin 1) ℚ)
    (j : Fin n) : (blockConcat A B).col j.castSucc = A.col j := by
  funext i
  exact bc_cast19 m n A B i j

private lemma col_bc_last20 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin 1) ℚ) :
    (blockConcat A B).col (Fin.last n) = B.col 0 := by
  funext i
  exact bc_last19 m n A B i

private lemma range_col_bc20 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin 1) ℚ) :
    Set.range (blockConcat A B).col = Set.range A.col ∪ Set.range B.col := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · left; exact ⟨j', (col_bc_left20 A B j').symm⟩
    · right; exact ⟨0, (col_bc_last20 A B).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨j.castSucc, col_bc_left20 A B j⟩
    · refine ⟨Fin.last n, ?_⟩
      rw [col_bc_last20]
      show B.col 0 = B.col j
      rw [show j = 0 from Subsingleton.elim _ _]

private lemma span_col_bc20 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin 1) ℚ) :
    Submodule.span ℚ (Set.range (blockConcat A B).col) =
      Submodule.span ℚ (Set.range A.col) ⊔ Submodule.span ℚ (Set.range B.col) := by
  rw [range_col_bc20, Submodule.span_union]

private lemma rank_le_bc20 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin 1) ℚ) :
    rank A ≤ rank (blockConcat A B) := by
  rw [rank_finrank_span, rank_finrank_span, span_col_bc20]
  exact Submodule.finrank_mono le_sup_left

end Det

namespace Det
open Matrix

private lemma rank_bc_le20 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin m) (Fin 1) ℚ) :
    rank (blockConcat A B) ≤ rank A + 1 := by
  rw [rank_finrank_span, rank_finrank_span, span_col_bc20]
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℚ (Set.range A.col)) (Submodule.span ℚ (Set.range B.col))
  have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range B.col)) ≤ 1 := by
    have hle : Submodule.span ℚ (Set.range B.col) ≤ Submodule.span ℚ {B.col 0} := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [show j = 0 from Subsingleton.elim _ _]
      exact Submodule.subset_span rfl
    have h1 := Submodule.finrank_mono hle
    by_cases h0 : B.col 0 = 0
    · rw [h0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot] at h1
      omega
    · rw [finrank_span_singleton h0] at h1
      omega
  have h2 : 0 ≤ Module.finrank ℚ ↑(Submodule.span ℚ (Set.range A.col) ⊓
      Submodule.span ℚ (Set.range B.col)) := Nat.zero_le _
  omega

private lemma span_B_le_of_rank_eq20 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin 1) ℚ) (h : rank A = rank (blockConcat A B)) :
    Submodule.span ℚ (Set.range B.col) ≤ Submodule.span ℚ (Set.range A.col) := by
  by_contra hcon
  have hlt : Module.finrank ℚ ↑(Submodule.span ℚ (Set.range A.col)) <
      Module.finrank ℚ ↑(Submodule.span ℚ (Set.range A.col) ⊔
        Submodule.span ℚ (Set.range B.col)) := by
    refine lt_of_le_of_ne (Submodule.finrank_mono le_sup_left) ?_
    intro heq
    apply hcon
    have heq2 : Submodule.span ℚ (Set.range A.col) =
        Submodule.span ℚ (Set.range A.col) ⊔ Submodule.span ℚ (Set.range B.col) :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left heq
    calc Submodule.span ℚ (Set.range B.col)
        ≤ Submodule.span ℚ (Set.range A.col) ⊔ Submodule.span ℚ (Set.range B.col) := le_sup_right
      _ = Submodule.span ℚ (Set.range A.col) := heq2.symm
  rw [rank_finrank_span, rank_finrank_span, span_col_bc20] at h
  have hfr := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℚ (Set.range A.col)) (Submodule.span ℚ (Set.range B.col))
  have h2 : 0 ≤ Module.finrank ℚ ↑(Submodule.span ℚ (Set.range A.col) ⊓
      Submodule.span ℚ (Set.range B.col)) := Nat.zero_le _
  omega


private lemma eqSystem_iff_span20 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin 1) ℚ) :
    eqSystem A B ↔ Submodule.span ℚ (Set.range B.col) ≤ Submodule.span ℚ (Set.range A.col) := by
  constructor
  · rintro ⟨X, hX⟩
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [show j = 0 from Subsingleton.elim _ _]
    show B.col 0 ∈ Submodule.span ℚ (Set.range A.col)
    have hcol : B.col 0 = A.mulVec (X.col 0) := by
      funext i
      have := congrFun (congrFun hX i) 0
      simpa [Matrix.mul_apply, Matrix.col, Matrix.mulVec, dotProduct] using this.symm
    rw [hcol]
    have hexp : A.mulVec (X.col 0) = ∑ j, (X.col 0) j • A.col j := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    rw [hexp]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, rfl⟩))
  · intro h
    have hmem : B.col 0 ∈ Submodule.span ℚ (Set.range A.col) :=
      h (Submodule.subset_span ⟨0, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
    refine ⟨fun j _ => c j, ?_⟩
    ext i jj
    fin_cases jj
    have := congrFun hc i
    simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa [Matrix.mul_apply, mul_comm] using this


private lemma eqSystem_unique20 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin 1) ℚ) (h : rank A = n) :
    ∀ X Y : Matrix (Fin n) (Fin 1) ℚ, A * X = B → A * Y = B → X = Y := by
  intro X Y hX hY
  have hdiff : A * (X - Y) = 0 := by rw [Matrix.mul_sub, hX, hY, sub_self]
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    have hfr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hrk : Module.finrank ℚ (LinearMap.range A.mulVecLin) = rank A := by
      rw [rank_finrank_span, Matrix.range_mulVecLin]
    have hdom : Module.finrank ℚ (Fin n → ℚ) = n := (Module.finrank_fintype_fun_eq_card ℚ).trans (by simp)
    rw [hrk, h, hdom] at hfr
    have hzero : Module.finrank ℚ (LinearMap.ker A.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hzero
  have hXY : X - Y = 0 := by
    have hmv : A.mulVec (X.col 0 - Y.col 0) = 0 := by
      funext i
      have := congrFun (congrFun hdiff i) 0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul] using this
    have hmem : (X.col 0 - Y.col 0) ∈ LinearMap.ker A.mulVecLin := hmv
    rw [hker, Submodule.mem_bot] at hmem
    ext i j
    fin_cases j
    have := congrFun hmem i
    simpa [Matrix.col, Pi.sub_apply] using this
  rwa [sub_eq_zero] at hXY

private lemma eqSystem_nonunique20 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin 1) ℚ) (h : rank A < n) (X : Matrix (Fin n) (Fin 1) ℚ)
    (hX : A * X = B) :
    ∃ Y : Matrix (Fin n) (Fin 1) ℚ, Y ≠ X ∧ A * Y = B := by
  have hker : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hbot
    have hfr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hrk : Module.finrank ℚ (LinearMap.range A.mulVecLin) = rank A := by
      rw [rank_finrank_span, Matrix.range_mulVecLin]
    have hdom : Module.finrank ℚ (Fin n → ℚ) = n := (Module.finrank_fintype_fun_eq_card ℚ).trans (by simp)
    rw [hbot, finrank_bot, hrk, hdom] at hfr
    omega
  obtain ⟨v, hvker, hvne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hcol : A.mulVec v = 0 := hvker
  set vv : Matrix (Fin n) (Fin 1) ℚ := fun j _ => v j with hvv
  have hAv : A * vv = 0 := by
    ext i j
    fin_cases j
    have := congrFun hcol i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  refine ⟨X + vv, ?_, ?_⟩
  · intro hc
    apply hvne
    have := congrArg (fun M => M - X) hc
    ext i
    have h2 := congrFun (congrFun this i) 0
    simp only [Pi.add_apply, add_sub_cancel_left, Pi.sub_apply, hvv, Pi.zero_apply, sub_self] at h2
    have h3 : v i = 0 := by simpa using h2
    exact h3
  · rw [Matrix.mul_add, hX, hAv, add_zero]
/-- 20. Theorem: for `G = [A, B]`: if `rank(G) = rank(A)` then `AX = B` is solvable
(non-uniquely if `rank(A) < n`, uniquely if `= n`); if `rank(G) > rank(A)` it is
unsolvable; `rank(G) < rank(A)` is impossible. -/
theorem solvability_criterion_by_rank (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin 1) ℚ) :
    (rank (blockConcat A B) = rank A →
        eqSystem A B ∧
        (rank A < n → ∃ X Y : Matrix (Fin n) (Fin 1) ℚ, X ≠ Y ∧ A * X = B ∧ A * Y = B) ∧
        (rank A = n → ∀ X Y : Matrix (Fin n) (Fin 1) ℚ, A * X = B → A * Y = B → X = Y)) ∧
    (rank (blockConcat A B) > rank A → ¬ eqSystem A B) ∧
    ¬ (rank (blockConcat A B) < rank A) := by
  have hspan := eqSystem_iff_span20 A B
  refine ⟨?_, ?_, ?_⟩
  · intro hrank
    have hB : Submodule.span ℚ (Set.range B.col) ≤ Submodule.span ℚ (Set.range A.col) :=
      span_B_le_of_rank_eq20 A B hrank.symm
    have hsys : eqSystem A B := hspan.mpr hB
    obtain ⟨X, hX⟩ := hsys
    have hsys' : eqSystem A B := ⟨X, hX⟩
    refine ⟨hsys', ?_, ?_⟩
    · intro hlt
      obtain ⟨Y, hYX, hY⟩ := eqSystem_nonunique20 A B hlt X hX
      exact ⟨X, Y, fun hc => hYX hc.symm, hX, hY⟩
    · intro heq X Y hY1 hY2
      exact eqSystem_unique20 A B heq X Y hY1 hY2
  · intro hgt hsys
    have hle := rank_le_bc20 A B
    have hB := hspan.mp hsys
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℚ (Set.range A.col)) (Submodule.span ℚ (Set.range B.col))
    rw [rank_finrank_span, rank_finrank_span, span_col_bc20] at hle
    rw [rank_finrank_span, rank_finrank_span] at hgt
    rw [span_col_bc20] at hgt
    have h2 : 0 ≤ Module.finrank ℚ ↑(Submodule.span ℚ (Set.range A.col) ⊓
        Submodule.span ℚ (Set.range B.col)) := Nat.zero_le _
    have hss : Submodule.span ℚ (Set.range A.col) ⊔ Submodule.span ℚ (Set.range B.col) =
        Submodule.span ℚ (Set.range A.col) := sup_eq_left.mpr hB
    rw [hss] at hfr hgt
    omega
  · intro hlt
    exact absurd hlt (not_lt.mpr (rank_le_bc20 A B))

/-- 21. Example: solving a concrete `5 × 5` system by Cramer's formula, computing five
`5`-square determinants. -/
theorem example_cramer_concrete :
    let A : Matrix (Fin 5) (Fin 5) ℚ :=
      !![0, 1, 1, 1, 1; 1, 0, 1, 1, 1; 1, 1, 0, 1, 1; 1, 1, 1, 0, 1; 1, 1, 1, 1, 0]
    let B : Matrix (Fin 5) (Fin 1) ℚ := !![17; 15; 14; 12; 10]
    let X : Matrix (Fin 5) (Fin 1) ℚ := !![0; 2; 3; 5; 7]
    A.det = 4 ∧ A * X = B ∧
      ∀ i : Fin 5, X i 0 = (A.updateCol i (fun j => B j 0)).det / A.det := by
  intro A B X
  refine ⟨?_, ?_, ?_⟩
  · native_decide
  · ext i j
    fin_cases i <;> fin_cases j <;> native_decide
  · intro i
    fin_cases i <;> native_decide

/-- 22. Example: for the parametric `3`-equation system in `k`: it is solvable iff
`k = 0` or `k = 1`; for `k = 0` the solution is unique (`x = y = 1`); for `k = 1` the
solution set is exactly `x = 1 - c`, `y = c` (`c` arbitrary), and it is not unique. -/
theorem example_parametric_system (k : ℚ) :
    let A : Matrix (Fin 3) (Fin 2) ℚ := !![1, k; k, 1; -k ^ 2 + k + 1, 1]
    let B : Matrix (Fin 3) (Fin 1) ℚ := !![1; 1; k ^ 2 - 2 * k + 2]
    (eqSystem A B ↔ k = 0 ∨ k = 1) ∧
    (k = 0 → ∀ X : Matrix (Fin 2) (Fin 1) ℚ, A * X = B → X = !![1; 1]) ∧
    (k = 1 → (∀ c : ℚ, A * !![1 - c; c] = B) ∧
      (∀ X : Matrix (Fin 2) (Fin 1) ℚ, A * X = B → ∃ c : ℚ, X = !![1 - c; c]) ∧
      ∃ X Y : Matrix (Fin 2) (Fin 1) ℚ, X ≠ Y ∧ A * X = B ∧ A * Y = B) := by
  intro A B
  have hA : ∀ (X : Matrix (Fin 2) (Fin 1) ℚ), A * X = !![X 0 0 + k * X 1 0; k * X 0 0 + X 1 0;
      (-k ^ 2 + k + 1) * X 0 0 + X 1 0] := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · constructor
    · rintro ⟨X, hX⟩
      have h := hA X
      rw [hX] at h
      have h1 : X 0 0 + k * X 1 0 = 1 := by
        have := congrFun (congrFun h 0) 0
        simpa [B] using this.symm
      have h2 : k * X 0 0 + X 1 0 = 1 := by
        have := congrFun (congrFun h 1) 0
        simpa [B] using this.symm
      have h3 : (-k ^ 2 + k + 1) * X 0 0 + X 1 0 = k ^ 2 - 2 * k + 2 := by
        have := congrFun (congrFun h 2) 0
        simpa [B] using this.symm
      have h4 : (1 - k) * (X 0 0 - X 1 0) = 0 := by linear_combination h1 - h2
      have h5 : (1 - k ^ 2) * X 0 0 = (k - 1) ^ 2 := by linear_combination h3 - h2
      rcases mul_eq_zero.mp h4 with h6 | h6
      · right; linarith
      · have hxy : X 0 0 = X 1 0 := by linarith
        have h7 : (1 + k) * X 0 0 = 1 := by
          have h1' : (1 + k) * X 0 0 = X 0 0 + k * X 0 0 := by ring
          rw [h1', hxy]
          linarith
        have h8 : (1 - k) * ((1 + k) * X 0 0) = (k - 1) ^ 2 := by
          rw [show (1 - k) * ((1 + k) * X 0 0) = (1 - k ^ 2) * X 0 0 by ring, h5]
        rw [h7] at h8
        have h9 : k ^ 2 - k = 0 := by nlinarith [h8]
        have h10 : k * (k - 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp h10 with h11 | h11
        · left; exact h11
        · right; linarith
    · rintro (rfl | rfl)
      · refine ⟨!![1; 1], ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      · refine ⟨!![0; 1], ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · constructor
    · intro hk X hX
      subst hk
      have h := hA X
      rw [hX] at h
      have h1 : X 0 0 + 0 * X 1 0 = 1 := by
        have := congrFun (congrFun h 0) 0
        simpa [B] using this.symm
      have h2 : 0 * X 0 0 + X 1 0 = 1 := by
        have := congrFun (congrFun h 1) 0
        simpa [B] using this.symm
      ext i j
      fin_cases i <;> fin_cases j
      · simpa using h1
      · simpa using h2
    · intro hk
      subst hk
      have hfwd : ∀ c : ℚ, A * !![1 - c; c] = B := by
        intro c
        rw [hA]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [B]
        all_goals ring
      refine ⟨hfwd, ?_, ?_⟩
      · intro X hX
        have h := hA X
        rw [hX] at h
        have h1 : X 0 0 + 1 * X 1 0 = 1 := by
          have := congrFun (congrFun h 0) 0
          simpa [B] using this.symm
        refine ⟨X 1 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j
        · show X 0 0 = 1 - X 1 0
          linarith
        · rfl
      · refine ⟨!![1 - 0; 0], !![1 - 1; 1], ?_, hfwd 0, hfwd 1⟩
        intro hc
        have h00 := congrFun (congrFun hc 0) 0
        norm_num at h00

/-! ## Special and reduced row-echelon forms -/

/-- 23. Definition: SREF (special row-echelon form): pivots are finite and increasing
for `i ≤ r`, infinite beyond `r`, and every entry above a pivot is `0`. -/
def IsSREF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Prop :=
  ∃ r : ℕ, ∃ hr : r ≤ m,
    (∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤) ∧
    (∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩) ∧
    (∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot A ⟨i, hi⟩ = ⊤) ∧
    (∀ i : ℕ, (hi : i < r) → ∀ (ℓ : Fin m), ℓ ≠ ⟨i, lt_of_lt_of_le hi hr⟩ → ∀ j : Fin n,
      ((j : ℕ) : WithTop ℕ) = pivot A ⟨i, lt_of_lt_of_le hi hr⟩ → A ℓ j = 0)

private lemma IsSREF_decide {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    IsSREF A ↔
      ((List.range (m + 1)).any fun r => decide (
        (∀ i : Fin m, (i : ℕ) < r → pivotN A i < ⊤) ∧
        (∀ i : Fin m, (i : ℕ) + 1 < r → pivotN A i < pivotN A ((i : ℕ) + 1)) ∧
        (∀ i : Fin m, r ≤ (i : ℕ) → pivotN A i = ⊤) ∧
        (∀ i : Fin m, (i : ℕ) < r → ∀ ℓ : Fin m, ℓ ≠ i → ∀ j : Fin n,
          ((j : ℕ) : WithTop ℕ) = pivotN A i → A ℓ j = 0))) = true := by
  simp only [IsSREF, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, h1, h2, h3, h4⟩
    refine ⟨r, by omega, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [pivotN_of_lt A i.isLt]; exact h1 i hi
    · rw [pivotN_of_lt A i.isLt, pivotN_of_lt A (by omega)]; exact h2 i hi
    · rw [pivotN_of_lt A i.isLt]; exact h3 i hi i.isLt
    · rw [pivotN_of_lt A i.isLt]
      exact h4 i hi
  · rintro ⟨r, hr, h1, h2, h3, h4⟩
    refine ⟨r, by omega, fun i hi => ?_, fun i hi => ?_, fun i hi hm => ?_, fun i hi l hl j hj => ?_⟩
    · rw [← pivotN_of_lt A (lt_of_lt_of_le hi (by omega))]
      exact h1 ⟨i, lt_of_lt_of_le hi (by omega)⟩ hi
    · rw [← pivotN_of_lt A (by omega), ← pivotN_of_lt A (by omega)]
      exact h2 ⟨i, by omega⟩ hi
    · rw [← pivotN_of_lt A hm]; exact h3 ⟨i, hm⟩ hi
    · have hm : i < m := lt_of_lt_of_le hi (by omega)
      have hj' : ((j : ℕ) : WithTop ℕ) = pivotN A i := by rw [pivotN_of_lt A hm]; exact hj
      exact h4 ⟨i, hm⟩ hi l hl j hj'

/-- 24. Example: a `2 × 3` matrix `G` that is neither REF nor SREF, made REF (actually
SREF) by row additions. -/
theorem example_sref :
    let G : Matrix (Fin 2) (Fin 3) ℚ := !![2, 4, 94; 1, 1, 35]
    ¬ IsREF G ∧ ¬ IsSREF G ∧
    IsREF (!![2, 4, 94; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ) ∧
    ¬ IsSREF (!![2, 4, 94; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ) ∧
    IsSREF (!![2, 0, 46; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ) ∧
    RowAddReach G (!![2, 0, 46; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ¬ IsREF (!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ)
    rw [IsREF_decide]; decide
  · show ¬ IsSREF (!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ)
    rw [IsSREF_decide]; decide
  · rw [IsREF_decide]; decide
  · rw [IsSREF_decide]; decide
  · rw [IsSREF_decide]; decide
  · have h : (!![2, 0, 46; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ) =
        ((!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ).updateRow 1
          (fun j => (!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ) 1 j +
            (-1/2) * (!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ) 0 j)).updateRow 0
          (fun j => ((!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ).updateRow 1
            (fun j => (!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ) 1 j +
              (-1/2) * (!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ) 0 j)) 0 j +
            4 * ((!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ).updateRow 1
            (fun j => (!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ) 1 j +
              (-1/2) * (!![2, 4, 94; 1, 1, 35] : Matrix (Fin 2) (Fin 3) ℚ) 0 j)) 1 j) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    rw [h]
    exact RowAddReach.step (RowAddReach.step (RowAddReach.refl _) 0 1 (-1/2) (by decide)) 1 0 4
      (by decide)

private lemma pivot_eq_coe_zeros {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) {i : Fin m} {k : Fin n}
    (h : pivot A i = (k : WithTop ℕ)) : ∀ j : Fin n, (j:ℕ) < (k:ℕ) → A i j = 0 := by
  intro j hj
  by_contra hc
  have hm : ∃ j : Fin n, A i j ≠ 0 := ⟨j, hc⟩
  have hne : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩⟩
  rw [pivot, dif_pos hm] at h
  have hc' : (((Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne : ℕ) : WithTop ℕ) =
      ((k : ℕ) : WithTop ℕ) := h
  have hk : ((Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne : ℕ) = (k:ℕ) :=
    WithTop.coe_inj.mp hc'
  have hle : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne ≤ j :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
  omega

private lemma pivot_eq_coe_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) {i : Fin m} {k : Fin n}
    (h : pivot A i = (k : WithTop ℕ)) : A i k ≠ 0 := by
  intro hc
  by_cases hm : ∃ j : Fin n, A i j ≠ 0
  · rw [pivot, dif_pos hm] at h
    have hne : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).Nonempty := by
      obtain ⟨j, hj⟩ := hm
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hk : ((Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne : ℕ) = (k:ℕ) :=
      WithTop.coe_inj.mp h
    have hmem := Finset.min'_mem (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hkk : ((Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne : Fin n) = k := Fin.ext hk
    rw [hkk] at hmem
    exact hmem hc
  · rw [pivot, dif_neg hm] at h
    exact WithTop.coe_ne_top h.symm

private lemma pivot_strictMono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) {r : ℕ} (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤)
    (hmono : ∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩) :
    ∀ i j : ℕ, (hij : i < j) → (hjr : j < r) →
      pivot A ⟨i, lt_of_lt_of_le (lt_trans hij hjr) hr⟩ < pivot A ⟨j, lt_of_lt_of_le hjr hr⟩ := by
  intro i j hij hjr
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij : i ≤ j) with heq | hlt
    · -- i = j
      have h1 : pivot A ⟨i, lt_of_lt_of_le (by omega) hr⟩ < pivot A ⟨i+1, lt_of_lt_of_le (by omega) hr⟩ :=
        hmono i (by omega)
      have e2 : (⟨i+1, lt_of_lt_of_le (by omega) hr⟩ : Fin m) = ⟨j+1, lt_of_lt_of_le (by omega) hr⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [e2] at h1
      exact h1
    · have h1 : pivot A ⟨i, lt_of_lt_of_le (by omega) hr⟩ <
          pivot A ⟨j, lt_of_lt_of_le (by omega) hr⟩ := ih (by omega) (by omega)
      have h2 : pivot A ⟨j, lt_of_lt_of_le (by omega) hr⟩ <
          pivot A ⟨j+1, lt_of_lt_of_le (by omega) hr⟩ := hmono j (by omega)
      exact lt_trans h1 h2

private lemma pivot_exists_coe {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    (h : pivot A i < ⊤) : ∃ k : Fin n, pivot A i = (k : WithTop ℕ) := by
  cases hp : pivot A i with
  | top => exact absurd h (by simp [hp])
  | coe kv =>
    have hm : ∃ j : Fin n, A i j ≠ 0 := by
      by_contra hc
      push_neg at hc
      have hzero : pivot A i = ⊤ := (pivot_eq_top_iff A i).mpr hc
      rw [hp] at hzero
      exact WithTop.coe_ne_top hzero
    have hne : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).Nonempty := by
      obtain ⟨j, hj⟩ := hm
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    refine ⟨(Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne, ?_⟩
    have hpv : pivot A i = (((Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne : Fin n) : WithTop ℕ) :=
      dif_pos hm
    rw [hpv] at hp
    have hmin : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne = kv :=
      WithTop.coe_inj.mp hp
    rw [hmin]


private lemma pivot_le_of_ne_zero' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    (j : Fin n) (h : A i j ≠ 0) : pivot A i ≤ (j : WithTop ℕ) := by
  have hp : ∃ j, A i j ≠ 0 := ⟨j, h⟩
  rw [pivot, dif_pos hp]
  exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))

private lemma pivot_congr_val {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {i j : Fin m}
    (h : (i:ℕ) = (j:ℕ)) : pivot A i = pivot A j := by
  have hij : i = j := Fin.ext h
  subst hij
  rfl

private lemma pivot_updateRow_add_of_gt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (p q : Fin m) (hpq : p ≠ q) (k : Fin n)
    (hpk : pivot A p = (k : WithTop ℕ)) (hgt : pivot A p < pivot A q) (s : ℚ) :
    pivot (A.updateRow p (fun j => A p j + s * A q j)) p = (k : WithTop ℕ) := by
  have hpz := pivot_eq_coe_zeros A hpk
  have hpk' := pivot_eq_coe_ne_zero A hpk
  -- pivot q exceeds k
  have hkgt : ((k:ℕ) : WithTop ℕ) < pivot A q := by
    calc ((k:ℕ) : WithTop ℕ) = pivot A p := hpk.symm
      _ < pivot A q := hgt
  -- entries of row q at columns ≤ k are zero
  have hqz : ∀ j : Fin n, (j:ℕ) ≤ (k:ℕ) → A q j = 0 := by
    intro j hj
    by_contra hc
    have hple : pivot A q ≤ ((j:ℕ) : WithTop ℕ) := pivot_le_of_ne_zero' A q j hc
    have hlt : ((k:ℕ) : WithTop ℕ) < ((j:ℕ) : WithTop ℕ) := lt_of_lt_of_le hkgt hple
    exact absurd (Nat.lt_of_lt_of_le (WithTop.coe_lt_coe.mp hlt) hj) (lt_irrefl _)
  have hk : (A.updateRow p (fun j => A p j + s * A q j)) p k ≠ 0 := by
    rw [Matrix.updateRow_self]
    show A p k + s * A q k ≠ 0
    rw [hqz k (le_refl _), mul_zero, add_zero]
    exact hpk'
  have hlt : ∀ j : Fin n, (j:ℕ) < (k:ℕ) → (A.updateRow p (fun j => A p j + s * A q j)) p j = 0 := by
    intro j hj
    rw [Matrix.updateRow_self]
    show A p j + s * A q j = 0
    rw [hpz j hj, hqz j (by omega)]
    ring
  exact pivot_eq_of_ne_zero_of_lt _ _ hk hlt

private lemma sref_of_ref {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (hA : IsREF A) :
    ∃ D, RowAddReach A D ∧ IsSREF D := by
  obtain ⟨r, hr, hpiv, hmono, hzero⟩ := hA
  have hmono_lt := pivot_strictMono A hr hpiv hmono
  -- for each t ≤ r, clear above pivots of rows < t
  have key : ∀ t : ℕ, ∀ (ht : t ≤ r), ∃ B, RowAddReach A B ∧
      (∀ i : ℕ, (hi : i < r) → pivot B ⟨i, lt_of_lt_of_le hi hr⟩ = pivot A ⟨i, lt_of_lt_of_le hi hr⟩) ∧
      (∀ i : ℕ, (hi : i + 1 < r) →
        pivot B ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot B ⟨i + 1, lt_of_lt_of_le hi hr⟩) ∧
      (∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot B ⟨i, hi⟩ = ⊤) ∧
      (∀ i : ℕ, (hi : i < t) → ∀ (ℓ : Fin m),
        ℓ ≠ ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ → ∀ j : Fin n,
        ((j : ℕ) : WithTop ℕ) = pivot A ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ →
          B ℓ j = 0) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨A, RowAddReach.refl _, fun i hi => rfl, hmono, hzero, fun i hi => absurd hi (by omega)⟩
    | succ t ih =>
      obtain ⟨B, hAB, hpeq, hmono', hzero', hcleared⟩ := ih (by omega)
      by_cases ht' : t < r
      · have hpt' : pivot B ⟨t, lt_of_lt_of_le ht' hr⟩ = pivot A ⟨t, lt_of_lt_of_le ht' hr⟩ := hpeq t ht'
        have hpt : pivot B ⟨t, lt_of_lt_of_le ht' hr⟩ < ⊤ := by rw [hpt']; exact hpiv t ht'
        obtain ⟨k, hpk⟩ : ∃ k : Fin n, pivot B ⟨t, lt_of_lt_of_le ht' hr⟩ = (k : WithTop ℕ) :=
          pivot_exists_coe B _ hpt
        have hbk : B ⟨t, lt_of_lt_of_le ht' hr⟩ k ≠ 0 := pivot_eq_coe_ne_zero B hpk
        have hbz : ∀ j : Fin n, (j:ℕ) < (k:ℕ) → B ⟨t, lt_of_lt_of_le ht' hr⟩ j = 0 :=
          pivot_eq_coe_zeros B hpk
        -- clear column k in rows 0..t-1
        have key2 : ∀ u : ℕ, ∀ (hu : u ≤ t), ∃ B', RowAddReach B B' ∧
            (∀ i : ℕ, (hi : i < r) → pivot B' ⟨i, lt_of_lt_of_le hi hr⟩ =
              pivot A ⟨i, lt_of_lt_of_le hi hr⟩) ∧
            (∀ i : ℕ, (hi : i + 1 < r) →
              pivot B' ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ <
                pivot B' ⟨i + 1, lt_of_lt_of_le hi hr⟩) ∧
            (∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot B' ⟨i, hi⟩ = ⊤) ∧
            (∀ i : ℕ, (hi : i < t) → ∀ (ℓ : Fin m),
              ℓ ≠ ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi (by omega)) hr⟩ →
              ∀ j : Fin n, ((j : ℕ) : WithTop ℕ) =
                pivot A ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi (by omega)) hr⟩ → B' ℓ j = 0) ∧
            (∀ ℓ : Fin m, (ℓ:ℕ) < u → B' ℓ k = 0) := by
          intro u hu
          induction u with
          | zero =>
            exact ⟨B, RowAddReach.refl _, hpeq, hmono', hzero', hcleared,
              fun ℓ hℓ => absurd hℓ (by omega)⟩
          | succ u ih =>
            obtain ⟨B', hBB', hpeq', hmono'', hzero'', hcleared', hcol⟩ := ih (by omega)
            by_cases hu' : u < t
            · -- add row t to row u with coefficient clearing B' u k
              have hut : (⟨u, lt_of_lt_of_le (by omega) hr⟩ : Fin m) ≠ ⟨t, lt_of_lt_of_le ht' hr⟩ := by
                intro hc
                have h2 := congrArg Fin.val hc
                simp only [Fin.val_mk] at h2
                omega
              have htu : (⟨t, lt_of_lt_of_le ht' hr⟩ : Fin m) ≠ ⟨u, lt_of_lt_of_le (by omega) hr⟩ :=
                hut.symm
              set s : ℚ := -(B' ⟨u, lt_of_lt_of_le (by omega) hr⟩ k) / (B' ⟨t, lt_of_lt_of_le ht' hr⟩ k) with hs
              set B'' := B'.updateRow ⟨u, lt_of_lt_of_le (by omega) hr⟩
                  (fun j => B' ⟨u, lt_of_lt_of_le (by omega) hr⟩ j + s * B' ⟨t, lt_of_lt_of_le ht' hr⟩ j) with hB''
              -- row u of B'' is zero at k
              have hB''u : B'' ⟨u, lt_of_lt_of_le (by omega) hr⟩ k = 0 := by
                rw [hB'']
                rw [Matrix.updateRow_self]
                show B' ⟨u, _⟩ k + s * B' ⟨t, _⟩ k = 0
                rw [hs]
                have hbk : B' ⟨t, lt_of_lt_of_le ht' hr⟩ k ≠ 0 := by
                  have hA_k : pivot A ⟨t, lt_of_lt_of_le ht' hr⟩ = (k : WithTop ℕ) := by
                    have hh := hpeq t ht'
                    rw [← hh]
                    exact hpk
                  have hB_k : pivot B' ⟨t, lt_of_lt_of_le ht' hr⟩ = (k : WithTop ℕ) := by
                    rw [hpeq' t ht']
                    exact hA_k
                  exact pivot_eq_coe_ne_zero B' hB_k
                field_simp
              -- pivot of row u is unchanged
              have hpv_u : pivot B' ⟨u, lt_of_lt_of_le (by omega) hr⟩ =
                  pivot A ⟨u, lt_of_lt_of_le (by omega) hr⟩ := hpeq' u (by omega)
              have hpv_t : pivot B' ⟨t, lt_of_lt_of_le ht' hr⟩ =
                  pivot A ⟨t, lt_of_lt_of_le ht' hr⟩ := hpeq' t ht'
              have hlt_ut : pivot B' ⟨u, lt_of_lt_of_le (by omega) hr⟩ < pivot B' ⟨t, lt_of_lt_of_le ht' hr⟩ := by
                rw [hpv_u, hpv_t]
                exact hmono_lt u t (by omega) (by omega)
              have ht_top : pivot B' ⟨t, lt_of_lt_of_le ht' hr⟩ < ⊤ := by
                rw [hpv_t]; exact hpiv t ht'
              obtain ⟨ku, hku⟩ : ∃ ku : Fin n,
                  pivot B' ⟨u, lt_of_lt_of_le (by omega) hr⟩ = (ku : WithTop ℕ) :=
                pivot_exists_coe B' _ (lt_of_lt_of_le hlt_ut (le_of_lt ht_top))
              have hpu : pivot B'' ⟨u, lt_of_lt_of_le (by omega) hr⟩ = (ku : WithTop ℕ) := by
                rw [hB'']
                exact pivot_updateRow_add_of_gt B' _ _ hut ku hku hlt_ut s
              have hpv : ∀ (i : ℕ) (hi : i < r),
                  pivot B'' ⟨i, lt_of_lt_of_le hi hr⟩ = pivot A ⟨i, lt_of_lt_of_le hi hr⟩ := by
                intro i hi
                rw [hB'']
                by_cases hiu : (⟨i, lt_of_lt_of_le hi hr⟩ : Fin m) = ⟨u, lt_of_lt_of_le (by omega) hr⟩
                · rw [hiu, hpu]
                  rw [← hpv_u]
                  exact hku.symm
                · rw [pivot_congr (Matrix.updateRow_ne hiu)]
                  exact hpeq' i hi
              refine ⟨B'', RowAddReach.step hBB' _ _ s hut.symm, hpv, ?_, ?_, ?_, ?_⟩
              · -- monotone
                intro i hi
                have h1 := hpv i (by omega)
                have h2 := hpv (i+1) hi
                rw [h1, h2]
                exact hmono i hi
              · -- rows >= r have pivot top
                intro i hri hi
                have ene : (⟨i, hi⟩ : Fin m) ≠ ⟨u, lt_of_lt_of_le (by omega) hr⟩ := by
                  intro hc
                  have h2 := congrArg Fin.val hc
                  simp only [Fin.val_mk] at h2
                  omega
                have hrr : (B'' ⟨i, hi⟩) = (B' ⟨i, hi⟩) := by
                  rw [hB'']
                  exact Matrix.updateRow_ne ene
                rw [pivot_congr hrr]
                exact hzero'' i hri hi
              · -- previously cleared rows stay cleared
                intro i hi ℓ hℓ j hj
                by_cases hlu : ℓ = ⟨u, lt_of_lt_of_le (by omega) hr⟩
                · subst hlu
                  rw [hB'', Matrix.updateRow_self]
                  have huz : B' ⟨u, lt_of_lt_of_le (by omega) hr⟩ j = 0 :=
                    hcleared' i hi _ (by
                      intro hc
                      have h2 := congrArg Fin.val hc
                      simp only [Fin.val_mk] at h2
                      omega) j hj
                  have hjt : ((j:ℕ) : WithTop ℕ) < pivot A ⟨t, lt_of_lt_of_le ht' hr⟩ := by
                    rw [hj]
                    exact hmono_lt i t (by omega) ht'
                  have htz : B' ⟨t, lt_of_lt_of_le ht' hr⟩ j = 0 := by
                    have hA_k : pivot A ⟨t, lt_of_lt_of_le ht' hr⟩ = (k : WithTop ℕ) := by
                      have hh := hpeq t ht'
                      rw [← hh]
                      exact hpk
                    have hB_k : pivot B' ⟨t, lt_of_lt_of_le ht' hr⟩ = (k : WithTop ℕ) := by
                      rw [hpeq' t ht']
                      exact hA_k
                    have hj' : ((j:ℕ) : WithTop ℕ) < ((k:ℕ) : WithTop ℕ) := by
                      have hjj : ((j:ℕ) : WithTop ℕ) < pivot B' ⟨t, lt_of_lt_of_le ht' hr⟩ := by
                        rw [hpeq' t ht']; exact hjt
                      rw [hB_k] at hjj
                      exact hjj
                    exact pivot_eq_coe_zeros B' hB_k j (WithTop.coe_lt_coe.mp hj')
                  rw [huz, htz]
                  ring
                · rw [hB'', Matrix.updateRow_ne hlu]
                  exact hcleared' i hi ℓ hℓ j hj
              · -- new: row u is cleared
                intro ℓ hℓ
                have hℓu : (ℓ:ℕ) < u + 1 := hℓ
                rcases Nat.lt_or_eq_of_le (by omega : (ℓ:ℕ) ≤ u) with hlt | heq
                · have hℓu' : ℓ ≠ ⟨u, lt_of_lt_of_le (by omega) hr⟩ := by
                    intro hc
                    have h2 := congrArg Fin.val hc
                    simp only [Fin.val_mk] at h2
                    omega
                  have hrow : B'' ℓ = B' ℓ := by
                    rw [hB'']
                    exact Matrix.updateRow_ne hℓu'
                  have hgoal : B'' ℓ k = 0 := hrow ▸ hcol ℓ hlt
                  exact hgoal
                · have hℓe : ℓ = ⟨u, lt_of_lt_of_le (by omega) hr⟩ := Fin.ext heq
                  rw [hℓe]
                  exact hB''u
            · exact ⟨B', hBB', hpeq', hmono'', hzero'', hcleared', fun ℓ hℓ => absurd hℓ (by omega)⟩
        · obtain ⟨B', hBB', hpeq', hmono'', hzero'', hcleared', hcol⟩ := key2 t (le_refl t)
          refine ⟨B', hAB.trans hBB', hpeq', hmono'', hzero'', fun i hi ℓ hℓ j hj => ?_⟩
          rcases Nat.lt_or_eq_of_le (by omega : i ≤ t) with hlt | heq
          · exact hcleared' i hlt ℓ hℓ j hj
          · -- i = t: j is the pivot column k; rows ≠ t are zero there
            have hai : i = t := by omega
            have hpk' : pivot B' ⟨t, lt_of_lt_of_le ht' hr⟩ = (k : WithTop ℕ) := by
              have hh := hpeq' t ht'
              rw [hh]
              rw [← hpeq t ht']
              exact hpk
            have hjk : j = k := by
              apply Fin.ext
              have h1 : ((j:ℕ) : WithTop ℕ) = ((k:ℕ) : WithTop ℕ) := by
                have hj'' : ((j : ℕ) : WithTop ℕ) = pivot A ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ := hj
                rw [hj'']
                have hii : pivot A ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ = pivot A ⟨t, lt_of_lt_of_le ht' hr⟩ :=
                  pivot_congr_val (by simp only [Fin.val_mk]; omega)
                rw [hii]
                have hA_k : pivot A ⟨t, lt_of_lt_of_le ht' hr⟩ = (k : WithTop ℕ) := by
                  have hh := hpeq t ht'
                  rw [← hh]
                  exact hpk
                exact hA_k
              exact WithTop.coe_inj.mp h1
            rw [hjk]
            rcases lt_trichotomy (ℓ:ℕ) t with hℓt | hℓe | hℓg
            · exact hcol ℓ hℓt
            · exfalso
              apply hℓ
              exact Fin.ext (by simp only [Fin.val_mk]; omega)
            · rcases lt_or_ge (ℓ:ℕ) r with hℓr | hℓr
              · have hpiv_lt : pivot B' ⟨t, lt_of_lt_of_le ht' hr⟩ < pivot B' ⟨ℓ, lt_of_lt_of_le hℓr hr⟩ := by
                  apply pivot_strictMono B' hr
                  · intro ii hii
                    rw [hpeq' ii hii]
                    exact hpiv ii hii
                  · exact hmono''
                  · exact hℓg
                  · exact hℓr
                by_contra hc
                have hle : pivot B' ℓ ≤ ((k:ℕ) : WithTop ℕ) := pivot_le_of_ne_zero' B' ℓ k hc
                have hkpv : pivot B' ⟨t, lt_of_lt_of_le ht' hr⟩ = ((k:ℕ) : WithTop ℕ) := hpk'
                rw [hkpv] at hpiv_lt
                exact absurd hle (not_le_of_gt hpiv_lt)
              · have htop := hzero'' (ℓ:ℕ) hℓr ℓ.isLt
                rw [pivot_eq_top_iff] at htop
                exact htop k
      · exact ⟨B, hAB, hpeq, hmono', hzero', fun i hi => hcleared i (by omega)⟩
  obtain ⟨D, hAD, hpeq, hmono', hzero', hcleared⟩ := key r (le_refl r)
  refine ⟨D, hAD, r, hr, (fun i hi => by rw [hpeq i hi]; exact hpiv i hi), hmono', hzero',
    fun i hi ℓ hℓ j hj => ?_⟩
  have hjA : ((j : ℕ) : WithTop ℕ) = pivot A ⟨i, lt_of_lt_of_le hi hr⟩ := by
    rw [← hpeq i hi]
    exact hj
  rcases lt_trichotomy (ℓ:ℕ) i with hlt | heq | hgt
  · exact hcleared i hi ℓ hℓ j hjA
  · exfalso
    apply hℓ
    exact Fin.ext (by simp only [Fin.val_mk]; omega)
  · -- ℓ > i
    rcases lt_or_ge (ℓ:ℕ) r with hℓr | hℓr
    · -- pivot D ℓ > pivot D i = k_i, so D ℓ j = 0
      have hir : i < r := hi
      have hi_m : i < m := lt_of_lt_of_le hir hr
      have hℓ_m : (ℓ:ℕ) < m := lt_of_lt_of_le hℓr hr
      have hmonoD : pivot D ⟨i, hi_m⟩ < pivot D ⟨ℓ, hℓ_m⟩ := by
        have h := pivot_strictMono D hr
          (fun ii hii => by rw [hpeq ii hii]; exact hpiv ii hii) hmono' i ℓ hgt hℓr
        convert h using 2
      have hj' : ((j : ℕ) : WithTop ℕ) < pivot D ⟨ℓ, hℓ_m⟩ := by
        have h1 : ((j : ℕ) : WithTop ℕ) = pivot D ⟨i, hi_m⟩ := by
          rw [show (⟨i, hi_m⟩ : Fin m) = ⟨i, lt_of_lt_of_le hir hr⟩ from Fin.ext rfl]
          rw [hpeq i hi]; exact hjA
        rw [h1]
        exact hmonoD
      by_contra hc
      exact absurd hj' (not_lt_of_ge (pivot_le_of_ne_zero' D _ j hc))
    · have htop := hzero' (ℓ:ℕ) hℓr ℓ.isLt
      rw [pivot_eq_top_iff] at htop
      exact htop j

private lemma pivot_updateRow_mul' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (q : Fin m) (c : ℚ) (hc : c ≠ 0) :
    pivot (A.updateRow q (fun j => c * A q j)) q = pivot A q := by
  have hrow : (A.updateRow q (fun j => c * A q j)) q = fun j => c * A q j := Matrix.updateRow_self
  have hset : Finset.univ.filter (fun j : Fin n => (A.updateRow q (fun j => c * A q j)) q j ≠ 0) =
      Finset.univ.filter (fun j : Fin n => A q j ≠ 0) := by
    apply Finset.filter_congr
    intro j _
    rw [hrow]
    simp [hc]
  by_cases hh : ∃ j, A q j ≠ 0
  · have hh2 : ∃ j, (A.updateRow q (fun j => c * A q j)) q j ≠ 0 := by
      obtain ⟨j, hj⟩ := hh
      exact ⟨j, by rw [hrow]; simp [hc, hj]⟩
    have hp : pivot A q = ((Finset.univ.filter (fun j : Fin n => A q j ≠ 0)).min' (by
        obtain ⟨j, hj⟩ := hh
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) : WithTop ℕ) := dif_pos hh
    have hp2 : pivot (A.updateRow q (fun j => c * A q j)) q =
        ((Finset.univ.filter (fun j : Fin n => (A.updateRow q (fun j => c * A q j)) q j ≠ 0)).min' (by
        obtain ⟨j, hj⟩ := hh2
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) : WithTop ℕ) := dif_pos hh2
    rw [hp, hp2]
    have H1 : (Finset.univ.filter (fun j : Fin n => (A.updateRow q (fun j => c * A q j)) q j ≠ 0)).Nonempty := by
      obtain ⟨j, hj⟩ := hh2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have H2 : (Finset.univ.filter (fun j : Fin n => A q j ≠ 0)).Nonempty := by
      obtain ⟨j, hj⟩ := hh
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hle : (Finset.univ.filter (fun j : Fin n => (A.updateRow q (fun j => c * A q j)) q j ≠ 0)).min' H1 ≤
        (Finset.univ.filter (fun j : Fin n => A q j ≠ 0)).min' H2 := by
      apply Finset.min'_le
      rw [hset]
      exact Finset.min'_mem _ _
    have hle2 : (Finset.univ.filter (fun j : Fin n => A q j ≠ 0)).min' H2 ≤
        (Finset.univ.filter (fun j : Fin n => (A.updateRow q (fun j => c * A q j)) q j ≠ 0)).min' H1 := by
      apply Finset.min'_le
      rw [← hset]
      exact Finset.min'_mem _ _
    rw [le_antisymm hle hle2]
  · have hh2 : ¬ ∃ j, (A.updateRow q (fun j => c * A q j)) q j ≠ 0 := by
      rintro ⟨j, hj⟩
      rw [hrow] at hj
      exact hh ⟨j, by simp [hc] at hj; exact hj⟩
    rw [pivot, pivot, dif_neg hh, dif_neg hh2]

private lemma pivot_updateRow_mul_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (q : Fin m) (c : ℚ) (hc : c ≠ 0) :
    ∀ i : Fin m, pivot (A.updateRow q (fun j => c * A q j)) i = pivot A i := by
  intro i
  by_cases hi : i = q
  · subst hi
    exact pivot_updateRow_mul' A i c hc
  · exact pivot_congr (Matrix.updateRow_ne hi)

private lemma IsSREF_updateRow_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (q : Fin m) (c : ℚ) (hc : c ≠ 0) (hA : IsSREF A) :
    IsSREF (A.updateRow q (fun j => c * A q j)) := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := hA
  have hpv := pivot_updateRow_mul_eq A q c hc
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hpv]; exact h1 i hi
  · intro i hi
    rw [hpv, hpv]; exact h2 i hi
  · intro i hri hi
    rw [hpv]; exact h3 i hri hi
  · intro i hi ℓ hℓ j hj
    rw [hpv] at hj
    by_cases hℓq : ℓ = q
    · subst hℓq
      have hrow : (A.updateRow ℓ (fun j => c * A ℓ j)) ℓ = fun j => c * A ℓ j := Matrix.updateRow_self
      rw [hrow]
      have hz := h4 i hi ℓ hℓ j hj
      show c * A ℓ j = 0
      rw [hz, mul_zero]
    · have hrow : (A.updateRow q (fun j => c * A q j)) ℓ = A ℓ := Matrix.updateRow_ne hℓq
      rw [hrow]
      exact h4 i hi ℓ hℓ j hj

/-- 25. Theorem: row additions turn any `A` into some SREF `D`. -/
theorem exists_sref_of_rowAddReach (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) :
    ∃ D, RowAddReach A D ∧ IsSREF D := by
  obtain ⟨B, hAB, hB⟩ := exists_ref_of_rowAddReach m n A
  obtain ⟨D, hBD, hD⟩ := sref_of_ref B hB
  exact ⟨D, hAB.trans hBD, hD⟩

/-- 26. Theorem: for `G = [A, B]`, row additions turn `G` into REF `G'` whose first `n`
columns form an SREF matrix `A'`. -/
theorem exists_sref_blockConcat (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin 1) ℚ) :
    ∃ G' : Matrix (Fin m) (Fin (n + 1)) ℚ,
      RowAddReach (blockConcat A B) G' ∧ IsREF G' ∧ IsSREF (G'.submatrix id Fin.castSucc) := by
  classical
  obtain ⟨S, hGS, hS⟩ := exists_sref_of_rowAddReach m (n + 1) (blockConcat A B)
  obtain ⟨r, hr, hpiv, hmono, hzero, hclear⟩ := hS
  -- Every pivot is at most the last column.
  have hlastle : ∀ i : ℕ, (hi : i < r) →
      pivot S ⟨i, lt_of_lt_of_le hi hr⟩ ≤ (Fin.last n : WithTop ℕ) := by
    intro i hi
    by_contra hc
    push_neg at hc
    obtain ⟨k, hk⟩ := pivot_exists_coe S ⟨i, lt_of_lt_of_le hi hr⟩ (hpiv i hi)
    have h1 : (Fin.last n : WithTop ℕ) < (k : WithTop ℕ) := by
      rw [← hk]
      exact hc
    have h2 := WithTop.coe_lt_coe.mp h1
    have h3 := k.isLt
    simp only [Fin.val_last] at h2
    omega
  -- Pivot of the first `N` columns, when the pivot sits in one of them.
  have peq : ∀ {N : ℕ} {T : Matrix (Fin m) (Fin (N + 1)) ℚ} (i : Fin m) (k : Fin N),
      pivot T i = ((k.castSucc : Fin (N + 1)) : WithTop ℕ) →
      pivot (T.submatrix id Fin.castSucc) i = (k : WithTop ℕ) := by
    intro N T i k hk
    have hne0 : T i k.castSucc ≠ 0 := pivot_pos T i _ hk
    have hz : ∀ j : Fin N, (j : ℕ) < (k : ℕ) →
        (T.submatrix id Fin.castSucc) i j = 0 := by
      intro j hj
      have h2 : ((Fin.castSucc j : Fin (N + 1)) : WithTop ℕ) < pivot T i := by
        rw [hk]; exact WithTop.coe_lt_coe.mpr hj
      have h3 := eq_zero_of_lt_pivot T _ h2
      simpa [Matrix.submatrix_apply] using h3
    have hne0' : (T.submatrix id Fin.castSucc) i k ≠ 0 := by
      simpa [Matrix.submatrix_apply] using hne0
    exact pivot_eq_of_ne_zero_of_lt _ _ hne0' hz
  -- Rows whose pivot is the last column form a suffix: cutoff `ρ`.
  set P : ℕ → Prop := fun i =>
    ∃ (hi : i < r), pivot S ⟨i, lt_of_lt_of_le hi hr⟩ = (Fin.last n : WithTop ℕ) with hP
  set ρ : ℕ := if h : ∃ i, P i then Nat.find h else r with hρ
  have hρ_le : ρ ≤ r := by
    rw [hρ]
    by_cases h : ∃ i, P i
    · rw [dif_pos h]
      obtain ⟨hi, _⟩ := Nat.find_spec h
      exact le_of_lt hi
    · rw [dif_neg h]
  have hρ_min : ∀ i : ℕ, (hi : i < ρ) →
      pivot S ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi hρ_le) hr⟩ ≠ (Fin.last n : WithTop ℕ) := by
    intro i hi hc
    have hir : i < r := lt_of_lt_of_le hi hρ_le
    have hex : ∃ i, P i := ⟨i, hir, hc⟩
    have hch : ρ = Nat.find hex := by rw [hρ, dif_pos hex]
    have hle : Nat.find hex ≤ i := Nat.find_min' hex ⟨hir, hc⟩
    have hlt : i < Nat.find hex := hch ▸ hi
    exact absurd hle (not_le.mpr hlt)
  -- get the index of a pivot in the first `n` columns for rows before the cutoff
  have getk : ∀ j : ℕ, (hj : j < ρ) → ∃ k : Fin n,
      pivot S ⟨j, lt_of_lt_of_le (lt_of_lt_of_le hj hρ_le) hr⟩ =
        ((k.castSucc : Fin (n + 1)) : WithTop ℕ) := by
    intro j hj
    have jr : j < r := lt_of_lt_of_le hj hρ_le
    obtain ⟨k, hk⟩ := pivot_exists_coe S ⟨j, lt_of_lt_of_le jr hr⟩ (hpiv j jr)
    have hne : (k : WithTop ℕ) ≠ (Fin.last n : WithTop ℕ) := by
      rw [← hk]
      exact hρ_min j hj
    have hkn : (k : ℕ) < n := by
      have h1 : (k : ℕ) < n + 1 := k.isLt
      by_contra h2
      push_neg at h2
      have h3 : (k : ℕ) = n := by omega
      exact hne (by rw [h3]; simp)
    exact ⟨⟨k, hkn⟩, by rw [hk]; rfl⟩
  have hρ_spec : ∀ i : ℕ, (hi : i < r) → ρ ≤ i →
      pivot S ⟨i, lt_of_lt_of_le hi hr⟩ = (Fin.last n : WithTop ℕ) := by
    intro i hi hρi
    by_contra hc
    have hex : ∃ i, P i := by
      by_cases h : ∃ i, P i
      · exact h
      · rw [hρ, dif_neg h] at hρi
        omega
    have hρeq : ρ = Nat.find hex := by rw [hρ, dif_pos hex]
    have hle : Nat.find hex ≤ i := by rw [← hρeq]; exact hρi
    have hlt : Nat.find hex < i := lt_of_le_of_ne hle (by
      intro he
      exact hc (he ▸ (Nat.find_spec hex).2))
    have hmono_all : pivot S ⟨Nat.find hex, lt_of_lt_of_le (Nat.find_spec hex).1 hr⟩ <
        pivot S ⟨i, lt_of_lt_of_le hi hr⟩ :=
      pivot_strictMono S hr hpiv hmono _ _ hlt hi
    rw [(Nat.find_spec hex).2] at hmono_all
    exact absurd (lt_of_lt_of_le hmono_all (hlastle i hi)) (lt_irrefl _)
  refine ⟨S, hGS, ⟨r, hr, hpiv, hmono, hzero⟩, ?_⟩
  refine ⟨ρ, le_trans hρ_le hr, ?_, ?_, ?_, ?_⟩
  · -- pivots in the first `n` columns are finite
    intro i hi
    obtain ⟨k, hk⟩ := getk i hi
    rw [peq _ k hk]
    exact WithTop.coe_lt_top _
  · -- monotone
    intro i hi
    obtain ⟨k1, hk1⟩ := getk i (by omega)
    obtain ⟨k2, hk2⟩ := getk (i + 1) hi
    rw [peq _ k1 hk1, peq _ k2 hk2]
    have h := hmono i (lt_of_lt_of_le hi hρ_le)
    rwa [hk1, hk2] at h
  · -- rows beyond `ρ` are zero
    intro i hρi hi
    by_cases hir : i < r
    · have hlast' : pivot S ⟨i, hi⟩ = (Fin.last n : WithTop ℕ) := hρ_spec i hir hρi
      have hz : ∀ j : Fin (n + 1), (j : ℕ) < n → S ⟨i, hi⟩ j = 0 := by
        intro j hj
        have h2 : (j : WithTop ℕ) < pivot S ⟨i, hi⟩ := by
          rw [hlast']; exact WithTop.coe_lt_coe.mpr hj
        exact eq_zero_of_lt_pivot S _ h2
      rw [pivot_eq_top_iff]
      intro j
      simpa [Matrix.submatrix_apply] using hz (Fin.castSucc j) j.isLt
    · push_neg at hir
      rw [pivot_eq_top_iff]
      intro j
      have hrow := (pivot_eq_top_iff S ⟨i, hi⟩).mp (hzero i hir hi)
      simpa [Matrix.submatrix_apply] using hrow (Fin.castSucc j)
  · -- entries above pivots vanish
    intro i hi ℓ hℓ j hj
    obtain ⟨k, hk⟩ := getk i hi
    have hp : pivot (S.submatrix id Fin.castSucc) ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi hρ_le) hr⟩
        = (k : WithTop ℕ) := peq _ k hk
    have hjk : j = k := by
      apply Fin.ext
      have h1 : ((j : ℕ) : WithTop ℕ) = (k : WithTop ℕ) := by rw [← hp]; exact hj
      exact WithTop.coe_inj.mp h1
    rw [hjk]
    have hcl := hclear i (lt_of_lt_of_le hi hρ_le) ℓ hℓ k.castSucc (by rw [hk]; rfl)
    simpa [Matrix.submatrix_apply] using hcl

/-- 27. Theorem (Cramer): for the `n × n` system `AX = B`, if `det(A) ≠ 0` then
`xᵢ = det(A{i,B})/det(A)` uniquely; if `det(A) = 0` then it is unsolvable or has
non-unique solutions. -/
theorem cramer (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin 1) ℚ) :
    (A.det ≠ 0 →
        ∃ X : Matrix (Fin n) (Fin 1) ℚ,
          A * X = B ∧ (∀ j : Fin n, X j 0 = (A.updateCol j (fun k => B k 0)).det / A.det) ∧
          ∀ Y : Matrix (Fin n) (Fin 1) ℚ, A * Y = B → Y = X) ∧
    (A.det = 0 →
        ¬ eqSystem A B ∨
        ∃ X Y : Matrix (Fin n) (Fin 1) ℚ, X ≠ Y ∧ A * X = B ∧ A * Y = B) := by
  constructor
  · intro h
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr h
    have hX : A * (Matrix.of fun i (j : Fin 1) => Matrix.cramer A (fun k => B k 0) i * A.det⁻¹) = B := by
      ext i j
      fin_cases j
      show ∑ j, A i j * (Matrix.cramer A (fun k => B k 0) j * A.det⁻¹) = B i 0
      have h1 : ∑ j, A i j * Matrix.cramer A (fun k => B k 0) j = A.det * B i 0 := by
        have := congrFun (Matrix.mulVec_cramer A (fun k => B k 0)) i
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
      have h2 : ∑ j, A i j * (Matrix.cramer A (fun k => B k 0) j * A.det⁻¹) =
          (∑ j, A i j * Matrix.cramer A (fun k => B k 0) j) * A.det⁻¹ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [h2, h1]
      field_simp
    refine ⟨Matrix.of (fun i (j : Fin 1) => Matrix.cramer A (fun k => B k 0) i * A.det⁻¹), hX, ?_, ?_⟩
    · intro j
      show Matrix.cramer A (fun k => B k 0) j * A.det⁻¹ = (A.updateCol j (fun k => B k 0)).det / A.det
      have hj : Matrix.cramer A (fun k => B k 0) j = (A.updateCol j (fun k => B k 0)).det := by
        rw [Matrix.cramer_apply]
      rw [hj, div_eq_mul_inv]
    · intro Y hY
      have hY1 : Y = A⁻¹ * B := by
        calc Y = A⁻¹ * (A * Y) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
          _ = A⁻¹ * B := by rw [hY]
      have hX1 : Matrix.of (fun i (j : Fin 1) => Matrix.cramer A (fun k => B k 0) i * A.det⁻¹) = A⁻¹ * B := by
        have h4 : A⁻¹ * (A * Matrix.of (fun i (j : Fin 1) => Matrix.cramer A (fun k => B k 0) i * A.det⁻¹))
            = A⁻¹ * B := by rw [hX]
        rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul] at h4
      rw [hY1, hX1]
  · intro h
    by_cases hsys : eqSystem A B
    · right
      obtain ⟨X, hX⟩ := hsys
      obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      let Z : Matrix (Fin n) (Fin 1) ℚ := fun i _ => v i
      have hZ : Z ≠ 0 := by
        intro hc
        apply hv
        funext i
        have := congrFun (congrFun hc i) ⟨0, by omega⟩
        exact this
      have hZ0 : A * Z = 0 := by
        ext i j
        fin_cases j
        show ∑ k, A i k * v k = 0
        have := congrFun hv0 i
        simpa [Matrix.mulVec, dotProduct] using this
      refine ⟨X, X + Z, ?_, hX, ?_⟩
      · intro hc
        apply hZ
        have := congrArg (fun M => M - X) hc
        simpa using this.symm
      · ext i j
        fin_cases j
        show ∑ k, A i k * (X k 0 + Z k 0) = B i 0
        have h1 : ∑ k, A i k * X k 0 = B i 0 := by
          have := congrFun (congrFun hX i) 0
          simpa [Matrix.mul_apply] using this
        have h2 : ∑ k, A i k * Z k 0 = 0 := by
          have := congrFun (congrFun hZ0 i) 0
          simpa [Matrix.mul_apply] using this
        have hsum : ∑ k, A i k * (X k 0 + Z k 0) = ∑ k, (A i k * X k 0 + A i k * Z k 0) :=
          Finset.sum_congr rfl (fun k _ => by ring)
        rw [hsum, Finset.sum_add_distrib, h1, h2, add_zero]
    · left
      exact hsys

private lemma matrixRowSpan_eq_of_rowAddReach {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℚ}
    (h : RowAddReach A B) : matrixRowSpan A = matrixRowSpan B := by
  induction h with
  | refl => rfl
  | step h p q s hpq ih =>
    rename_i B
    exact ih.trans (rowSpan_updateRow_add B p q hpq s).symm

/-! ### pivot columns -/

/-- The set of pivot columns of a REF matrix with `r` nonzero rows. -/
private noncomputable def pivotCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤) :
    Finset (Fin n) :=
  Finset.univ.image (kcol A r hr hpiv)

private lemma card_pivotCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤)
    (hmono : ∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩) :
    (pivotCols A r hr hpiv).card = r := by
  classical
  unfold pivotCols
  rw [Finset.card_image_of_injective _ (kcol_strictMono A r hr hpiv hmono).injective,
    Finset.card_univ, Fintype.card_fin]

private lemma mem_pivotCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ) (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤) {k : Fin n} :
    k ∈ pivotCols A r hr hpiv ↔ ∃ i : Fin r, kcol A r hr hpiv i = k := by
  classical
  simp [pivotCols]

private lemma leadOf_eq_of_mem_of_vanishes {n : ℕ} (v : Fin n → ℚ) (h : ∃ j, v j ≠ 0)
    {k : Fin n} (hk : v k ≠ 0) (hv : ∀ j : Fin n, (j : ℕ) < (k : ℕ) → v j = 0) :
    leadOf v h = k := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  · apply Finset.le_min'
    intro j hj
    rw [Finset.mem_filter] at hj
    by_contra hcon
    push_neg at hcon
    exact hj.2 (hv j hcon)

private lemma leadOf_proof_irrel {n : ℕ} (v : Fin n → ℚ) (h1 h2 : ∃ j, v j ≠ 0) :
    leadOf v h1 = leadOf v h2 := by
  have h : h1 = h2 := Subsingleton.elim _ _
  rw [h]

private lemma exists_kcol_of_pivot_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ)
    (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤) {x : Fin m}
    (hx : (x : ℕ) < r) {k : Fin n}
    (hpx : pivot A x = ((k : ℕ) : WithTop ℕ)) :
    ∃ i : Fin r, kcol A r hr hpiv i = k := by
  have h := pivot_eq_kcol A r hr hpiv ⟨x, hx⟩
  rw [show (⟨↑(⟨x, hx⟩ : Fin r), lt_of_lt_of_le (⟨x, hx⟩ : Fin r).isLt hr⟩ : Fin m) = x
    from Fin.ext rfl, hpx] at h
  exact ⟨⟨x, hx⟩, Fin.ext (WithTop.coe_injective h).symm⟩

/-- If a nonzero vector of the row space of a REF matrix vanishes before `k` and does not
vanish at `k`, then `k` is a pivot column. -/
private lemma mem_pivotCols_of_mem_rowSpan {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (r : ℕ)
    (hr : r ≤ m)
    (hpiv : ∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤)
    (hmono : ∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩)
    (hzero : ∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot A ⟨i, hi⟩ = ⊤)
    {v : Fin n → ℚ} (hv : v ∈ matrixRowSpan A) {k : Fin n}
    (hvk : v k ≠ 0) (hvan : ∀ j : Fin n, (j : ℕ) < (k : ℕ) → v j = 0) :
    k ∈ pivotCols A r hr hpiv := by
  have hvn : v ≠ 0 := by
    intro h0
    exact hvk (by rw [h0]; rfl)
  have hvS : v ∈ S A m := by rw [S_m_eq]; exact hv
  obtain ⟨x, hx, hpx⟩ := lead_mem_pivots A r hr hpiv hmono hzero (le_refl m) hvS hvn
  have hlead_all : ∀ h : ∃ j, v j ≠ 0, leadOf v h = k := by
    intro h
    rw [leadOf_proof_irrel v h ⟨k, hvk⟩]
    exact leadOf_eq_of_mem_of_vanishes v ⟨k, hvk⟩ hvk hvan
  have hpx' : pivot A x = ((k : ℕ) : WithTop ℕ) := by
    rw [hlead_all] at hpx
    exact hpx
  have hxr : (x : ℕ) < r := by
    by_contra hcon
    push_neg at hcon
    have hz := hzero x hcon x.isLt
    rw [hpx'] at hz
    exact absurd hz (WithTop.coe_ne_top)
  rw [mem_pivotCols]
  exact exists_kcol_of_pivot_eq A r hr hpiv hxr hpx'

private lemma matrixRowSpan_le_of_eq_mul {m n t : ℕ}
    (B : Matrix (Fin m) (Fin n) ℚ)
    (P : Matrix (Fin m) (Fin t) ℚ) (C : Matrix (Fin t) (Fin n) ℚ) (h : B = P * C) :
    @matrixRowSpan m n B ≤ @matrixRowSpan t n C := by
  rw [h, matrixRowSpan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hrow : (P * C).row i = ∑ j, P i j • C.row j := by
    ext x
    simp [Matrix.row, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (P * C).row i ∈ @matrixRowSpan t n C
  rw [hrow]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- Two matrices related both ways by products have the same row space. -/
private lemma matrixRowSpan_eq_of_mul {m n : ℕ} (B B' : Matrix (Fin m) (Fin n) ℚ)
    (P Q : Matrix (Fin m) (Fin m) ℚ) (hP : B = P * B') (hQ : B' = Q * B) :
    @matrixRowSpan m n B = @matrixRowSpan m n B' :=
  le_antisymm (matrixRowSpan_le_of_eq_mul B P B' hP) (matrixRowSpan_le_of_eq_mul B' Q B hQ)

/-- The pivots of two REF matrices whose row spaces coincide are equal. -/
private lemma pivot_eq_of_rowSpan_eq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (hA : IsREF A) (hB : IsREF B) (hspan0 : @matrixRowSpan m n A = @matrixRowSpan m n B)
    (i : Fin m) : pivot A i = pivot B i := by
  classical
  obtain ⟨r, hr, hpivA, hmonoA, hzeroA⟩ := hA
  obtain ⟨r', hr', hpivB, hmonoB, hzeroB⟩ := hB
  have hspan : matrixRowSpan A = matrixRowSpan B := hspan0
  have hsub₁ : pivotCols B r' hr' hpivB ⊆ pivotCols A r hr hpivA := by
    intro k hk
    rw [mem_pivotCols] at hk
    obtain ⟨j, rfl⟩ := hk
    apply mem_pivotCols_of_mem_rowSpan A r hr hpivA hmonoA hzeroA
      (v := B ⟨j, j.isLt.trans_le hr'⟩) (k := kcol B r' hr' hpivB j)
    · rw [hspan]
      exact Submodule.subset_span ⟨⟨j, j.isLt.trans_le hr'⟩, rfl⟩
    · exact kcol_ne_zero B r' hr' hpivB j
    · intro l hl
      apply eq_zero_of_lt_pivot B ⟨j, j.isLt.trans_le hr'⟩
      rw [pivot_eq_kcol B r' hr' hpivB j]
      exact WithTop.coe_lt_coe.mpr hl
  have hsub₂ : pivotCols A r hr hpivA ⊆ pivotCols B r' hr' hpivB := by
    intro k hk
    rw [mem_pivotCols] at hk
    obtain ⟨j, rfl⟩ := hk
    apply mem_pivotCols_of_mem_rowSpan B r' hr' hpivB hmonoB hzeroB
      (v := A ⟨j, j.isLt.trans_le hr⟩) (k := kcol A r hr hpivA j)
    · rw [← hspan]
      exact Submodule.subset_span ⟨⟨j, j.isLt.trans_le hr⟩, rfl⟩
    · exact kcol_ne_zero A r hr hpivA j
    · intro l hl
      apply eq_zero_of_lt_pivot A ⟨j, j.isLt.trans_le hr⟩
      rw [pivot_eq_kcol A r hr hpivA j]
      exact WithTop.coe_lt_coe.mpr hl
  have hset : pivotCols A r hr hpivA = pivotCols B r' hr' hpivB :=
    Finset.Subset.antisymm hsub₂ hsub₁
  have hcardA := card_pivotCols A r hr hpivA hmonoA
  have hcardB := card_pivotCols B r' hr' hpivB hmonoB
  have hrr : r = r' := by
    have hc := congrArg Finset.card hset
    omega
  subst hrr
  have hrangeA : Set.range (kcol A r hr hpivA) = (↑(pivotCols A r hr hpivA) : Set (Fin n)) := by
    simp [pivotCols]
  have hrangeB : Set.range (kcol B r hr hpivB) = (↑(pivotCols B r hr hpivB) : Set (Fin n)) := by
    simp [pivotCols]
  have hfun : kcol A r hr hpivA = kcol B r hr hpivB := by
    rw [← StrictMono.range_inj (kcol_strictMono A r hr hpivA hmonoA)
      (kcol_strictMono B r hr hpivB hmonoB)]
    rw [hrangeA, hrangeB, hset]
  by_cases hi : (i : ℕ) < r
  · have h1 : pivot A i = ((kcol A r hr hpivA ⟨i, hi⟩ : ℕ) : WithTop ℕ) := by
      simpa using pivot_eq_kcol A r hr hpivA ⟨i, hi⟩
    have h2 : pivot B i = ((kcol B r hr hpivB ⟨i, hi⟩ : ℕ) : WithTop ℕ) := by
      simpa using pivot_eq_kcol B r hr hpivB ⟨i, hi⟩
    rw [h1, h2, congrFun hfun ⟨i, hi⟩]
  · push_neg at hi
    rw [hzeroA i hi i.isLt, hzeroB i hi i.isLt]

/-- 28. Theorem: two REF matrices `B`, `C` related both ways by `P`, `Q` (`B = PC`,
`C = QB`) have the same number `r` of nonzero rows and the same pivots `kᵢ = k'ᵢ`. -/
theorem ref_unique_pivots (m n r r' : ℕ) (B C : Matrix (Fin m) (Fin n) ℚ)
    (P Q : Matrix (Fin m) (Fin m) ℚ) (hr : r ≤ m) (hr' : r' ≤ m)
    (hB : IsREF B) (hC : IsREF C) (hP : B = P * C) (hQ : C = Q * B)
    (hpivB : ∀ i : ℕ, (hi : i < r) → pivot B ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤)
    (hpivC : ∀ i : ℕ, (hi : i < r') → pivot C ⟨i, lt_of_lt_of_le hi hr'⟩ < ⊤)
    (hzeroB : ∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot B ⟨i, hi⟩ = ⊤)
    (hzeroC : ∀ i : ℕ, (hri : r' ≤ i) → (hi : i < m) → pivot C ⟨i, hi⟩ = ⊤) :
    r = r' ∧ ∀ i : ℕ, (hi : i < r) → (hi' : i < r') →
      pivot B ⟨i, lt_of_lt_of_le hi hr⟩ = pivot C ⟨i, lt_of_lt_of_le hi' hr'⟩ := by
  classical
  have hspan : @matrixRowSpan m n B = @matrixRowSpan m n C := matrixRowSpan_eq_of_mul B C P Q hP hQ
  have hpi : ∀ i : Fin m, pivot B i = pivot C i := pivot_eq_of_rowSpan_eq B C hB hC hspan
  refine ⟨?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : pivot C ⟨r, le_trans hlt hr'⟩ < ⊤ := by simpa using hpivC r hlt
      have h2 : pivot C ⟨r, le_trans hlt hr'⟩ = ⊤ := by
        rw [← hpi ⟨r, le_trans hlt hr'⟩]
        exact hzeroB r le_rfl _
      rw [h2] at h1
      exact absurd h1 (by simp)
    · have h1 : pivot B ⟨r', le_trans hlt hr⟩ < ⊤ := by simpa using hpivB r' hlt
      have h2 : pivot B ⟨r', le_trans hlt hr⟩ = ⊤ := by
        rw [hpi ⟨r', le_trans hlt hr⟩]
        exact hzeroC r' le_rfl _
      rw [h2] at h1
      exact absurd h1 (by simp)
  · intro i hi hi'
    exact hpi ⟨i, lt_of_lt_of_le hi hr⟩

private lemma isREF_of_isSREF {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} (h : IsSREF A) :
    IsREF A := by
  obtain ⟨r, hr, h1, h2, h3, _⟩ := h
  exact ⟨r, hr, h1, h2, h3⟩

/-- A nonzero entry sits at the pivot position. -/
private lemma pivot_ne_zero_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    {k : Fin n} (h : pivot A i = ((k : ℕ) : WithTop ℕ)) : A i k ≠ 0 := by
  by_cases hp : ∃ j, A i j ≠ 0
  · rw [pivot, dif_pos hp] at h
    have hne : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).Nonempty := by
      obtain ⟨j, hj⟩ := hp
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hmem := Finset.min'_mem (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)) hne
    rw [Finset.mem_filter] at hmem
    have hcast : (Finset.univ.filter (fun j : Fin n => A i j ≠ 0)).min' hne = k :=
      Fin.ext (WithTop.coe_injective h)
    rw [← hcast]
    exact hmem.2
  · rw [pivot, dif_neg hp] at h
    exact absurd h.symm (WithTop.coe_ne_top)

/-- Core: two SREF matrices with the same row space and the same pivots have
proportional rows. -/
private lemma sref_rows_proportional {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (hA : IsSREF A) (hB : IsSREF B)
    (hspan : @matrixRowSpan m n A = @matrixRowSpan m n B)
    (hpi : ∀ i, pivot A i = pivot B i) : ∀ i, ∃ c : ℚ, B i = c • A i := by
  classical
  obtain ⟨r, hr, hpivA, hmonoA, hzeroA, haboveA⟩ := hA
  obtain ⟨r', hr', hpivB, hmonoB, hzeroB, haboveB⟩ := hB
  have hrr : r = r' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : pivot B ⟨r, le_trans hlt hr'⟩ < ⊤ := hpivB r hlt
      have h2 : pivot B ⟨r, le_trans hlt hr'⟩ = ⊤ := by
        rw [← hpi ⟨r, le_trans hlt hr'⟩]
        exact hzeroA r le_rfl (le_trans hlt hr')
      rw [h2] at h1
      exact absurd h1 (by simp)
    · have h1 : pivot A ⟨r', le_trans hlt hr⟩ < ⊤ := hpivA r' hlt
      have h2 : pivot A ⟨r', le_trans hlt hr⟩ = ⊤ := by
        rw [hpi ⟨r', le_trans hlt hr⟩]
        exact hzeroB r' le_rfl (le_trans hlt hr)
      rw [h2] at h1
      exact absurd h1 (by simp)
  subst hrr
  have key : ∀ v : Fin n → ℚ, v ∈ @matrixRowSpan m n A →
      (∀ i : Fin r, v (kcol A r hr hpivA i) = 0) → v = 0 := by
    intro v hv h0
    obtain ⟨c, hc⟩ : ∃ c : Fin m → ℚ, ∑ x, c x • A.row x = v :=
      (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
    have hceq : ∀ i : Fin r, c ⟨i, i.isLt.trans_le hr⟩ = 0 := by
      intro i
      have hzk : v (kcol A r hr hpivA i) = 0 := h0 i
      rw [← hc] at hzk
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row] at hzk
      have hsingle : ∑ x, c x * A x (kcol A r hr hpivA i) = c ⟨i, i.isLt.trans_le hr⟩ *
          A ⟨i, i.isLt.trans_le hr⟩ (kcol A r hr hpivA i) := by
        rw [Finset.sum_eq_single ⟨i, i.isLt.trans_le hr⟩]
        · intro x _ hx
          by_cases hxr : (x : ℕ) < r
          · have := haboveA i i.isLt x (by
              intro hxy
              exact hx (Fin.ext (by rw [hxy])))
              (kcol A r hr hpivA i) (pivot_eq_kcol A r hr hpivA i).symm
            rw [this, mul_zero]
          · have hz := hzeroA x (by omega) x.isLt
            rw [(pivot_eq_top_iff A x).mp hz (kcol A r hr hpivA i), mul_zero]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      rw [hsingle] at hzk
      exact (mul_eq_zero.mp hzk).resolve_right (kcol_ne_zero A r hr hpivA i)
    rw [← hc]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxr : (x : ℕ) < r
    · rw [hceq ⟨x, hxr⟩, zero_smul]
    · have hz := hzeroA x (by omega) x.isLt
      have hrow : A.row x = 0 := by
        funext j
        exact (pivot_eq_top_iff A x).mp hz j
      rw [hrow, smul_zero]
  intro i
  by_cases hpi' : pivot A i = ⊤
  · have hAi : A i = 0 := by
      funext j; exact (pivot_eq_top_iff A i).mp hpi' j
    have hBi : B i = 0 := by
      funext j
      exact (pivot_eq_top_iff B i).mp (by rw [← hpi i, hpi']) j
    exact ⟨0, by rw [hAi, hBi, smul_zero]⟩
  · have hir : (i : ℕ) < r := by
      by_contra hcon
      have hle : r ≤ (i : ℕ) := Nat.le_of_not_lt hcon
      exact hpi' (hzeroA i hle i.isLt)
    set k := kcol A r hr hpivA ⟨i, hir⟩ with hk
    have hpk : pivot A i = ((k : ℕ) : WithTop ℕ) := by
      calc pivot A i
          = pivot A ⟨i, lt_of_lt_of_le hir hr⟩ := rfl
        _ = _ := pivot_eq_kcol A r hr hpivA ⟨i, hir⟩
    have hpkB : pivot B i = ((k : ℕ) : WithTop ℕ) := by rw [← hpi i, hpk]
    have hAik : A i k ≠ 0 := pivot_ne_zero_entry A i hpk
    have hBik : B i k ≠ 0 := pivot_ne_zero_entry B i hpkB
    refine ⟨B i k / A i k, ?_⟩
    have hvi : B i - (B i k / A i k) • A i ∈ @matrixRowSpan m n A := by
      apply Submodule.sub_mem
      · rw [hspan]
        exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hvan : ∀ s : Fin r, (B i - (B i k / A i k) • A i) (kcol A r hr hpivA s) = 0 := by
      intro s
      by_cases hsi : s = ⟨i, hir⟩
      · subst hsi
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk]
        rw [div_mul_cancel₀ _ hAik, sub_self]
      · have hne : kcol A r hr hpivA s ≠ k := by
          intro hc
          exact hsi ((kcol_strictMono A r hr hpivA hmonoA).injective hc)
        have hsi' : i ≠ (⟨s, le_trans s.isLt hr⟩ : Fin m) := by
          intro hxy
          apply hsi
          have h1 : ((⟨s, le_trans s.isLt hr⟩ : Fin m) : ℕ) = s := rfl
          have h2 : (i : ℕ) = i := rfl
          exact Fin.ext (by rw [← h1, ← h2, hxy])
        have hA0 : A i (kcol A r hr hpivA s) = 0 :=
          haboveA s s.isLt i hsi' _ (pivot_eq_kcol A r hr hpivA s).symm
        have hB0 : B i (kcol A r hr hpivA s) = 0 :=
          haboveB s s.isLt i hsi' _ (by
            rw [← hpi ⟨s, le_trans s.isLt hr⟩, pivot_eq_kcol A r hr hpivA s])
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hA0, hB0]
        rw [mul_zero, sub_zero]
    have hz := key _ hvi hvan
    exact sub_eq_zero.mp hz

/-- 29. Theorem: for SREF `B`, `C` related both ways by `P`, `Q` (`B = PC`, `C = QB`),
the pivots agree and corresponding rows are proportional.

Note on the encoding: SREF entries are *not* normalized to `1`, so only
proportionality of corresponding rows holds, not equality -- e.g. `!![2, 0; 0, 1]` and
`!![1, 0; 0, 2]` are both SREF with the same row space, yet are unequal. The stronger
`B = C` holds for RREF (see `rref_unique_of_mul`). The `r = r'`-indexed form is also not
valid unless `r`, `r'` are exactly the numbers of nonzero rows. -/
theorem sref_unique (m n : ℕ) (B C : Matrix (Fin m) (Fin n) ℚ)
    (P Q : Matrix (Fin m) (Fin m) ℚ)
    (hB : IsSREF B) (hC : IsSREF C) (hP : B = P * C) (hQ : C = Q * B) :
    (∀ i, pivot B i = pivot C i) ∧ ∀ i, ∃ c : ℚ, C i = c • B i := by
  classical
  have hspan : @matrixRowSpan m n B = @matrixRowSpan m n C := matrixRowSpan_eq_of_mul B C P Q hP hQ
  have hpi : ∀ i : Fin m, pivot B i = pivot C i := pivot_eq_of_rowSpan_eq B C
    (isREF_of_isSREF hB) (isREF_of_isSREF hC) hspan
  exact ⟨hpi, sref_rows_proportional B C hB hC hspan hpi⟩

/-- 30. Definition: RREF (reduced row-echelon form): like SREF, with each pivot entry
equal to `1`. -/
def IsRREF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : Prop :=
  ∃ r : ℕ, ∃ hr : r ≤ m,
    (∀ i : ℕ, (hi : i < r) → pivot A ⟨i, lt_of_lt_of_le hi hr⟩ < ⊤) ∧
    (∀ i : ℕ, (hi : i + 1 < r) →
      pivot A ⟨i, lt_of_lt_of_le (Nat.le_of_lt hi) hr⟩ < pivot A ⟨i + 1, lt_of_lt_of_le hi hr⟩) ∧
    (∀ i : ℕ, (hri : r ≤ i) → (hi : i < m) → pivot A ⟨i, hi⟩ = ⊤) ∧
    (∀ i : ℕ, (hi : i < r) → ∀ (ℓ : Fin m) (j : Fin n),
      ((j : ℕ) : WithTop ℕ) = pivot A ⟨i, lt_of_lt_of_le hi hr⟩ →
      A ℓ j = if ℓ = ⟨i, lt_of_lt_of_le hi hr⟩ then 1 else 0)

private lemma IsRREF_decide {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    IsRREF A ↔
      ((List.range (m + 1)).any fun r => decide (
        (∀ i : Fin m, (i : ℕ) < r → pivotN A i < ⊤) ∧
        (∀ i : Fin m, (i : ℕ) + 1 < r → pivotN A i < pivotN A ((i : ℕ) + 1)) ∧
        (∀ i : Fin m, r ≤ (i : ℕ) → pivotN A i = ⊤) ∧
        (∀ i : Fin m, (i : ℕ) < r → ∀ ℓ : Fin m, ∀ j : Fin n,
          ((j : ℕ) : WithTop ℕ) = pivotN A i → A ℓ j = if ℓ = i then 1 else 0))) = true := by
  simp only [IsRREF, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, h1, h2, h3, h4⟩
    refine ⟨r, by omega, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [pivotN_of_lt A i.isLt]; exact h1 i hi
    · rw [pivotN_of_lt A i.isLt, pivotN_of_lt A (by omega)]; exact h2 i hi
    · rw [pivotN_of_lt A i.isLt]; exact h3 i hi i.isLt
    · rw [pivotN_of_lt A i.isLt]
      exact h4 i hi
  · rintro ⟨r, hr, h1, h2, h3, h4⟩
    refine ⟨r, by omega, fun i hi => ?_, fun i hi => ?_, fun i hi hm => ?_, fun i hi l j hj => ?_⟩
    · rw [← pivotN_of_lt A (lt_of_lt_of_le hi (by omega))]
      exact h1 ⟨i, lt_of_lt_of_le hi (by omega)⟩ hi
    · rw [← pivotN_of_lt A (by omega), ← pivotN_of_lt A (by omega)]
      exact h2 ⟨i, by omega⟩ hi
    · rw [← pivotN_of_lt A hm]; exact h3 ⟨i, hm⟩ hi
    · have hm : i < m := lt_of_lt_of_le hi (by omega)
      have hj' : ((j : ℕ) : WithTop ℕ) = pivotN A i := by rw [pivotN_of_lt A hm]; exact hj
      exact h4 ⟨i, hm⟩ hi l j hj'

/-- 31. Theorem: row additions and row multiplications (never by `0`) turn any `A`
into some RREF `D`. -/
theorem exists_rref_of_rowOpReach (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) :
    ∃ D, RowOpReach A D ∧ IsRREF D := by
  obtain ⟨B, hAB, hB⟩ := exists_sref_of_rowAddReach m n A
  obtain ⟨r, hr, hpiv, hmono, hzero, hclear⟩ := hB
  -- scale each pivot row so that its pivot entry becomes 1
  have key : ∀ t : ℕ, ∀ (ht : t ≤ r), ∃ C, RowOpReach A C ∧ IsSREF C ∧
      (∀ i : ℕ, (hi : i < r) → pivot C ⟨i, lt_of_lt_of_le hi hr⟩ = pivot B ⟨i, lt_of_lt_of_le hi hr⟩) ∧
      (∀ i : ℕ, r ≤ i → (hi : i < m) → pivot C ⟨i, hi⟩ = ⊤) ∧
      (∀ i : ℕ, (hi : i < t) → ∀ j : Fin n,
        ((j : ℕ) : WithTop ℕ) = pivot C ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ →
          C ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ j = 1) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨B, RowOpReach.add hAB, ⟨r, hr, hpiv, hmono, hzero, hclear⟩, fun i hi => rfl, hzero,
        fun i hi => absurd hi (by omega)⟩
    | succ t ih =>
      obtain ⟨C, hAC, hCS, hpeq, hz, hone⟩ := ih (by omega)
      by_cases ht' : t < r
      · have hpttop : pivot C ⟨t, lt_of_lt_of_le ht' hr⟩ < ⊤ := by
          rw [hpeq t ht']; exact hpiv t ht'
        obtain ⟨kvf, hpkv⟩ : ∃ kvf : Fin n, pivot C ⟨t, lt_of_lt_of_le ht' hr⟩ = (kvf : WithTop ℕ) :=
          pivot_exists_coe C _ hpttop
        have hct : C ⟨t, lt_of_lt_of_le ht' hr⟩ kvf ≠ 0 := pivot_eq_coe_ne_zero C hpkv
        refine ⟨C.updateRow ⟨t, lt_of_lt_of_le ht' hr⟩ (fun j => (C ⟨t, lt_of_lt_of_le ht' hr⟩ kvf)⁻¹ *
            C ⟨t, lt_of_lt_of_le ht' hr⟩ j), RowOpReach.mul hAC _ _ (inv_ne_zero hct),
          IsSREF_updateRow_mul C _ _ (inv_ne_zero hct) hCS, ?_, ?_, ?_⟩
        · intro i hi
          rw [pivot_updateRow_mul_eq C _ _ (inv_ne_zero hct) ⟨i, lt_of_lt_of_le hi hr⟩]
          exact hpeq i hi
        · intro i hri hi
          rw [pivot_updateRow_mul_eq C _ _ (inv_ne_zero hct) ⟨i, hi⟩]
          exact hz i hri hi
        · intro i hi j hj
          rcases Nat.lt_or_eq_of_le (by omega : i ≤ t) with hlt | heq
          · -- i < t: row i untouched
            have hne : (⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ : Fin m) ≠ ⟨t, lt_of_lt_of_le ht' hr⟩ := by
              intro hc
              have h2 := congrArg Fin.val hc
              simp only [Fin.val_mk] at h2
              omega
            have hrow : (C.updateRow ⟨t, lt_of_lt_of_le ht' hr⟩
                (fun j => (C ⟨t, lt_of_lt_of_le ht' hr⟩ kvf)⁻¹ * C ⟨t, lt_of_lt_of_le ht' hr⟩ j))
                ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ = C ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ :=
              Matrix.updateRow_ne hne
            rw [hrow]
            have hrowp : pivot (C.updateRow ⟨t, lt_of_lt_of_le ht' hr⟩
                (fun j => (C ⟨t, lt_of_lt_of_le ht' hr⟩ kvf)⁻¹ * C ⟨t, lt_of_lt_of_le ht' hr⟩ j))
                ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ =
                pivot C ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ :=
              pivot_congr hrow
            have hj' : ((j:ℕ) : WithTop ℕ) =
                pivot C ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ := by
              rw [← hrowp]
              exact hj
            exact hone i hlt j hj'
          · -- i = t
            have hfin : (⟨i, lt_of_lt_of_le (lt_of_lt_of_le hi ht) hr⟩ : Fin m) =
                ⟨t, lt_of_lt_of_le ht' hr⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
            have hj' : ((j:ℕ) : WithTop ℕ) = pivot C ⟨t, lt_of_lt_of_le ht' hr⟩ := by
              have h := hj
              rw [hfin, pivot_updateRow_mul_eq C ⟨t, lt_of_lt_of_le ht' hr⟩
                (C ⟨t, lt_of_lt_of_le ht' hr⟩ kvf)⁻¹ (inv_ne_zero hct)] at h
              exact h
            have hjk : j = kvf := Fin.ext (WithTop.coe_inj.mp (hj'.trans hpkv))
            rw [hjk]
            rw [hfin, Matrix.updateRow_self]
            show (C ⟨t, lt_of_lt_of_le ht' hr⟩ kvf)⁻¹ * C ⟨t, lt_of_lt_of_le ht' hr⟩ kvf = 1
            exact inv_mul_cancel₀ hct
      · exact ⟨C, hAC, hCS, hpeq, hz, fun i hi => hone i (by omega)⟩
  obtain ⟨D, hAD, hDS, hpeq, hz, hone⟩ := key r (le_refl r)
  obtain ⟨rD, hrD, hpivD, hmonoD, hzeroD, hclearD⟩ := hDS
  refine ⟨D, hAD, rD, hrD, hpivD, hmonoD, hzeroD, fun i hi ℓ j hj => ?_⟩
  have hplen : rD ≤ r := by
    by_contra hlt
    push_neg at hlt
    have hrm : r < m := lt_of_lt_of_le hlt hrD
    have h1 : pivot D ⟨r, hrm⟩ < ⊤ := hpivD r hlt
    have h2 : pivot D ⟨r, hrm⟩ = ⊤ := hz r (le_refl r) hrm
    rw [h2] at h1
    exact lt_irrefl _ h1
  by_cases hℓi : ℓ = ⟨i, lt_of_lt_of_le hi hrD⟩
  · subst hℓi
    rw [if_pos rfl]
    have hir : i < r := lt_of_lt_of_le hi hplen
    have hjD : ((j:ℕ) : WithTop ℕ) =
        pivot D ⟨i, lt_of_lt_of_le (lt_of_lt_of_le hir (le_refl r)) hr⟩ := by
      rw [show (⟨i, lt_of_lt_of_le (lt_of_lt_of_le hir (le_refl r)) hr⟩ : Fin m) =
        ⟨i, lt_of_lt_of_le hi hrD⟩ from rfl]
      exact hj
    exact hone i hir j hjD
  · rw [if_neg hℓi]
    exact hclearD i hi ℓ hℓi j hj

/-- 32. Example: an SREF `G₂` that is not RREF, made RREF `G₃` by multiplying rows by
`1/2` and `-1`. -/
theorem example_rref :
    IsSREF (!![2, 0, 46; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ) ∧
    ¬ IsRREF (!![2, 0, 46; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ) ∧
    IsRREF (!![1, 0, 23; 0, 1, 12] : Matrix (Fin 2) (Fin 3) ℚ) ∧
    RowOpReach (!![2, 0, 46; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ)
      (!![1, 0, 23; 0, 1, 12] : Matrix (Fin 2) (Fin 3) ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsSREF_decide]; decide
  · rw [IsRREF_decide]; decide
  · rw [IsRREF_decide]; decide
  · have h : (!![1, 0, 23; 0, 1, 12] : Matrix (Fin 2) (Fin 3) ℚ) =
        (((!![2, 0, 46; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ).updateRow 0
          (fun j => (1/2) * (!![2, 0, 46; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ) 0 j)).updateRow 1
          (fun j => (-1) * ((!![2, 0, 46; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ).updateRow 0
            (fun j => (1/2) * (!![2, 0, 46; 0, -1, -12] : Matrix (Fin 2) (Fin 3) ℚ) 0 j)) 1 j)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    rw [h]
    exact RowOpReach.mul (RowOpReach.mul (RowOpReach.add (RowAddReach.refl _)) 0 (1/2) (by norm_num))
      1 (-1) (by norm_num)

/-- A pivot index is at most the index of any nonzero entry in the same row. -/
private lemma pivot_le_of_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    (j : Fin n) (h : A i j ≠ 0) : pivot A i ≤ (j : WithTop ℕ) := by
  have hp : ∃ j, A i j ≠ 0 := ⟨j, h⟩
  rw [pivot, dif_pos hp]
  have hmem : j ∈ Finset.univ.filter (fun j : Fin n => A i j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
  exact WithTop.coe_le_coe.mpr (Finset.min'_le _ _ hmem)

private lemma det_eq_of_rowAddReach {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℚ}
    (h : RowAddReach A B) : B.det = A.det := by
  induction h with
  | refl => rfl
  | step h p q s hpq ih =>
    rename_i B
    have hkeep : (B.updateRow q (fun j => B q j + s * B p j)).det = B.det := by
      have := Matrix.det_updateRow_add_smul_self B hpq.symm s
      simpa [smul_eq_mul] using this
    rw [hkeep, ih]

private lemma det_eq_one_or_zero_of_rref_two {B : Matrix (Fin 2) (Fin 2) ℚ} (hR : IsRREF B) :
    B.det = 1 ∨ B.det = 0 := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := hR
  interval_cases r
  · right
    have a00 : B 0 0 = 0 := (pivot_eq_top_iff B 0).mp (h3 0 (by omega) (by omega)) 0
    have a01 : B 0 1 = 0 := (pivot_eq_top_iff B 0).mp (h3 0 (by omega) (by omega)) 1
    have a10 : B 1 0 = 0 := (pivot_eq_top_iff B 1).mp (h3 1 (by omega) (by omega)) 0
    have a11 : B 1 1 = 0 := (pivot_eq_top_iff B 1).mp (h3 1 (by omega) (by omega)) 1
    rw [Matrix.det_fin_two, a00, a01, a10, a11]
    ring
  · right
    have a10 : B 1 0 = 0 := (pivot_eq_top_iff B 1).mp (h3 1 (by omega) (by omega)) 0
    have a11 : B 1 1 = 0 := (pivot_eq_top_iff B 1).mp (h3 1 (by omega) (by omega)) 1
    rw [Matrix.det_fin_two, a10, a11]
    ring
  · left
    have hp0 : pivot B 0 < ⊤ := h1 0 (by omega)
    have hp1 : pivot B 1 < ⊤ := h1 1 (by omega)
    have hlt : pivot B 0 < pivot B 1 := h2 0 (by omega)
    have hne0 : ∃ j, B 0 j ≠ 0 := by
      by_contra hc0
      push_neg at hc0
      exact absurd ((pivot_eq_top_iff B 0).mpr hc0) hp0.ne
    obtain ⟨j0, hj0⟩ := hne0
    have hle0 : pivot B 0 ≤ (j0 : WithTop ℕ) := pivot_le_of_ne_zero B 0 j0 hj0
    have hne1 : ∃ j, B 1 j ≠ 0 := by
      by_contra hc1
      push_neg at hc1
      exact absurd ((pivot_eq_top_iff B 1).mpr hc1) hp1.ne
    obtain ⟨j1, hj1⟩ := hne1
    have hle1 : pivot B 1 ≤ (j1 : WithTop ℕ) := pivot_le_of_ne_zero B 1 j1 hj1
    rcases h0 : pivot B 0 with _ | k0
    · exact absurd h0 hp0.ne
    · rcases hh1 : pivot B 1 with _ | k1
      · exact absurd hh1 hp1.ne
      · have hlt' : k0 < k1 := by
          have := hlt
          rw [h0, hh1] at this
          exact WithTop.coe_lt_coe.mp this
        have hk1 : k1 < 2 := by
          have := hle1
          rw [hh1] at this
          have := WithTop.coe_le_coe.mp this
          omega
        have hk0 : k0 < 2 := by omega
        have hk0' : k0 = 0 := by omega
        have hk1' : k1 = 1 := by omega
        subst hk0'
        subst hk1'
        have e00 : B 0 0 = 1 := by
          have := h4 0 (by omega) 0 ⟨0, hk0⟩ (by exact h0.symm)
          simpa using this
        have e10 : B 1 0 = 0 := by
          have := h4 0 (by omega) 1 ⟨0, hk0⟩ (by exact h0.symm)
          simpa using this
        have e01 : B 0 1 = 0 := by
          have := h4 1 (by omega) 0 ⟨1, hk1⟩ (by exact hh1.symm)
          simpa using this
        have e11 : B 1 1 = 1 := by
          have := h4 1 (by omega) 1 ⟨1, hk1⟩ (by exact hh1.symm)
          simpa using this
        rw [Matrix.det_fin_two, e00, e01, e10, e11]
        ring

/-- 33. Example: row additions alone cannot turn the SREF `A = [[1, 0], [0, -1]]`
into an RREF (the determinant would change sign). -/
theorem example_not_rref_of_rowAddReach :
    ¬ ∃ B : Matrix (Fin 2) (Fin 2) ℚ,
      RowAddReach (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) B ∧ IsRREF B := by
  rintro ⟨B, hB, hR⟩
  have hdet : B.det = -1 := by
    rw [det_eq_of_rowAddReach hB]
    norm_num
  have h := det_eq_one_or_zero_of_rref_two hR
  rw [hdet] at h
  norm_num at h

/-- A matrix in reduced row-echelon form is in scaled row-echelon form. -/
private lemma isSREF_of_isRREF {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} (h : IsRREF A) :
    IsSREF A := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := h
  refine ⟨r, hr, h1, h2, h3, ?_⟩
  intro i hi ℓ hℓ j hj
  rw [h4 i hi ℓ j hj]
  rw [if_neg hℓ]

/-- The pivot entry of a RREF matrix is `1`. -/
private lemma rref_pivot_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    {r : ℕ} (hr : r ≤ m)
    (h4 : ∀ i : ℕ, (hi : i < r) → ∀ (ℓ : Fin m) (j : Fin n),
      ((j : ℕ) : WithTop ℕ) = pivot A ⟨i, lt_of_lt_of_le hi hr⟩ →
      A ℓ j = if ℓ = ⟨i, lt_of_lt_of_le hi hr⟩ then 1 else 0)
    {i : ℕ} (hi : i < r) (k : Fin n)
    (hk : pivot A ⟨i, lt_of_lt_of_le hi hr⟩ = ((k : ℕ) : WithTop ℕ)) :
    A ⟨i, lt_of_lt_of_le hi hr⟩ k = 1 := by
  rw [h4 i hi _ k hk.symm]
  rw [if_pos rfl]

/-- Two RREF matrices with the same row space are equal. -/
private theorem rref_unique_of_span {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (hA : IsRREF A) (hB : IsRREF B)
    (hspan : @matrixRowSpan m n A = @matrixRowSpan m n B) : A = B := by
  classical
  have hSA := isSREF_of_isRREF hA
  have hSB := isSREF_of_isRREF hB
  obtain ⟨rA, hrA, h1A, h2A, h3A, h4A⟩ := hA
  obtain ⟨rB, hrB, h1B, h2B, h3B, h4B⟩ := hB
  have hpi : ∀ i, pivot A i = pivot B i :=
    pivot_eq_of_rowSpan_eq A B (isREF_of_isSREF hSA) (isREF_of_isSREF hSB) hspan
  funext i
  obtain ⟨c, hc⟩ := sref_rows_proportional A B hSA hSB hspan hpi i
  by_cases htop : pivot A i = ⊤
  · have hAi : A i = 0 := by
      funext j; exact (pivot_eq_top_iff A i).mp htop j
    have hBi : B i = 0 := by
      funext j; exact (pivot_eq_top_iff B i).mp (by rw [← hpi i, htop]) j
    rw [hAi, hBi]
  · have hirA : (i : ℕ) < rA := by
      by_contra hcon
      have hle : rA ≤ (i : ℕ) := Nat.le_of_not_lt hcon
      exact htop (h3A i hle i.isLt)
    set k := kcol A rA hrA h1A ⟨i, hirA⟩ with hk
    have hpk : pivot A i = ((k : ℕ) : WithTop ℕ) := by
      calc pivot A i
          = pivot A ⟨i, lt_of_lt_of_le hirA hrA⟩ := rfl
        _ = _ := pivot_eq_kcol A rA hrA h1A ⟨i, hirA⟩
    have hpkB : pivot B i = ((k : ℕ) : WithTop ℕ) := by rw [← hpi i, hpk]
    have hirB : (i : ℕ) < rB := by
      by_contra hcon
      have hle : rB ≤ (i : ℕ) := Nat.le_of_not_lt hcon
      have htopB := h3B i hle i.isLt
      rw [hpkB] at htopB
      exact WithTop.coe_ne_top htopB
    have hpk' : pivot A ⟨i, lt_of_lt_of_le hirA hrA⟩ = ((k : ℕ) : WithTop ℕ) := hpk
    have hpkB' : pivot B ⟨i, lt_of_lt_of_le hirB hrB⟩ = ((k : ℕ) : WithTop ℕ) := hpkB
    have hAi1 : A i k = 1 := by
      have := rref_pivot_entry A (m := m) (n := n) (r := rA) hrA h4A hirA k hpk'
      simpa using this
    have hBi1 : B i k = 1 := by
      have := rref_pivot_entry B (m := m) (n := n) (r := rB) hrB h4B hirB k hpkB'
      simpa using this
    have hck : B i k = c * A i k := by
      have := congrFun hc k
      simpa only [Pi.smul_apply, smul_eq_mul] using this
    have hc1 : c = 1 := by
      rw [hAi1, hBi1, mul_one] at hck
      exact hck.symm
    rw [hc1, one_smul] at hc
    exact hc.symm


private lemma matrixRowSpan_updateRow_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (q : Fin m) (s : ℚ) (hs : s ≠ 0) :
    @matrixRowSpan m n (A.updateRow q (fun j => s * A q j)) = @matrixRowSpan m n A := by
  have hrow : (A.updateRow q (fun j => s * A q j)).row =
      Function.update A.row q (s • A.row q) := by
    funext i j
    by_cases hq : i = q
    · subst hq
      simp [Matrix.row, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
    · rw [Matrix.row, Matrix.row, Matrix.updateRow_ne hq, Function.update_of_ne hq]
  unfold matrixRowSpan
  rw [hrow]
  exact span_range_update_smul A.row q s hs

/-- Row operations do not change the row space. -/
private lemma matrixRowSpan_eq_of_rowOpReach {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℚ}
    (h : RowOpReach A B) : @matrixRowSpan m n A = @matrixRowSpan m n B := by
  induction h with
  | add h => exact matrixRowSpan_eq_of_rowAddReach h
  | mul h q s hs ih =>
    rw [ih]
    exact (matrixRowSpan_updateRow_smul _ q s hs).symm

/-- Two RREF matrices reachable from the same matrix are equal. -/
private theorem rref_unique_of_rowOp {m n : ℕ} (A B B' : Matrix (Fin m) (Fin n) ℚ)
    (hB : RowOpReach A B) (hB' : RowOpReach A B') (hR : IsRREF B) (hR' : IsRREF B') : B = B' := by
  have hspan : @matrixRowSpan m n B = @matrixRowSpan m n B' := by
    rw [← matrixRowSpan_eq_of_rowOpReach hB, matrixRowSpan_eq_of_rowOpReach hB']
  exact rref_unique_of_span B B' hR hR' hspan

/-- 34. Theorem: two RREF matrices `B`, `B'` related both ways by `P`, `Q` must be
equal. -/
theorem rref_unique_of_mul (m n : ℕ) (B B' : Matrix (Fin m) (Fin n) ℚ)
    (P Q : Matrix (Fin m) (Fin m) ℚ) (hB : IsRREF B) (hB' : IsRREF B')
    (hP : B = P * B') (hQ : B' = Q * B) :
    B = B' := by
  exact rref_unique_of_span B B' hB hB' (matrixRowSpan_eq_of_mul B B' P Q hP hQ)

/-- 35. Theorem: the RREF matrix obtained from `A` is unique. -/
theorem rref_unique (m n : ℕ) (A B B' : Matrix (Fin m) (Fin n) ℚ)
    (hB : RowOpReach A B) (hB' : RowOpReach A B') (hR : IsRREF B) (hR' : IsRREF B') :
    B = B' := by
  exact rref_unique_of_rowOp A B B' hB hB' hR hR'

/-! ## Systems and the qualitative theory -/

/-- 1. Theorem: for `m × n` `A` and `m × 1` `B`, with `G = [A, B]`: if `A` has an
`r`-order submatrix of nonzero determinant but none of order `r + 1`, then `AX = B` is
solvable iff `G` has no `(r + 1)`-order submatrix of nonzero determinant; the solution
is non-unique if `r < n` and unique if `r = n`. -/
theorem qualitative_theory_of_linear_system (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin 1) ℚ) (r : ℕ) (hr : r ≤ min m n)
    (hrA : HasNonzeroMinor A r) (hrmax : ∀ r' : ℕ, r < r' → ¬ HasNonzeroMinor A r') :
    (¬ HasNonzeroMinor (blockConcat A B) (r + 1) →
        eqSystem A B ∧
        (r < n → ∃ X Y : Matrix (Fin n) (Fin 1) ℚ, X ≠ Y ∧ A * X = B ∧ A * Y = B) ∧
        (r = n → ∀ X Y : Matrix (Fin n) (Fin 1) ℚ, A * X = B → A * Y = B → X = Y)) ∧
    (HasNonzeroMinor (blockConcat A B) (r + 1) → ¬ eqSystem A B) := by
  classical
  have hrankA : rank A = r := by
    rw [rank_finrank_span A]
    apply le_antisymm
    · by_contra hcon
      have hlt : r < Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) := not_le.mp hcon
      exact hrmax (r + 1) (by omega)
        (hasNonzeroMinor_of_le_finrank A (by omega))
    · have h : r ≤ rank A := Nat.le_findGreatest hr hrA
      exact h.trans_eq (rank_finrank_span A)
  refine ⟨?_, ?_⟩
  · intro hnoG
    have hle : rank (blockConcat A B) ≤ r := by
      have hnot : ¬ r < rank (blockConcat A B) := by
        intro hlt
        apply hnoG
        rw [rank_finrank_span] at hlt
        exact hasNonzeroMinor_of_le_finrank (blockConcat A B) (by omega)
      exact not_lt.mp hnot
    have hge : r ≤ rank (blockConcat A B) := by
      rw [← hrankA]
      rw [rank_finrank_span A, rank_finrank_span]
      apply Submodule.finrank_mono
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.castSucc, col_bc_left20 A B j⟩
    have hrank : rank (blockConcat A B) = rank A := by
      rw [hrankA]
      exact le_antisymm hle hge
    have huniq := (solvability_criterion_by_rank m n A B).1 hrank
    refine ⟨huniq.1, ?_, ?_⟩
    · intro hrn
      exact huniq.2.1 (by rw [hrankA]; exact hrn)
    · intro hrn
      exact huniq.2.2 (by rw [hrankA]; exact hrn)
  · intro hG hsys
    obtain ⟨C, hC⟩ := hsys
    have hrank : rank (blockConcat A B) = r := by
      rw [show blockConcat A B = blockConcat A (A * C) from congrArg (blockConcat A) hC.symm,
        rank_blockConcat_mul m n 1 A C]
      exact hrankA
    have h1 : r + 1 ≤ m := by
      obtain ⟨rows, cols, hri, hci, hdet⟩ := hG
      simpa using Fintype.card_le_of_injective rows hri
    have h2 : r + 1 ≤ n + 1 := by
      obtain ⟨rows, cols, hri, hci, hdet⟩ := hG
      simpa using Fintype.card_le_of_injective cols hci
    have hle : r + 1 ≤ rank (blockConcat A B) :=
      Nat.le_findGreatest (Nat.le_min.mpr ⟨h1, h2⟩) hG
    omega

private lemma col_bc_gen_left {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin t) ℚ) (j : Fin n) :
    (blockConcat A B).col (Fin.castAdd t j) = A.col j := by
  funext i
  simp only [blockConcat, Matrix.submatrix_apply, id, Matrix.col_apply,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromCols_apply_inl]

private lemma col_bc_gen_right {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin t) ℚ) (k : Fin t) :
    (blockConcat A B).col (Fin.natAdd n k) = B.col k := by
  funext i
  simp only [blockConcat, Matrix.submatrix_apply, id, Matrix.col_apply,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromCols_apply_inr]

private lemma span_col_bc_gen {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin t) ℚ) :
    Submodule.span ℚ (Set.range (blockConcat A B).col) =
      Submodule.span ℚ (Set.range A.col) ⊔ Submodule.span ℚ (Set.range B.col) := by
  have hcast : ∀ (j : Fin n), finSumFinEquiv.symm (Fin.castAdd t j) = Sum.inl j :=
    fun j => finSumFinEquiv_symm_apply_castAdd j
  have hnat : ∀ (k : Fin t), finSumFinEquiv.symm (Fin.natAdd n k) = Sum.inr k :=
    fun k => finSumFinEquiv_symm_apply_natAdd k
  have hrange : Set.range (blockConcat A B).col = Set.range A.col ∪ Set.range B.col := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      rcases h : finSumFinEquiv.symm i with j | k
      · left
        refine ⟨j, ?_⟩
        have hi : i = Fin.castAdd t j := by
          apply finSumFinEquiv.symm.injective
          rw [h, hcast]
        rw [hi, col_bc_gen_left]
      · right
        refine ⟨k, ?_⟩
        have hi : i = Fin.natAdd n k := by
          apply finSumFinEquiv.symm.injective
          rw [h, hnat]
        rw [hi, col_bc_gen_right]
    · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨Fin.castAdd t j, col_bc_gen_left A B j⟩
      · exact ⟨Fin.natAdd n k, col_bc_gen_right A B k⟩
  rw [hrange, Submodule.span_union]

/-- 2. Theorem: for `m × n` `A` and `m × t` `B`, with `G = [A, B]` and `A` having an
`r`-order nonzero-determinant submatrix but none of order `r + 1`: if `AC = B` then `G`
has no such `(r + 1)`-order submatrix; conversely if `G` has none then some `C` has
`AC = B`, non-uniquely when `r < n` and uniquely when `r = n`.

Encoding restriction: `t > 0` is assumed because the statement is phrased for a
nonempty block `B` of `t` columns; the case `t = 0` (a single empty right-hand side,
where `A * 0 = 0` is always solvable) is not covered here. -/
theorem qualitative_theory_of_linear_system_general (m n t : ℕ) (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin m) (Fin t) ℚ) (r : ℕ) (hr : r ≤ min m n)
    (hrA : HasNonzeroMinor A r) (hrmax : ∀ r' : ℕ, r < r' → ¬ HasNonzeroMinor A r')
    (ht : 0 < t) :
    ((∃ C : Matrix (Fin n) (Fin t) ℚ, A * C = B) → ¬ HasNonzeroMinor (blockConcat A B) (r + 1)) ∧
    (¬ HasNonzeroMinor (blockConcat A B) (r + 1) → ∃ C : Matrix (Fin n) (Fin t) ℚ, A * C = B) ∧
    (¬ HasNonzeroMinor (blockConcat A B) (r + 1) → r < n →
        ∃ C C' : Matrix (Fin n) (Fin t) ℚ, C ≠ C' ∧ A * C = B ∧ A * C' = B) ∧
    (¬ HasNonzeroMinor (blockConcat A B) (r + 1) → r = n →
        ∀ C C' : Matrix (Fin n) (Fin t) ℚ, A * C = B → A * C' = B → C = C') := by
  classical
  have hrankA : rank A = r := by
    rw [rank_finrank_span A]
    apply le_antisymm
    · by_contra hcon
      have hlt : r < Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) := not_le.mp hcon
      exact hrmax (r + 1) (by omega)
        (hasNonzeroMinor_of_le_finrank A (by omega))
    · have h : r ≤ rank A := Nat.le_findGreatest hr hrA
      exact h.trans_eq (rank_finrank_span A)
  have hle_bc : rank A ≤ rank (blockConcat A B) := by
    rw [rank_finrank_span A, rank_finrank_span]
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨Fin.castAdd t j, col_bc_gen_left A B j⟩
  have span_B_le : rank (blockConcat A B) = rank A →
      Submodule.span ℚ (Set.range B.col) ≤ Submodule.span ℚ (Set.range A.col) := by
    intro h
    rw [rank_finrank_span, rank_finrank_span, span_col_bc_gen] at h
    by_contra hcon
    have hlt : Module.finrank ℚ ↑(Submodule.span ℚ (Set.range A.col)) <
        Module.finrank ℚ ↑(Submodule.span ℚ (Set.range A.col) ⊔
          Submodule.span ℚ (Set.range B.col)) := by
      refine lt_of_le_of_ne (Submodule.finrank_mono le_sup_left) ?_
      intro heq
      apply hcon
      have heq2 : Submodule.span ℚ (Set.range A.col) =
          Submodule.span ℚ (Set.range A.col) ⊔ Submodule.span ℚ (Set.range B.col) :=
        Submodule.eq_of_le_of_finrank_eq le_sup_left heq
      calc Submodule.span ℚ (Set.range B.col)
          ≤ Submodule.span ℚ (Set.range A.col) ⊔ Submodule.span ℚ (Set.range B.col) := le_sup_right
        _ = Submodule.span ℚ (Set.range A.col) := heq2.symm
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℚ (Set.range A.col)) (Submodule.span ℚ (Set.range B.col))
    have h2 : 0 ≤ Module.finrank ℚ ↑(Submodule.span ℚ (Set.range A.col) ⊓
        Submodule.span ℚ (Set.range B.col)) := Nat.zero_le _
    omega
  have hrank_bc : ¬ HasNonzeroMinor (blockConcat A B) (r + 1) →
      rank (blockConcat A B) = rank A := by
    intro hnoG
    have hle : rank (blockConcat A B) ≤ r := by
      have hnot : ¬ r < rank (blockConcat A B) := by
        intro hlt
        apply hnoG
        rw [rank_finrank_span] at hlt
        exact hasNonzeroMinor_of_le_finrank (blockConcat A B) (by omega)
      exact not_lt.mp hnot
    rw [hrankA]
    exact le_antisymm hle (hrankA ▸ hle_bc)
  -- span-space form of the system
  have hspanA : Submodule.span ℚ (Set.range A.col) = LinearMap.range A.mulVecLin := by
    rw [Matrix.range_mulVecLin]
  have hspanBC : Submodule.span ℚ (Set.range (blockConcat A B).col) =
      Submodule.span ℚ (Set.range A.col) ⊔ Submodule.span ℚ (Set.range B.col) :=
    span_col_bc_gen A B
  have hsys_iff : (∃ C : Matrix (Fin n) (Fin t) ℚ, A * C = B) ↔
      Submodule.span ℚ (Set.range B.col) ≤ Submodule.span ℚ (Set.range A.col) := by
    constructor
    · rintro ⟨C, hC⟩
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      show B.col k ∈ Submodule.span ℚ (Set.range A.col)
      have hcol : B.col k = A.mulVec (C.col k) := by
        funext i
        have h := congrFun (congrFun hC i) k
        simpa [Matrix.mul_apply, Matrix.col, Matrix.mulVec, dotProduct] using h.symm
      rw [hcol, hspanA]
      exact ⟨C.col k, rfl⟩
    · intro h
      choose c hc using fun k => (Submodule.mem_span_range_iff_exists_fun ℚ).mp
        (h (Submodule.subset_span ⟨k, rfl⟩))
      refine ⟨fun j k => c k j, ?_⟩
      ext i k
      have hk := congrFun (hc k) i
      simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
      simpa [Matrix.mul_apply, mul_comm] using hk
  -- the augmented span is exactly A's span once the system is solvable
  have hspan_eq_of_sys : (∃ C : Matrix (Fin n) (Fin t) ℚ, A * C = B) →
      Submodule.span ℚ (Set.range (blockConcat A B).col) =
        Submodule.span ℚ (Set.range A.col) := by
    intro hsys
    rw [hspanBC]
    exact sup_eq_left.mpr (hsys_iff.mp hsys)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- solvable ⇒ no (r+1)-minor of [A, B]
    rintro hsys hG
    have hrank : rank (blockConcat A B) = rank A := by
      rw [rank_finrank_span, rank_finrank_span, hspan_eq_of_sys hsys]
    rw [hrankA] at hrank
    have hle : r + 1 ≤ rank (blockConcat A B) := by
      have h1 : r + 1 ≤ m := by
        obtain ⟨rows, cols, hri, hci, hdet⟩ := hG
        simpa using Fintype.card_le_of_injective rows hri
      have h2 : r + 1 ≤ n + t := by
        obtain ⟨rows, cols, hri, hci, hdet⟩ := hG
        simpa using Fintype.card_le_of_injective cols hci
      exact Nat.le_findGreatest (Nat.le_min.mpr ⟨h1, h2⟩) hG
    omega
  · -- no (r+1)-minor ⇒ solvable
    intro hnoG
    have hrank := hrank_bc hnoG
    exact hsys_iff.mpr (span_B_le hrank)
  · -- no (r+1)-minor and r < n ⇒ a second solution
    intro hnoG hrn
    have hrank := hrank_bc hnoG
    obtain ⟨C, hC⟩ := hsys_iff.mpr (span_B_le hrank)
    have hker : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      intro hbot
      have hfr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have hrk : Module.finrank ℚ (LinearMap.range A.mulVecLin) = rank A := by
        rw [rank_finrank_span, Matrix.range_mulVecLin]
      have hdom : Module.finrank ℚ (Fin n → ℚ) = n :=
        (Module.finrank_fintype_fun_eq_card ℚ).trans (by simp)
      rw [hbot, finrank_bot, hrk, hdom, hrankA] at hfr
      omega
    obtain ⟨v, hvker, hvne⟩ := (Submodule.ne_bot_iff _).mp hker
    have hv : A.mulVec v = 0 := hvker
    let k0 : Fin t := ⟨0, ht⟩
    set vv : Matrix (Fin n) (Fin t) ℚ := fun j _ => v j with hvv
    have hAv : A * vv = 0 := by
      ext i k
      have := congrFun hv i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hvv] using this
    refine ⟨C + vv, C, ?_, ?_, ?_⟩
    · intro hc
      apply hvne
      have := congrArg (fun M => M - C) hc
      ext i
      have h2 := congrFun (congrFun this i) k0
      simp only [Pi.add_apply, add_sub_cancel_left, Pi.sub_apply, hvv, Pi.zero_apply,
        sub_self] at h2
      exact h2
    · rw [Matrix.mul_add, hC, hAv, add_zero]
    · exact hC
  · -- no (r+1)-minor and r = n ⇒ unique solution
    intro hnoG hrn C C' hC hC'
    have hrank := hrank_bc hnoG
    have hdiff : A * (C - C') = 0 := by rw [Matrix.mul_sub, hC, hC', sub_self]
    have hker : LinearMap.ker A.mulVecLin = ⊥ := by
      have hfr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      have hrk : Module.finrank ℚ (LinearMap.range A.mulVecLin) = rank A := by
        rw [rank_finrank_span, Matrix.range_mulVecLin]
      have hdom : Module.finrank ℚ (Fin n → ℚ) = n :=
        (Module.finrank_fintype_fun_eq_card ℚ).trans (by simp)
      rw [hrk, hrankA, hrn, hdom] at hfr
      have hzero : Module.finrank ℚ (LinearMap.ker A.mulVecLin) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hzero
    have hzero : C - C' = 0 := by
      ext j k
      have hmem : (C - C').col k ∈ LinearMap.ker A.mulVecLin := by
        have : A.mulVec ((C - C').col k) = 0 := by
          funext i
          have h1 := congrFun (congrFun hdiff i) k
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib,
            sub_mul] using h1
        exact this
      rw [hker, Submodule.mem_bot] at hmem
      exact congrFun hmem j
    exact sub_eq_zero.mp hzero

end Det
