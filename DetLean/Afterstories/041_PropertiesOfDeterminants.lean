import DetLean.Prelude
import DetLean.Matrix.Basic
import DetLean.Determinant.Definition
import DetLean.Chapter.«002_Determinants»
import Mathlib.Tactic

/-!
# Properties of determinants

Expansion about any row, expansion about the first two columns, the classical
properties of the determinant (alternating, antisymmetric, multilinear,
invariant under column additions), the determination of the determinant
function from its properties, and the generalisation to `m`-multiplicative
"determinant-like" functions.
-/

namespace Det


open Matrix

/-- For an injective family of rows and columns, the absolute value of the determinant of
the selected submatrix does not depend on the order in which the indices are listed. -/
private lemma abs_det_submatrix_eq_orderEmb {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (rows : Fin k → Fin m) (cols : Fin k → Fin n)
    (hri : Function.Injective rows) (hci : Function.Injective cols)
    (hI : (Finset.image rows Finset.univ).card = k)
    (hJ : (Finset.image cols Finset.univ).card = k) :
    |(A.submatrix rows cols).det| =
      |(A.submatrix
        (fun i => (Finset.image rows Finset.univ).orderEmbOfFin hI i)
        (fun j => (Finset.image cols Finset.univ).orderEmbOfFin hJ j)).det| := by
  classical
  set I : Finset (Fin m) := Finset.image rows Finset.univ with hI'
  set J : Finset (Fin n) := Finset.image cols Finset.univ with hJ'
  have hIcard : I.card = k := by rw [hI']; exact hI
  have hJcard : J.card = k := by rw [hJ']; exact hJ
  let rE : Fin k ≃ I := Equiv.ofBijective
    (fun i => ⟨rows i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩) (by
      constructor
      · intro a b h
        exact hri (Subtype.ext_iff.mp h)
      · rintro ⟨x, hx⟩
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
        exact ⟨i, Subtype.ext hi⟩)
  let cE : Fin k ≃ J := Equiv.ofBijective
    (fun j => ⟨cols j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩) (by
      constructor
      · intro a b h
        exact hci (Subtype.ext_iff.mp h)
      · rintro ⟨x, hx⟩
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx
        exact ⟨j, Subtype.ext hj⟩)
  let rO : Fin k ≃ I := I.orderIsoOfFin hIcard
  let cO : Fin k ≃ J := J.orderIsoOfFin hJcard
  let X : Matrix I J ℚ := A.submatrix (fun i => (i : Fin m)) (fun j => (j : Fin n))
  have h3 : X.submatrix rE cE = A.submatrix rows cols := by
    ext i j
    simp [X, rE, cE]
  have h4 : X.submatrix rO cO = A.submatrix
      (fun i => (Finset.image rows Finset.univ).orderEmbOfFin hI i)
      (fun j => (Finset.image cols Finset.univ).orderEmbOfFin hJ j) := by
    ext i j
    simp [X, rO, cO, hI', hJ']
  set M : Matrix (Fin k) (Fin k) ℚ := X.submatrix (fun i => (rO i : I)) (fun j => (cO j : J)) with hM
  have hE : X.submatrix rE cE = M.submatrix (rE.trans rO.symm) (cE.trans cO.symm) := by
    rw [hM]
    ext i j
    simp only [submatrix_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [← h3, ← h4, hE]
  set σ : Equiv.Perm (Fin k) := rE.trans rO.symm with hσ
  set τ : Equiv.Perm (Fin k) := cE.trans cO.symm with hτ
  have e1 : M.submatrix σ τ = (M.submatrix id τ).submatrix σ id := by
    rw [submatrix_submatrix]
    rfl
  rw [e1, Matrix.det_permute, Matrix.det_permute']
  rw [abs_mul, abs_mul]
  have hs1 : |(Equiv.Perm.sign σ : ℚ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  have hs2 : |(Equiv.Perm.sign τ : ℚ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> norm_num
  rw [hs1, hs2, one_mul, one_mul]

/-- If the row `k` of a square matrix is a linear combination of all rows, in which the
coefficient of row `k` itself is `0`, then the determinant vanishes. -/
private lemma det_eq_zero_of_row_combination {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ)
    (k : Fin N) (c : Fin N → ℚ) (h : M k = ∑ i, c i • M i) (hck : c k = 0) : M.det = 0 := by
  have h' : M = M.updateRow k (∑ i, c i • M i) := by
    rw [← h, updateRow_eq_self]
  rw [h']
  rw [Matrix.det_updateRow_sum, hck]
  simp

/-- A nonzero `r × r` minor forces `r ≤ rank A`. -/
private lemma le_rank_of_det_submatrix_ne_zero {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (rows : Fin r → Fin m) (cols : Fin r → Fin n) (hdet : (A.submatrix rows cols).det ≠ 0) :
    r ≤ A.rank := by
  have hli : LinearIndependent ℚ (fun j : Fin r => A.col (cols j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 : (A.submatrix rows cols) *ᵥ c = 0 := by
      funext i
      have h3 := congrFun hc (rows i)
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
        Pi.zero_apply] at h3
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, mul_comm] using h3
    have h4 := Matrix.eq_zero_of_mulVec_eq_zero hdet h2
    exact congrFun h4
  have h1 : r = Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : Fin r => A.col (cols j)))) := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h2 : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : Fin r => A.col (cols j))))
      ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) :=
    Submodule.finrank_mono (Submodule.span_mono (Set.range_subset_iff.mpr (fun j => ⟨cols j, rfl⟩)))
  rw [Matrix.rank_eq_finrank_span_cols]
  omega

/-- (1) If `r ≤ rank A` there is an `r × r` minor with nonzero determinant, with
injectively listed rows and columns. -/
private lemma exists_minor_of_rank_ge {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (h : r ≤ A.rank) :
    ∃ rows : Fin r → Fin m, ∃ cols : Fin r → Fin n,
      Function.Injective rows ∧ Function.Injective cols ∧ (A.submatrix rows cols).det ≠ 0 := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols] at h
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

/-- General form of (2): if all `(r+1) × (r+1)` minors vanish and there is a nonzero
`r × r` minor, then every row of `A` is a linear combination of the `r` selected rows. -/
lemma row_mem_span_of_forall_minor_eq_zero {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (hminor : ∀ (rows' : Fin (r + 1) → Fin m) (cols' : Fin (r + 1) → Fin n),
      Function.Injective rows' → Function.Injective cols' → (A.submatrix rows' cols').det = 0)
    (rows : Fin r → Fin m) (cols : Fin r → Fin n)
    (_hri : Function.Injective rows) (_hci : Function.Injective cols)
    (hdet : (A.submatrix rows cols).det ≠ 0) (p : Fin m) :
    ∃ d : Fin r → ℚ, ∀ t, A p t = ∑ s, d s * A (rows s) t := by
  classical
  -- rank bound from the vanishing of all (r+1)-minors
  have hrank : A.rank ≤ r := by
    by_contra hlt
    push_neg at hlt
    have hle : r + 1 ≤ A.rank := hlt
    obtain ⟨rows', cols', hri', hci', hdet'⟩ := exists_minor_of_rank_ge A hle
    exact hdet' (hminor rows' cols' hri' hci')
  -- the selected rows span the whole row space
  have hBrank : (A.submatrix rows id).rank = r := by
    apply le_antisymm
    · simpa using (A.submatrix rows id).rank_le_height
    · refine le_rank_of_det_submatrix_ne_zero (A.submatrix rows id) id cols ?_
      simpa [submatrix_submatrix] using hdet
  have hspan_eq : Submodule.span ℚ (Set.range (fun s => A.row (rows s))) =
      Submodule.span ℚ (Set.range A.row) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_mono (Set.range_subset_iff.mpr (fun s => ⟨rows s, rfl⟩))
    · have hrow : (fun s => A.row (rows s)) = (A.submatrix rows id).row := by
        funext s
        rfl
      have hleft : Module.finrank ℚ
          (Submodule.span ℚ (Set.range (fun s => A.row (rows s)))) = r := by
        rw [hrow, ← Matrix.rank_eq_finrank_span_row, hBrank]
      have hright : Module.finrank ℚ (Submodule.span ℚ (Set.range A.row)) = A.rank :=
        (Matrix.rank_eq_finrank_span_row A).symm
      have hge : r ≤ A.rank := le_rank_of_det_submatrix_ne_zero A rows cols hdet
      rw [hleft, hright]
      omega
  have hmem : A.row p ∈ Submodule.span ℚ (Set.range (fun s => A.row (rows s))) := by
    rw [hspan_eq]
    exact Submodule.subset_span ⟨p, rfl⟩
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  refine ⟨d, fun t => ?_⟩
  have := congrFun hd t
  simpa [Finset.sum_apply, smul_eq_mul, Matrix.row] using this.symm

/-- (2) In the form asked for: if all `(r+1) × (r+1)` minors selected from finsets vanish
and the top-left `r × r` block has nonzero determinant, then each row is a combination of
the first `r` rows. -/
private lemma row_mem_span_of_max_minor {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (hrw : ∀ (I' : Finset (Fin m)) (J' : Finset (Fin n)) (hI' : I'.card = r + 1) (hJ' : J'.card = r + 1),
      (A.submatrix (fun i : Fin (r + 1) => (I'.orderEmbOfFin hI' i : Fin m))
        (fun j : Fin (r + 1) => (J'.orderEmbOfFin hJ' j : Fin n))).det = 0)
    (hr : r ≤ m) (hn : r ≤ n)
    (hdet : (A.submatrix (fun i : Fin r => ⟨i, lt_of_lt_of_le i.isLt hr⟩)
      (fun j : Fin r => ⟨j, lt_of_lt_of_le j.isLt hn⟩)).det ≠ 0) (p : Fin m) :
    ∃ d : Fin r → ℚ, ∀ t, A p t = ∑ s, d s * A ⟨s, lt_of_lt_of_le s.isLt hr⟩ t := by
  classical
  -- convert the finset hypothesis into the clean injective-index form
  have hminor : ∀ (rows' : Fin (r + 1) → Fin m) (cols' : Fin (r + 1) → Fin n),
      Function.Injective rows' → Function.Injective cols' → (A.submatrix rows' cols').det = 0 := by
    intro rows' cols' hri' hci'
    have hI : (Finset.image rows' Finset.univ).card = r + 1 := by
      rw [Finset.card_image_of_injective _ hri', Finset.card_univ, Fintype.card_fin]
    have hJ : (Finset.image cols' Finset.univ).card = r + 1 := by
      rw [Finset.card_image_of_injective _ hci', Finset.card_univ, Fintype.card_fin]
    have hzero := hrw _ _ hI hJ
    have habs := abs_det_submatrix_eq_orderEmb A rows' cols' hri' hci' hI hJ
    rw [hzero, abs_zero] at habs
    exact abs_eq_zero.mp habs
  obtain ⟨d, hd⟩ := row_mem_span_of_forall_minor_eq_zero A hminor
    (Fin.castLE hr) (Fin.castLE hn) (Fin.castLE_injective _) (Fin.castLE_injective _)
    (by simpa using hdet) p
  refine ⟨d, fun t => ?_⟩
  have := hd t
  simpa [Fin.castLE] using this


end Det

namespace Det

open Matrix

/-! ## Scaffolding -/

/-- A `2 × 2` matrix from four entries. -/
private def block2 (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, d]

/-- The index `0` of `Fin n`, for `n ≥ 2`. -/
private def idx1 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

/-- The index `1` of `Fin n`, for `n ≥ 2`. -/
private def idx2 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨1, by omega⟩

private lemma idx1_ne_idx2 {n : ℕ} (hn : 2 ≤ n) : idx1 hn ≠ idx2 hn := by
  intro h
  have hv := congrArg Fin.val h
  simp [idx1, idx2] at hv

/-- The submatrix of `A` on the rows `I` and the columns `J` (both of cardinality `r`),
in increasing order. -/
private def submatrixOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (r : ℕ) (hI : I.card = r) (hJ : J.card = r) :
    Matrix (Fin r) (Fin r) ℤ :=
  A.submatrix (fun t => I.orderEmbOfFin hI t) (fun t => J.orderEmbOfFin hJ t)

/-- The submatrix of `A` obtained by deleting the rows `I` and the columns `J`
(both of cardinality `r`). -/
private def minorOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (r : ℕ) (hI : I.card = r) (hJ : J.card = r) :
    Matrix (Fin (m - r)) (Fin (n - r)) ℤ :=
  A.submatrix
    (fun t => (Finset.univ \ I).orderEmbOfFin
      (by rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI]) t)
    (fun t => (Finset.univ \ J).orderEmbOfFin
      (by rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hJ]) t)

/-- The matrix obtained from `A` by swapping the columns `p` and `q`. -/
private def swapCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p q : Fin n) :
    Matrix (Fin m) (Fin n) ℤ :=
  A.submatrix id (Equiv.swap p q)

/-- `f` is multilinear in the columns. -/
private def Multilinear {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  ∀ (j : Fin n) (a : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (s t : ℤ),
    f (a.updateCol j (fun i => s * x i + t * y i))
      = s * f (a.updateCol j x) + t * f (a.updateCol j y)

/-- `f` is alternating: it vanishes on matrices with two equal columns. -/
private def Alternating {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n), p ≠ q → (∀ i, A i p = A i q) → f A = 0

/-- `f` is antisymmetric: swapping two columns changes the sign. -/
private def SwapNeg {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n), p < q → f (swapCols A p q) = -f A

/-- Proposition I: a matrix with two equal adjacent columns has value zero. -/
private def AdjacentEqualZero {n : ℕ} (d : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : (j : ℕ) + 1 < n),
    (∀ i, A i j = A i ⟨(j : ℕ) + 1, hj⟩) → d A = 0

/-- Proposition II: swapping two adjacent columns changes the sign. -/
private def AdjacentSwapNeg {n : ℕ} (d : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (hj : (j : ℕ) + 1 < n),
    d (swapCols A j ⟨(j : ℕ) + 1, hj⟩) = -d A

/-- `f` is linear in the first column. -/
private def LinearInFirstColumn {n : ℕ} (hn : 1 ≤ n) (f : Matrix (Fin n) (Fin n) ℤ → ℤ) :
    Prop :=
  ∀ (a : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) (s t : ℤ),
    f (a.updateCol ⟨0, hn⟩ (fun i => s * x i + t * y i))
      = s * f (a.updateCol ⟨0, hn⟩ x) + t * f (a.updateCol ⟨0, hn⟩ y)

/-- `f` is invariant under column additions. -/
private def ColumnAddInvariant {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (s : ℤ), p ≠ q →
    f (A.updateCol q fun i => A i q + s * A i p) = f A

/-- `f` is homogeneous in each column. -/
private def HomogeneousCols {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  ∀ (j : Fin n) (a : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) (s : ℤ),
    f (a.updateCol j (fun i => s * x i)) = s * f (a.updateCol j x)

/-- `f` is homogeneous in each column with respect to the multiplicative function `m`. -/
private def MultiplicativeHomogeneous {n : ℕ} (m : ℤ → ℤ)
    (f : Matrix (Fin n) (Fin n) ℤ → ℤ) : Prop :=
  ∀ (j : Fin n) (a : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) (s : ℤ),
    f (a.updateCol j (fun i => s * x i)) = m s * f (a.updateCol j x)

/-- Reachability by finitely many column additions. -/
private inductive ColumnAddReachable {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℤ → Matrix (Fin m) (Fin n) ℤ → Prop
  | refl (A : Matrix (Fin m) (Fin n) ℤ) : ColumnAddReachable A A
  | step {A B : Matrix (Fin m) (Fin n) ℤ} (h : ColumnAddReachable A B)
      (p q : Fin n) (s : ℤ) (hpq : p ≠ q) :
      ColumnAddReachable A (B.updateCol q fun i => B i q + s * B i p)

/-! ## Local lemmas for the column manipulations -/

private lemma Multilinear_add {n : ℕ} {f : Matrix (Fin n) (Fin n) ℤ → ℤ}
    (h : Multilinear f) (j : Fin n) (a : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    f (a.updateCol j (fun i => x i + y i)) = f (a.updateCol j x) + f (a.updateCol j y) := by
  have h' := h j a x y 1 1
  simpa using h'

private lemma updateCol_comm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) {j k : Fin n}
    (hjk : j ≠ k) (u v : Fin m → ℤ) :
    (A.updateCol j u).updateCol k v = (A.updateCol k v).updateCol j u := by
  ext i x
  simp only [updateCol_apply]
  by_cases hxj : x = j
  · subst hxj
    simp [hjk]
  · by_cases hxk : x = k
    · subst hxk
      simp [hxj]
    · simp [hxj, hxk]

private lemma swapCols_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) {p q : Fin n}
    (hpq : p ≠ q) :
    swapCols A p q = (A.updateCol p (fun i => A i q)).updateCol q (fun i => A i p) := by
  ext i k
  simp only [updateCol_apply, swapCols, submatrix_apply, id_eq]
  by_cases hk : k = p
  · subst hk
    simp [hpq]
  · by_cases hk2 : k = q
    · subst hk2
      simp [hk]
    · rw [Equiv.swap_apply_of_ne_of_ne hk hk2]
      simp [hk, hk2]

private lemma double_update_cancel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {j k : Fin n}
    (hjk : j ≠ k) :
    (A.updateCol k (fun i => A i k)).updateCol j (fun i => A i j) = A := by
  ext i x
  simp only [updateCol_apply]
  by_cases hx : x = j
  · subst hx
    simp [hjk]
  · by_cases hx2 : x = k
    · subst hx2
      simp [hx]
    · simp [hx, hx2]

private lemma antisym_bilinear {G : Type*} [AddCommGroup G]
    (P : G → G → ℤ)
    (h1 : ∀ u v w, P (u + v) w = P u w + P v w)
    (h2 : ∀ u v w, P u (v + w) = P u v + P u w)
    (h0 : ∀ u, P u u = 0) (x y : G) : P y x = - P x y := by
  have h := h0 (x + y)
  rw [h1, h2, h2] at h
  have hx := h0 x
  have hy := h0 y
  linarith

private lemma perm_action (n : ℕ) (d : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hII : AdjacentSwapNeg d) :
    ∀ σ : Equiv.Perm (Fin n), ∀ A : Matrix (Fin n) (Fin n) ℤ,
      d (A.submatrix id σ) = (σ.sign : ℤ) * d A := by
  intro σ
  cases n with
  | zero =>
    have h1 : σ = 1 := Subsingleton.elim σ 1
    subst h1
    intro A
    show d A = ((1 : Equiv.Perm (Fin 0)).sign : ℤ) * d A
    rw [Equiv.Perm.sign_one]
    simp
  | succ k =>
    have hgen : Submonoid.closure (Set.range fun i : Fin k ↦ Equiv.swap i.castSucc i.succ)
        = ⊤ := Equiv.Perm.mclosure_swap_castSucc_succ k
    have hmem : σ ∈ Submonoid.closure (Set.range fun i : Fin k ↦ Equiv.swap i.castSucc i.succ) := by
      rw [hgen]; exact Submonoid.mem_top σ
    revert σ
    intro σ hmem
    induction hmem using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro A
      have hi : ((i.castSucc : Fin (k + 1)) : ℕ) + 1 < k + 1 := by
        have hi' : ((i.castSucc : Fin (k + 1)) : ℕ) = (i : ℕ) := rfl
        have := i.isLt
        omega
      have hne : i.castSucc ≠ (i.succ : Fin (k + 1)) := by
        intro h
        have h2 := congrArg Fin.val h
        rw [show ((i.castSucc : Fin (k+1)) : ℕ) = (i : ℕ) from rfl] at h2
        simp only [Fin.val_succ] at h2
        omega
      have hval : (⟨(i.castSucc : ℕ) + 1, hi⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
      have hII' := hII A i.castSucc hi
      have e : swapCols A i.castSucc ⟨(i.castSucc : ℕ) + 1, hi⟩
          = A.submatrix id (Equiv.swap i.castSucc i.succ) := by
        rw [swapCols, hval]
      rw [e] at hII'
      rw [hII', Equiv.Perm.sign_swap hne]
      norm_num
    | one =>
      intro A
      show d A = ((1 : Equiv.Perm (Fin (k+1))).sign : ℤ) * d A
      rw [Equiv.Perm.sign_one]
      simp
    | @mul x y hx hy ihx ihy =>
      intro A
      have e : A.submatrix id (x * y) = (A.submatrix id x).submatrix id y := rfl
      rw [e, ihy, ihx, Equiv.Perm.sign_mul]
      push_cast
      ring

private lemma Multilinear_smul {n : ℕ} {f : Matrix (Fin n) (Fin n) ℤ → ℤ}
    (h : Multilinear f) (j : Fin n) (a : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) (s : ℤ) :
    f (a.updateCol j (fun i => s * x i)) = s * f (a.updateCol j x) := by
  have h' := h j a x 0 s 0
  simpa using h'

private lemma Multilinear_sum {n : ℕ} {f : Matrix (Fin n) (Fin n) ℤ → ℤ}
    (h : Multilinear f) (j : Fin n) (a : Matrix (Fin n) (Fin n) ℤ) {ι : Type*}
    (t : Finset ι) (u : ι → Fin n → ℤ) :
    f (a.updateCol j (∑ b ∈ t, u b)) = ∑ b ∈ t, f (a.updateCol j (u b)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 := Multilinear_smul h j a (0 : Fin n → ℤ) 0
    simpa using h0
  | insert b t hb ih =>
    have e : (∑ x ∈ insert b t, u x) = (u b + ∑ b ∈ t, u b) := Finset.sum_insert hb
    rw [e, Finset.sum_insert hb]
    rw [show (u b + ∑ b ∈ t, u b) = (fun i => u b i + (∑ b ∈ t, u b) i) from rfl]
    rw [Multilinear_add h j a (u b) (∑ b ∈ t, u b), ih]

private lemma col_eq_sum_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    (fun i => A i j) = ∑ b : Fin n, (fun i => A b j * (if i = b then (1:ℤ) else 0)) := by
  funext i
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hi
    simp at hi

private lemma expand_col {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hml : Multilinear f)
    (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    f A = ∑ b : Fin n, A b j * f (A.updateCol j (fun i => if i = b then (1:ℤ) else 0)) := by
  have h := col_eq_sum_single A j
  conv_lhs => rw [show A = A.updateCol j (fun i => A i j) from (updateCol_eq_self A j).symm]
  rw [h, Multilinear_sum hml j A Finset.univ
    (fun b => fun i => A b j * (if i = b then (1:ℤ) else 0))]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact Multilinear_smul hml j A (fun i => if i = b then (1:ℤ) else 0) (A b j)

private lemma fun_eq_updateCol {n : ℕ} (v : Fin n → Fin n → ℤ) (k : Fin n) (u : Fin n → ℤ) :
    (fun i j => Function.update v k u j i) = (Matrix.of fun i j => v j i).updateCol k u := by
  funext i j
  rw [Matrix.updateCol_apply]
  by_cases h : j = k <;> simp [h]

private def altOf {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hml : Multilinear f) (halt : Alternating f) :
    (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] ℤ where
  toFun v := f (fun i j => v j i)
  map_update_add' := by
    intro inst v k x y
    cases Subsingleton.elim inst (instDecidableEqFin n)
    have h := @hml k (Matrix.of fun i j => v j i) x y 1 1
    simp only [one_mul] at h
    rw [show (fun i => x i + y i) = (x + y) from rfl] at h
    rw [← fun_eq_updateCol] at h
    rw [← fun_eq_updateCol] at h
    rw [← fun_eq_updateCol] at h
    exact h
  map_update_smul' := by
    intro inst v k c x
    cases Subsingleton.elim inst (instDecidableEqFin n)
    have h := @hml k (Matrix.of fun i j => v j i) x 0 c 0
    simp only [Pi.zero_apply, mul_zero, add_zero, smul_eq_mul] at h
    rw [show (fun i => c * x i) = (c • x : Fin n → ℤ) from rfl] at h
    rw [← fun_eq_updateCol] at h
    rw [← fun_eq_updateCol] at h
    simp only [zero_mul, add_zero] at h
    exact h
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    exact halt (fun i j => v j i) i j hne (fun t => congrFun hij t)

private lemma det_basisFun_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (Pi.basisFun ℤ (Fin n)).det (fun j => fun i => A i j) = detRec n A := by
  rw [Basis.det_apply, det_eq_mathlib]
  congr 1
private lemma detRec_swap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (hpq : p ≠ q) :
    detRec n (swapCols A p q) = - detRec n A := by
  rw [det_eq_mathlib, det_eq_mathlib]
  rw [show swapCols A p q = A.submatrix id (Equiv.swap p q) from rfl, det_permute']
  rw [Equiv.Perm.sign_swap hpq]
  simp

private lemma detRec_swapNeg {n : ℕ} : SwapNeg (detRec n) := by
  intro A p q hpq
  exact detRec_swap A p q (ne_of_lt hpq)

private lemma swapCols_symm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p q : Fin n) :
    swapCols A p q = swapCols A q p := by
  rw [swapCols, swapCols, Equiv.swap_comm]

private lemma detRec_zero_of_col_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {p q : Fin n}
    (hpq : p ≠ q) (heq : ∀ i, A i p = A i q) : detRec n A = 0 := by
  have e : swapCols A p q = A := by
    ext i t
    simp only [swapCols, submatrix_apply, id_eq]
    by_cases h : t = p
    · subst h
      rw [Equiv.swap_apply_left, heq]
    · by_cases h2 : t = q
      · subst h2
        rw [Equiv.swap_apply_right, heq]
      · rw [Equiv.swap_apply_of_ne_of_ne h h2]
  rcases lt_or_gt_of_ne hpq with h | h
  · have hlt := detRec_swapNeg A p q h
    rw [e] at hlt
    linarith
  · have hlt := detRec_swapNeg A q p h
    rw [swapCols_symm A q p] at hlt
    rw [e] at hlt
    linarith

private lemma swapCols_update {n : ℕ} (hn : 1 ≤ n) (a : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n) (u : Fin n → ℤ) :
    swapCols (a.updateCol j u) ⟨0, hn⟩ j = (swapCols a ⟨0, hn⟩ j).updateCol ⟨0, hn⟩ u := by
  ext i t
  simp only [swapCols, submatrix_apply, id_eq, updateCol_apply, Equiv.swap_apply_def]
  by_cases h0 : (t : Fin n) = ⟨0, hn⟩ <;> by_cases h2 : t = j <;> by_cases h3 : j = ⟨0, hn⟩ <;>
    simp_all
  intro h; omega

private lemma multilinear_of_linear_first_swapNeg {n : ℕ} (hn : 1 ≤ n)
    (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hlin : LinearInFirstColumn hn f)
    (hanti : SwapNeg f) : Multilinear f := by
  intro j a x y s t
  by_cases hj : j = ⟨0, hn⟩
  · subst hj
    exact hlin a x y s t
  · have h0j : (⟨0, hn⟩ : Fin n) < j := by
      have hle : (⟨0, hn⟩ : Fin n) ≤ j := by
        show (0 : ℕ) ≤ (j : ℕ)
        omega
      exact lt_of_le_of_ne hle (Ne.symm hj)
    have h := hlin (swapCols a ⟨0, hn⟩ j) x y s t
    have hZ : f (swapCols (a.updateCol j (fun i => s * x i + t * y i)) ⟨0, hn⟩ j)
        = - f (a.updateCol j (fun i => s * x i + t * y i)) := hanti _ ⟨0, hn⟩ j h0j
    have hX : f (swapCols (a.updateCol j x) ⟨0, hn⟩ j) = - f (a.updateCol j x) :=
      hanti _ ⟨0, hn⟩ j h0j
    have hY : f (swapCols (a.updateCol j y) ⟨0, hn⟩ j) = - f (a.updateCol j y) :=
      hanti _ ⟨0, hn⟩ j h0j
    rw [show (swapCols a ⟨0, hn⟩ j).updateCol ⟨0, hn⟩ (fun i => s * x i + t * y i)
        = swapCols (a.updateCol j (fun i => s * x i + t * y i)) ⟨0, hn⟩ j
        from (swapCols_update hn _ _ _).symm] at h
    rw [show (swapCols a ⟨0, hn⟩ j).updateCol ⟨0, hn⟩ x
        = swapCols (a.updateCol j x) ⟨0, hn⟩ j from (swapCols_update hn _ _ _).symm] at h
    rw [show (swapCols a ⟨0, hn⟩ j).updateCol ⟨0, hn⟩ y
        = swapCols (a.updateCol j y) ⟨0, hn⟩ j from (swapCols_update hn _ _ _).symm] at h
    rw [hZ, hX, hY] at h
    linarith

private lemma swapCols_eq_of_col_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {p q : Fin n}
    (heq : ∀ i, A i p = A i q) : swapCols A p q = A := by
  ext i t
  simp only [swapCols, submatrix_apply, id_eq]
  by_cases h : t = p
  · subst h
    rw [Equiv.swap_apply_left, heq]
  · by_cases h2 : t = q
    · subst h2
      rw [Equiv.swap_apply_right, heq]
    · rw [Equiv.swap_apply_of_ne_of_ne h h2]

private lemma alt_of_swapNeg {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hanti : SwapNeg f) :
    Alternating f := by
  intro A p q hpq heq
  have e : swapCols A p q = A := swapCols_eq_of_col_eq A heq
  rcases lt_or_gt_of_ne hpq with h | h
  · have hlt := hanti A p q h
    rw [e] at hlt
    linarith
  · have hlt := hanti A q p h
    rw [show swapCols A q p = swapCols A p q from by
      rw [swapCols, swapCols, Equiv.swap_comm]] at hlt
    rw [e] at hlt
    linarith

/-! ## The numbered results -/

/-- 1. Theorem: expansion about any row `i`,
`det A = Σ_j (-1)^{i+j} [A]_{i,j} det A(i|j)`. -/
theorem detRec_eq_sum_expansion_about_any_row (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) :
    detRec n A = ∑ j : Fin n, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) * A i j *
      detRec (n - 1) (minor A i j) := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    rw [det_eq_mathlib, det_succ_row A i]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (A.submatrix i.succAbove j.succAbove).det
        = detRec (k + 1 - 1) (minor A i j) := by
      exact (det_eq_mathlib k (minor A i j)).symm
    rw [h]

/-- The `0`-th entry of the increasing enumeration of a two-element set is its smaller element. -/
private lemma pair_emb_zero {n : ℕ} (i k : Fin n) (hik : i < k)
    (h : ({i, k} : Finset (Fin n)).card = 2) :
    ({i, k} : Finset (Fin n)).orderEmbOfFin h ⟨0, by omega⟩ = i := by
  rw [Finset.orderEmbOfFin_zero (hz := by norm_num)]
  exact le_antisymm (Finset.min'_le _ _ (by simp))
    (Finset.le_min' _ _ _ (fun y hy => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact le_rfl
      · exact le_of_lt hik))

/-- The `1`-st entry of the increasing enumeration of a two-element set is its larger element. -/
private lemma pair_emb_one {n : ℕ} (i k : Fin n) (hik : i < k)
    (h : ({i, k} : Finset (Fin n)).card = 2) :
    ({i, k} : Finset (Fin n)).orderEmbOfFin h ⟨1, by omega⟩ = k := by
  rw [Finset.orderEmbOfFin_last (hz := by norm_num)]
  exact le_antisymm (Finset.max'_le _ _ _ (fun y hy => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact le_of_lt hik
      · exact le_rfl))
    (Finset.le_max' _ _ (by simp))

/-- A finset of cardinality two is the pair of its two enumerated elements. -/
private lemma eq_pair_of_card_two {α : Type*} [LinearOrder α] [DecidableEq α]
    (s : Finset α) (h : s.card = 2) :
    s = {s.orderEmbOfFin h ⟨0, by omega⟩, s.orderEmbOfFin h ⟨1, by omega⟩} := by
  classical
  have hne : s.orderEmbOfFin h ⟨0, by omega⟩ ≠ s.orderEmbOfFin h ⟨1, by omega⟩ := by
    intro he
    have h' := (s.orderEmbOfFin h).injective he
    simp at h'
  have hsub : {s.orderEmbOfFin h ⟨0, by omega⟩, s.orderEmbOfFin h ⟨1, by omega⟩} ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.orderEmbOfFin_mem s h _
  have hcard : ({s.orderEmbOfFin h ⟨0, by omega⟩, s.orderEmbOfFin h ⟨1, by omega⟩} : Finset α).card
      = s.card := by
    rw [Finset.card_pair hne, h]
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm

private lemma submatrixSel_congr {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {I I' : Finset (Fin m)} (hII' : I = I') {J J' : Finset (Fin n)} (hJJ' : J = J')
    (hI : I.card = r) (hI' : I'.card = r) (hJ : J.card = r) (hJ' : J'.card = r) :
    submatrixSel r r A (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)
      = submatrixSel r r A (I'.orderEmbOfFin hI') (J'.orderEmbOfFin hJ') := by
  subst hII'
  subst hJJ'
  rfl

private lemma minorOn_congr {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {I I' : Finset (Fin m)} (hII' : I = I') {J J' : Finset (Fin n)} (hJJ' : J = J')
    (hI : I.card = r) (hI' : I'.card = r) (hJ : J.card = r) (hJ' : J'.card = r) :
    minorOn A I J r hI hJ = minorOn A I' J' r hI' hJ' := by
  subst hII'
  subst hJJ'
  rfl

private lemma submatrixDel_submatrix_eq_minorOn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (I J : Finset (Fin n)) (hI : I.card = 2) (hJ : J.card = 2) :
    (submatrixDel A I J).submatrix (finCongr (by rw [hI])) (finCongr (by rw [hJ]))
      = minorOn A I J 2 hI hJ := by
  rw [show minorOn A I J 2 hI hJ
      = A.submatrix
          (fun x => (Finset.univ \ I).orderEmbOfFin
            (by rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI]) x)
          (fun y => (Finset.univ \ J).orderEmbOfFin
            (by rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hJ]) y) from rfl]
  rw [submatrixDel, Matrix.submatrix_submatrix]
  have hIc : Iᶜ = Finset.univ \ I := Finset.compl_eq_univ_sdiff I
  have hJc : Jᶜ = Finset.univ \ J := Finset.compl_eq_univ_sdiff J
  simp only [hIc, hJc]
  congr 1

open Classical in
private lemma pair_lt {n : ℕ} (s : Finset (Fin n)) (h : s.card = 2) :
    s.orderEmbOfFin h 0 < s.orderEmbOfFin h 1 :=
  (s.orderEmbOfFin h).strictMono (by norm_num)

/-- 2. Theorem: expansion about the first two columns,
`det A = Σ_{1≤i<k≤n} det [[A]_{i,1} [A]_{i,2}; [A]_{k,1} [A]_{k,2}] (-1)^{i+k+1+2} det A(i,k|1,2)`. -/
theorem detRec_eq_sum_twoByTwo_expansion (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    detRec n A = ∑ p : {p : Fin n × Fin n // p.1 < p.2},
      detRec 2 (block2 (A p.1.1 (idx1 hn)) (A p.1.1 (idx2 hn))
        (A p.1.2 (idx1 hn)) (A p.1.2 (idx2 hn))) *
      (-1 : ℤ) ^ ((p.1.1 : ℕ) + (p.1.2 : ℕ) + 1) *
      detRec (n - 2) (minorOn A {p.1.1, p.1.2} {idx1 hn, idx2 hn} 2
        (Finset.card_pair (ne_of_lt p.2)) (Finset.card_pair (idx1_ne_idx2 hn))) := by
  classical
  have hJcard : ({idx1 hn, idx2 hn} : Finset (Fin n)).card = 2 :=
    Finset.card_pair (idx1_ne_idx2 hn)
  have hsum2 : ({idx1 hn, idx2 hn} : Finset (Fin n)).sum (fun i => (i : ℕ)) = 1 := by
    rw [Finset.sum_pair (idx1_ne_idx2 hn)]
    simp [idx1, idx2]
  have hmain : detRec n A = ∑ I : {I : Finset (Fin n) // I.card = 2},
      detRec 2 (submatrixSel 2 2 A (I.1.orderEmbOfFin I.2)
        (({idx1 hn, idx2 hn} : Finset (Fin n)).orderEmbOfFin hJcard)) *
        (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + 1) *
        detRec (n - 2) ((submatrixDel A I.1 ({idx1 hn, idx2 hn} : Finset (Fin n))).submatrix
          (finCongr (by rw [I.2])) (finCongr (by rw [hJcard]))) := by
    have h := Det.laplace n (by omega) 2 (by norm_num) hn A ({idx1 hn, idx2 hn} : Finset (Fin n)) hJcard
    rw [hsum2] at h
    exact h
  let e : {I : Finset (Fin n) // I.card = 2} ≃ {p : Fin n × Fin n // p.1 < p.2} :=
    { toFun := fun I =>
        ⟨(I.1.orderEmbOfFin I.2 0, I.1.orderEmbOfFin I.2 1),
          (I.1.orderEmbOfFin I.2).strictMono (by norm_num)⟩
      invFun := fun p => ⟨{p.1.1, p.1.2}, Finset.card_pair (ne_of_lt p.2)⟩
      left_inv := fun I => Subtype.ext (eq_pair_of_card_two I.1 I.2).symm
      right_inv := fun p => by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact pair_emb_zero p.1.1 p.1.2 p.2 _
        · exact pair_emb_one p.1.1 p.1.2 p.2 _ }
  rw [hmain]
  refine Fintype.sum_equiv e _ _ (fun I => ?_)
  have hpair : I.1 = {I.1.orderEmbOfFin I.2 0, I.1.orderEmbOfFin I.2 1} :=
    eq_pair_of_card_two I.1 I.2
  have hneI : I.1.orderEmbOfFin I.2 0 ≠ I.1.orderEmbOfFin I.2 1 :=
    ne_of_lt (pair_lt I.1 I.2)
  have hik : ({I.1.orderEmbOfFin I.2 0, I.1.orderEmbOfFin I.2 1} : Finset (Fin n)).card = 2 :=
    Finset.card_pair hneI
  have hsumI : I.1.sum (fun i => (i : ℕ))
      = (I.1.orderEmbOfFin I.2 0 : ℕ) + (I.1.orderEmbOfFin I.2 1 : ℕ) := by
    conv_lhs => rw [hpair]
    rw [Finset.sum_pair hneI]
  have hsel : submatrixSel 2 2 A (I.1.orderEmbOfFin I.2)
      (({idx1 hn, idx2 hn} : Finset (Fin n)).orderEmbOfFin hJcard)
      = submatrixSel 2 2 A (⇑(({I.1.orderEmbOfFin I.2 0, I.1.orderEmbOfFin I.2 1} : Finset (Fin n)).orderEmbOfFin hik))
        (⇑(({idx1 hn, idx2 hn} : Finset (Fin n)).orderEmbOfFin hJcard)) :=
    submatrixSel_congr A hpair rfl I.2 hik hJcard hJcard
  have hblk : detRec 2 (submatrixSel 2 2 A (⇑(({I.1.orderEmbOfFin I.2 0, I.1.orderEmbOfFin I.2 1} : Finset (Fin n)).orderEmbOfFin hik))
        (⇑(({idx1 hn, idx2 hn} : Finset (Fin n)).orderEmbOfFin hJcard)))
      = detRec 2 (block2 (A (I.1.orderEmbOfFin I.2 0) (idx1 hn)) (A (I.1.orderEmbOfFin I.2 0) (idx2 hn))
          (A (I.1.orderEmbOfFin I.2 1) (idx1 hn)) (A (I.1.orderEmbOfFin I.2 1) (idx2 hn))) := by
    have e0 : ({I.1.orderEmbOfFin I.2 0, I.1.orderEmbOfFin I.2 1} : Finset (Fin n)).orderEmbOfFin hik 0
        = I.1.orderEmbOfFin I.2 0 := pair_emb_zero _ _ (pair_lt I.1 I.2) hik
    have e1 : ({I.1.orderEmbOfFin I.2 0, I.1.orderEmbOfFin I.2 1} : Finset (Fin n)).orderEmbOfFin hik 1
        = I.1.orderEmbOfFin I.2 1 := pair_emb_one _ _ (pair_lt I.1 I.2) hik
    have f0 : ({idx1 hn, idx2 hn} : Finset (Fin n)).orderEmbOfFin hJcard 0 = idx1 hn :=
      pair_emb_zero _ _ (by simp [idx1, idx2]) hJcard
    have f1 : ({idx1 hn, idx2 hn} : Finset (Fin n)).orderEmbOfFin hJcard 1 = idx2 hn :=
      pair_emb_one _ _ (by simp [idx1, idx2]) hJcard
    rw [detRec_two, detRec_two]
    simp only [submatrixSel, block2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one]
    rw [e0, e1, f0, f1]
  have hmin : (submatrixDel A I.1 ({idx1 hn, idx2 hn} : Finset (Fin n))).submatrix
        (finCongr (by rw [I.2])) (finCongr (by rw [hJcard]))
      = minorOn A {I.1.orderEmbOfFin I.2 0, I.1.orderEmbOfFin I.2 1} {idx1 hn, idx2 hn} 2 hik
          (Finset.card_pair (idx1_ne_idx2 hn)) := by
    rw [submatrixDel_submatrix_eq_minorOn A I.1 ({idx1 hn, idx2 hn}) I.2 hJcard]
    exact minorOn_congr A hpair rfl I.2 hik hJcard (Finset.card_pair (idx1_ne_idx2 hn))
  show detRec 2 (submatrixSel 2 2 A (I.1.orderEmbOfFin I.2)
        (({idx1 hn, idx2 hn} : Finset (Fin n)).orderEmbOfFin hJcard)) *
        (-1 : ℤ) ^ (I.1.sum (fun i => (i : ℕ)) + 1) *
        detRec (n - 2) ((submatrixDel A I.1 ({idx1 hn, idx2 hn} : Finset (Fin n))).submatrix
          (finCongr (by rw [I.2])) (finCongr (by rw [hJcard])))
      = detRec 2 (block2 (A (I.1.orderEmbOfFin I.2 0) (idx1 hn)) (A (I.1.orderEmbOfFin I.2 0) (idx2 hn))
          (A (I.1.orderEmbOfFin I.2 1) (idx1 hn)) (A (I.1.orderEmbOfFin I.2 1) (idx2 hn))) *
        (-1 : ℤ) ^ ((I.1.orderEmbOfFin I.2 0 : ℕ) + (I.1.orderEmbOfFin I.2 1 : ℕ) + 1) *
        detRec (n - 2) (minorOn A {I.1.orderEmbOfFin I.2 0, I.1.orderEmbOfFin I.2 1} {idx1 hn, idx2 hn} 2 hik
          (Finset.card_pair (idx1_ne_idx2 hn)))
  rw [hsel, hblk, hsumI, hmin]

/-- 3. Theorem: if matrices with two equal adjacent columns have value zero (I),
then swapping adjacent columns changes the sign (II), by multilinearity. -/
theorem adjacentSwap_neg_of_adjacentEqualZero {n : ℕ} (d : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hml : Multilinear d) (hI : AdjacentEqualZero d) : AdjacentSwapNeg d := by
  intro A j hj
  set j' : Fin n := ⟨(j : ℕ) + 1, hj⟩ with hj'def
  have hjj' : j ≠ j' := by intro h; have := congrArg Fin.val h; simp [hj'def] at this
  -- P u v = d ((A.updateCol j' v).updateCol j u)
  set P : (Fin n → ℤ) → (Fin n → ℤ) → ℤ := fun u v => d ((A.updateCol j' v).updateCol j u)
  have h1 : ∀ u v w, P (u + v) w = P u w + P v w := by
    intro u v w
    exact Multilinear_add hml j (A.updateCol j' w) u v
  have h2 : ∀ u v w, P u (v + w) = P u v + P u w := by
    intro u v w
    have h := Multilinear_add hml j' (A.updateCol j u) v w
    calc P u (v + w)
        = d ((A.updateCol j u).updateCol j' (fun i => v i + w i)) := by
          show d ((A.updateCol j' (fun i => v i + w i)).updateCol j u) = _
          rw [updateCol_comm A hjj']
      _ = d ((A.updateCol j u).updateCol j' v) + d ((A.updateCol j u).updateCol j' w) := h
      _ = P u v + P u w := by
          show _ = d ((A.updateCol j' v).updateCol j u) + d ((A.updateCol j' w).updateCol j u)
          rw [updateCol_comm A hjj', updateCol_comm A hjj']
  have h0 : ∀ u, P u u = 0 := by
    intro u
    show d ((A.updateCol j' u).updateCol j u) = 0
    rw [← updateCol_comm A hjj' u u]
    apply hI _ j hj
    intro i
    rw [updateCol_self, updateCol_ne hjj', updateCol_self]
  have key := antisym_bilinear P h1 h2 h0 (fun i => A i j) (fun i => A i j')
  have hxy : P (fun i => A i j) (fun i => A i j') = d A := by
    show d ((A.updateCol j' (fun i => A i j')).updateCol j (fun i => A i j)) = d A
    rw [double_update_cancel A hjj']
  have hyx : P (fun i => A i j') (fun i => A i j) = d (swapCols A j j') := by
    show d ((A.updateCol j' (fun i => A i j)).updateCol j (fun i => A i j')) = _
    rw [swapCols_eq A hjj']
    rw [updateCol_comm A hjj']
  rw [hxy, hyx] at key
  linarith

/-- 4. Theorem: if swapping adjacent columns changes the sign (II),
then swapping any two columns changes the sign (III). -/
theorem swap_neg_of_adjacentSwap_neg {n : ℕ} (d : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hII : AdjacentSwapNeg d) : SwapNeg d := by
  intro A p q hpq
  have hpqne : p ≠ q := ne_of_lt hpq
  have h := perm_action n d hII (Equiv.swap p q) A
  have e : swapCols A p q = A.submatrix id (Equiv.swap p q) := rfl
  rw [e, h, Equiv.Perm.sign_swap hpqne]
  norm_num

/-- 5. Theorem: a multilinear alternating `f` satisfies `f A = f(I) det A`;
if `f(I) = 1` then `f = det`. -/
theorem eq_smul_det_of_multilinear_alternating {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hml : Multilinear f) (halt : Alternating f) :
    (∀ A, f A = f 1 * detRec n A) ∧ (f 1 = 1 → f = detRec n) := by
  have hmain : ∀ A, f A = f 1 * detRec n A := by
    intro A
    set F := altOf f hml halt
    have h := AlternatingMap.eq_smul_basis_det F (e := Pi.basisFun ℤ (Fin n))
    have hv := congrFun (congrArg DFunLike.coe h) (fun j => fun i => A i j)
    simp only [AlternatingMap.smul_apply, Pi.basisFun_apply] at hv
    have hF : F (fun j => fun i => A i j) = f A := by
      show f (fun i j => (fun j i => A i j) j i) = f A
      rfl
    have hFe : F (Pi.basisFun ℤ (Fin n)) = f 1 := by
      show f (fun i j => (Pi.basisFun ℤ (Fin n)) j i) = f 1
      congr 1
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
    rw [hF, hFe, det_basisFun_matrix] at hv
    exact hv
  refine ⟨hmain, fun h1 => ?_⟩
  funext A
  rw [hmain A, h1, one_mul]

/-- 6. Theorem: if `f` is linear in the first column and antisymmetric,
then `f A = f(I) det A`; if `f(I) = 1` then `f = det`. -/
theorem eq_smul_det_of_linear_firstColumn_antisymmetric {n : ℕ} (hn : 1 ≤ n)
    (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hlin : LinearInFirstColumn hn f)
    (hanti : SwapNeg f) :
    (∀ A, f A = f 1 * detRec n A) ∧ (f 1 = 1 → f = detRec n) := by
  have hml := multilinear_of_linear_first_swapNeg hn f hlin hanti
  have halt := alt_of_swapNeg f hanti
  have hmain : ∀ A, f A = f 1 * detRec n A := by
    intro A
    set F := altOf f hml halt
    have h := AlternatingMap.eq_smul_basis_det F (e := Pi.basisFun ℤ (Fin n))
    have hv := congrFun (congrArg DFunLike.coe h) (fun j => fun i => A i j)
    simp only [AlternatingMap.smul_apply, Pi.basisFun_apply] at hv
    have hF : F (fun j => fun i => A i j) = f A := by
      show f (fun i j => (fun j i => A i j) j i) = f A
      rfl
    have hFe : F (Pi.basisFun ℤ (Fin n)) = f 1 := by
      show f (fun i j => (Pi.basisFun ℤ (Fin n)) j i) = f 1
      congr 1
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
    rw [hF, hFe, det_basisFun_matrix] at hv
    exact hv
  refine ⟨hmain, fun h1 => ?_⟩
  funext A
  rw [hmain A, h1, one_mul]

/-- 7. Definition (倍加 / column addition): replacing column `q` by column
`q` plus `s` times column `p` (`p ≠ q`). -/
def columnAdd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (p q : Fin n) (s : ℤ) :
    Matrix (Fin m) (Fin n) ℤ :=
  A.updateCol q fun i => A i q + s * A i p

/-- 8. Theorem: a multilinear alternating `f` is invariant under column additions. -/
theorem columnAdd_invariant_of_multilinear_alternating {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hml : Multilinear f) (halt : Alternating f) :
    ColumnAddInvariant f := by
  intro A p q s hpq
  have h := hml q A (fun i => A i q) (fun i => A i p) 1 s
  have hA : A.updateCol q (fun i => A i q) = A := updateCol_eq_self A q
  have hz : f (A.updateCol q (fun i => A i p)) = 0 := by
    apply halt _ p q hpq
    intro i
    rw [updateCol_self, updateCol_ne]
    exact hpq
  rw [hA, hz] at h
  have h' : f (A.updateCol q (fun i => 1 * A i q + s * A i p)) = f A := by
    rw [h]
    ring
  have e : (fun i => 1 * A i q + s * A i p) = (fun i => A i q + s * A i p) := by
    funext i; ring
  rwa [e] at h'


/- Rational-coefficient helper: if a nonzero `A` has a nonzero `r × r` minor `A_r` but no nonzero
`(r+1)`-minor, then every row of `A` is a linear combination of the `r` chosen rows.

The coefficients are taken over `ℚ`, since over `ℤ` the statement fails:
for `A = [[2,2],[1,1]]`, `r = 1`, `I = J = {0}` the `1 × 1` minor is `2` and every
`2 × 2` minor vanishes, but the second row is not an integer multiple of the first. -/
private lemma row_linear_combination_of_maximal_minor_rat {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hI : I.card = r) (hJ : J.card = r)
    (hAr : detRec r (submatrixOn A I J r hI hJ) ≠ 0)
    (hmax : ∀ (I' : Finset (Fin m)) (J' : Finset (Fin n))
      (hI' : I'.card = r + 1) (hJ' : J'.card = r + 1),
      detRec (r + 1) (submatrixOn A I' J' (r + 1) hI' hJ') = 0)
    (p : Fin m) :
    ∃ d : Fin r → ℚ, ∀ t : Fin n, (A p t : ℚ) = ∑ s : Fin r, d s * (A (I.orderEmbOfFin hI s) t : ℚ) := by
  classical
  set Aq := A.map (Int.cast : ℤ → ℚ) with hAq
  have hminor : ∀ (rows' : Fin (r + 1) → Fin m) (cols' : Fin (r + 1) → Fin n),
      Function.Injective rows' → Function.Injective cols' → (Aq.submatrix rows' cols').det = 0 := by
    intro rows' cols' hri hci
    have hI' : (Finset.image rows' Finset.univ).card = r + 1 := by
      rw [Finset.card_image_of_injective _ hri, Finset.card_univ, Fintype.card_fin]
    have hJ' : (Finset.image cols' Finset.univ).card = r + 1 := by
      rw [Finset.card_image_of_injective _ hci, Finset.card_univ, Fintype.card_fin]
    have hz : (Aq.submatrix
        (fun i => (Finset.image rows' Finset.univ).orderEmbOfFin hI' i)
        (fun j => (Finset.image cols' Finset.univ).orderEmbOfFin hJ' j)).det = 0 := by
      have hmap : (Aq.submatrix
          (fun i => (Finset.image rows' Finset.univ).orderEmbOfFin hI' i)
          (fun j => (Finset.image cols' Finset.univ).orderEmbOfFin hJ' j))
          = (submatrixOn A (Finset.image rows' Finset.univ) (Finset.image cols' Finset.univ)
              (r + 1) hI' hJ').map (Int.cast : ℤ → ℚ) := by
        rw [hAq]
        rfl
      rw [hmap]
      have hz0 : (submatrixOn A (Finset.image rows' Finset.univ) (Finset.image cols' Finset.univ)
          (r + 1) hI' hJ').det = 0 := by
        rw [← det_eq_mathlib]
        exact hmax _ _ hI' hJ'
      have h := RingHom.map_det (Int.castRingHom ℚ)
        (submatrixOn A (Finset.image rows' Finset.univ) (Finset.image cols' Finset.univ) (r + 1) hI' hJ')
      rw [hz0] at h
      simpa using h.symm
    have habs := abs_det_submatrix_eq_orderEmb Aq rows' cols' hri hci hI' hJ'
    rw [hz, abs_zero] at habs
    exact abs_eq_zero.mp habs
  have hdet : (Aq.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det ≠ 0 := by
    have heq : (Aq.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ))
        = (submatrixOn A I J r hI hJ).map (Int.cast : ℤ → ℚ) := by
      rw [hAq]
      rfl
    rw [heq]
    intro hc
    apply hAr
    have hz : (submatrixOn A I J r hI hJ).det ≠ 0 := by
      rw [← det_eq_mathlib]
      exact hAr
    have h := RingHom.map_det (Int.castRingHom ℚ) (submatrixOn A I J r hI hJ)
    have h' : ((Int.castRingHom ℚ) (submatrixOn A I J r hI hJ).det) = 0 := by
      rw [h]
      exact hc
    rw [Int.coe_castRingHom] at h'
    exact absurd (Int.cast_eq_zero.mp h') hz
  obtain ⟨d, hd⟩ := row_mem_span_of_forall_minor_eq_zero Aq hminor
    (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) (I.orderEmbOfFin hI).injective
    (J.orderEmbOfFin hJ).injective hdet p
  exact ⟨d, fun t => by
    have := hd t
    simpa [hAq, Matrix.map_apply, Matrix.row] using this⟩

/-- 10. Theorem: if a nonzero `A` has a nonzero `r × r` minor `A_r` but no nonzero
`(r+1)`-minor, then every row of `A` is a linear combination of the `r` chosen rows.

The coefficients are taken over `ℚ`, since over `ℤ` the statement fails:
for `A = [[2,2],[1,1]]`, `r = 1`, `I = J = {0}` the `1 × 1` minor is `2` and every
`2 × 2` minor vanishes, but the second row is not an integer multiple of the first. -/
theorem row_linear_combination_of_maximal_minor {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : A ≠ 0)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hI : I.card = r) (hJ : J.card = r)
    (hAr : detRec r (submatrixOn A I J r hI hJ) ≠ 0)
    (hmax : ∀ (I' : Finset (Fin m)) (J' : Finset (Fin n))
      (hI' : I'.card = r + 1) (hJ' : J'.card = r + 1),
      detRec (r + 1) (submatrixOn A I' J' (r + 1) hI' hJ') = 0)
    (p : Fin m) :
    ∃ d : Fin r → ℚ, ∀ t : Fin n, (A p t : ℚ) = ∑ s : Fin r, d s * (A (I.orderEmbOfFin hI s) t : ℚ) :=
  row_linear_combination_of_maximal_minor_rat A I J hI hJ hAr hmax p


/-- 11. Theorem: under the same hypothesis, every column of `A` is a linear
combination of the `r` chosen columns.

As for 10, the coefficients are taken over `ℚ`: over `ℤ` the statement fails, e.g. for
the transpose of `A = [[2,2],[1,1]]`, namely `A = [[2,1],[2,1]]` with `r = 1`,
`I = J = {0}` the `1 × 1` minor is `2` and every `2 × 2` minor vanishes, but the
second column is not an integer multiple of the first.
-/
theorem column_linear_combination_of_maximal_minor {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : A ≠ 0)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hI : I.card = r) (hJ : J.card = r)
    (hAr : detRec r (submatrixOn A I J r hI hJ) ≠ 0)
    (hmax : ∀ (I' : Finset (Fin m)) (J' : Finset (Fin n))
      (hI' : I'.card = r + 1) (hJ' : J'.card = r + 1),
      detRec (r + 1) (submatrixOn A I' J' (r + 1) hI' hJ') = 0)
    (q : Fin n) :
    ∃ d : Fin r → ℚ, ∀ t : Fin m, (A t q : ℚ) = ∑ s : Fin r, d s * (A t (J.orderEmbOfFin hJ s) : ℚ) := by
  have hArT : detRec r (submatrixOn Aᵀ J I r hJ hI) ≠ 0 := by
    have hAr' : (submatrixOn A I J r hI hJ).det ≠ 0 := by
      rw [← det_eq_mathlib]
      exact hAr
    rw [det_eq_mathlib]
    rw [show submatrixOn Aᵀ J I r hJ hI = (submatrixOn A I J r hI hJ)ᵀ from rfl,
      Matrix.det_transpose]
    exact hAr'
  have hmaxT : ∀ (J' : Finset (Fin n)) (I' : Finset (Fin m))
      (hJ' : J'.card = r + 1) (hI' : I'.card = r + 1),
      detRec (r + 1) (submatrixOn Aᵀ J' I' (r + 1) hJ' hI') = 0 := by
    intro J' I' hJ' hI'
    have hz : (submatrixOn A I' J' (r + 1) hI' hJ').det = 0 := by
      rw [← det_eq_mathlib]
      exact hmax I' J' hI' hJ'
    rw [det_eq_mathlib]
    rw [show submatrixOn Aᵀ J' I' (r + 1) hJ' hI' = (submatrixOn A I' J' (r + 1) hI' hJ')ᵀ from rfl,
      Matrix.det_transpose]
    exact hz
  obtain ⟨d, hd⟩ := row_linear_combination_of_maximal_minor_rat Aᵀ J I hJ hI hArT hmaxT q
  exact ⟨d, fun t => by
    have := hd t
    simpa [Matrix.transpose_apply] using this⟩

/-- Transitivity of `ColumnAddReachable`: composing two sequences of column additions
gives a sequence of column additions. -/
private lemma ColumnAddReachable_trans {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) ℤ}
    (hAB : ColumnAddReachable A B) (hBC : ColumnAddReachable B C) : ColumnAddReachable A C := by
  induction hBC with
  | refl => exact hAB
  | step _ p q s hpq ih => exact ColumnAddReachable.step ih p q s hpq

private lemma sum_update {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℕ)
    (t0 : α) (ht0 : t0 ∈ s) (h : ∀ t ∈ s, t ≠ t0 → g t = f t) :
    ∑ t ∈ s, g t = ∑ t ∈ s, f t - f t0 + g t0 := by
  have h1 : ∑ t ∈ s, g t = ∑ t ∈ s.erase t0, g t + g t0 := (Finset.sum_erase_add s g ht0).symm
  have h2 : ∑ t ∈ s.erase t0, g t = ∑ t ∈ s.erase t0, f t := by
    apply Finset.sum_congr rfl
    intro t ht
    exact h t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht)
  have h3 : ∑ t ∈ s.erase t0, f t = ∑ t ∈ s, f t - f t0 :=
    Nat.eq_sub_of_add_eq (Finset.sum_erase_add s f ht0)
  rw [h1, h2, h3]

private def Qset {n : ℕ} (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun t : Fin n => k ≤ (t : ℕ))

private lemma mem_Qset {n : ℕ} {k : ℕ} {t : Fin n} : t ∈ Qset k ↔ k ≤ (t : ℕ) := by
  simp [Qset]

private def Rset {n : ℕ} (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun t : Fin n => k < (t : ℕ))

private lemma mem_Rset {n : ℕ} {k : ℕ} {t : Fin n} : t ∈ Rset k ↔ k < (t : ℕ) := by
  simp [Rset]

private def Ordx {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ) : Finset (Fin n) :=
  (Rset (r : ℕ)).filter (fun t => B r t ≠ 0)

private lemma mem_Ordx {m n : ℕ} {r : Fin m} {B : Matrix (Fin m) (Fin n) ℤ} {t : Fin n} :
    t ∈ Ordx r B ↔ (r : ℕ) < (t : ℕ) ∧ B r t ≠ 0 := by
  rw [Ordx, Finset.mem_filter, mem_Rset]

private def Ssum {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  ∑ t ∈ Qset (r : ℕ), (B r t).natAbs

private lemma Ssum_update {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) (hq : (r : ℕ) ≤ (q : ℕ)) :
    Ssum r (B.updateCol q v) = Ssum r B - (B r q).natAbs + (v r).natAbs := by
  classical
  unfold Ssum Qset
  set S : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => (r : ℕ) ≤ (t : ℕ)) with hS
  have hmemq : q ∈ S := by
    rw [hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  have h := sum_update S
    (fun t => (B r t).natAbs)
    (fun t => ((B.updateCol q v) r t).natAbs)
    q hmemq (fun t _ htq => by
      show ((B.updateCol q v) r t).natAbs = (B r t).natAbs
      rw [Matrix.updateCol_apply, if_neg (fun hh => htq hh)])
  rw [h]
  simp only [Matrix.updateCol_self]

private lemma Ssum_le {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ) (t : Fin n)
    (ht : (r : ℕ) ≤ (t : ℕ)) : (B r t).natAbs ≤ Ssum r B := by
  unfold Ssum
  exact Finset.single_le_sum (f := fun t : Fin n => (B r t).natAbs)
    (fun t _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)

private lemma natAbs_emod_lt_of_le {x y : ℤ} (hy : y ≠ 0) (hxy : y.natAbs ≤ x.natAbs)
    (hx : x ≠ 0) : (x % y).natAbs < x.natAbs := by
  have h1 : 0 ≤ x % y := Int.emod_nonneg _ hy
  have h2 : x % y < |y| := Int.emod_lt_abs _ hy
  have h3 : |y| ≤ |x| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast hxy
  have h4 : ((x % y).natAbs : ℤ) = x % y := Int.natAbs_of_nonneg h1
  have h5 : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  have h6 : ((x % y).natAbs : ℤ) < (x.natAbs : ℤ) := by
    rw [h4, h5]
    exact lt_of_lt_of_le h2 h3
  exact_mod_cast h6

private lemma Ssum_update_lt {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p q : Fin n) (v : Fin m → ℤ) (hq : (r : ℕ) ≤ (q : ℕ))
    (hval : v r = B r q % B r p)
    (hy : B r p ≠ 0) (hle : (B r p).natAbs ≤ (B r q).natAbs) (hx : B r q ≠ 0) :
    Ssum r (B.updateCol q v) < Ssum r B := by
  rw [Ssum_update r B q v hq]
  have h1 : (B r q % B r p).natAbs < (B r q).natAbs := natAbs_emod_lt_of_le hy hle hx
  have h2 : (B r q).natAbs ≤ Ssum r B := Ssum_le r B q hq
  rw [hval]
  generalize ((B r q).natAbs) = A at *
  generalize ((B r q % B r p).natAbs) = R at *
  generalize Ssum r B = S at *
  omega

private def Inv {m n : ℕ} (k : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), (i : ℕ) < k → (i : ℕ) < (j : ℕ) → B i j = 0

private lemma Inv_step {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p q : Fin n) (s : ℤ) (hp : (r:ℕ) ≤ (p:ℕ)) (hq : (r:ℕ) ≤ (q:ℕ))
    (h : Inv (r:ℕ) B) : Inv (r:ℕ) (B.updateCol q fun i => B i q + s * B i p) := by
  intro r' j hr hj
  rw [Matrix.updateCol_apply]
  by_cases hjr : j = q
  · rw [if_pos hjr]
    have hrp : (r':ℕ) < (p:ℕ) := by omega
    have hrq : (r':ℕ) < (q:ℕ) := by omega
    have h1 : B r' p = 0 := h r' p hr hrp
    have h2 : B r' q = 0 := h r' q hr hrq
    rw [h1, h2, mul_zero, add_zero]
  · rw [if_neg hjr]
    exact h r' j hr hj

private lemma Ordx_eq_empty {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ) :
    Ordx r B = ∅ ↔ ∀ t : Fin n, (r : ℕ) < (t : ℕ) → B r t = 0 := by
  unfold Ordx
  constructor
  · intro h t ht
    by_contra hne
    have h1 : t ∈ Finset.filter (fun t => B r t ≠ 0) (Rset (r : ℕ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, hne⟩
    rw [h] at h1
    exact absurd h1 (Finset.not_mem_empty _)
  · intro h
    rw [Finset.filter_eq_empty_iff]
    intro t ht hne
    exact hne (h t (Finset.mem_filter.mp ht).2)

private lemma Ordx_update_zero {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) (hq : q ∈ Ordx r B) (h1 : v r = 0) :
    Ordx r (B.updateCol q v) = (Ordx r B).erase q := by
  ext t
  rw [mem_Ordx, Finset.mem_erase, mem_Ordx]
  constructor
  · rintro ⟨ht1, ht2⟩
    have htq : t ≠ q := by
      intro hh
      rw [hh, Matrix.updateCol_self, h1] at ht2
      exact ht2 rfl
    refine ⟨htq, ht1, ?_⟩
    rw [Matrix.updateCol_apply, if_neg htq] at ht2
    exact ht2
  · rintro ⟨htq, ht1, ht2⟩
    refine ⟨ht1, ?_⟩
    rw [Matrix.updateCol_apply, if_neg htq]
    exact ht2

private lemma Ssum_eq_zero_iff {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ) :
    Ssum r B = 0 ↔ ∀ t : Fin n, (r : ℕ) ≤ (t : ℕ) → B r t = 0 := by
  unfold Ssum
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun t _ => Nat.zero_le _)]
  constructor
  · intro h t ht
    exact Int.natAbs_eq_zero.mp (h t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
  · intro h t ht
    rw [Int.natAbs_eq_zero, h t (Finset.mem_filter.mp ht).2]

private lemma Ssum_pos_of_Ordx_nonempty {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : (Ordx r B).Nonempty) : 0 < Ssum r B := by
  obtain ⟨t, ht⟩ := h
  have h1 : (B r t).natAbs ≤ Ssum r B := Ssum_le r B t (le_of_lt (mem_Ordx.mp ht).1)
  have h2 : 0 < (B r t).natAbs := Int.natAbs_pos.mpr (mem_Ordx.mp ht).2
  omega


private def Rsum {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  ∑ t ∈ Rset (r : ℕ), (B r t).natAbs

private lemma Rsum_update_at_le {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) (hq : ¬ ((r : ℕ) < (q : ℕ))) :
    Rsum r (B.updateCol q v) = Rsum r B := by
  classical
  unfold Rsum Rset
  apply Finset.sum_congr rfl
  intro t ht
  have htq : t ≠ q := by
    intro hh
    exact hq (hh ▸ (Finset.mem_filter.mp ht).2)
  show ((B.updateCol q v) r t).natAbs = (B r t).natAbs
  rw [Matrix.updateCol_apply, if_neg (fun hh => htq hh)]

private lemma Prod_lex_left {a b c d : ℕ} (h : a < c) :
    Prod.Lex (· < ·) (· < ·) (a, b) (c, d) :=
  Prod.Lex.left b d h

private lemma Prod_lex_right {a b d : ℕ} (h : b < d) :
    Prod.Lex (· < ·) (· < ·) (a, b) (a, d) :=
  Prod.Lex.right a h

private def GOAL {m n : ℕ} (r : Fin m) (A B : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ColumnAddReachable A B ∧ Inv (r : ℕ) B ∧ (∀ t : Fin n, (r : ℕ) < (t : ℕ) → B r t = 0)

private lemma GOAL_trans {m n : ℕ} (r : Fin m) {A B C : Matrix (Fin m) (Fin n) ℤ}
    (h1 : GOAL r A B) (h2 : GOAL r B C) : GOAL r A C :=
  ⟨ColumnAddReachable_trans h1.1 h2.1, h2.2.1, h2.2.2⟩

private lemma GOAL_refl {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (hinv : Inv (r : ℕ) B) (hrow : ∀ t : Fin n, (r : ℕ) < (t : ℕ) → B r t = 0) :
    GOAL r B B :=
  ⟨ColumnAddReachable.refl B, hinv, hrow⟩

private lemma GOAL_step {m n : ℕ} (r : Fin m) {A B : Matrix (Fin m) (Fin n) ℤ}
    (h : GOAL r A B) (p q : Fin n) (s : ℤ) (hpq : p ≠ q)
    (hpQ : (r : ℕ) < (p : ℕ) ∨ B r p = 0)
    (hqQ : (r : ℕ) < (q : ℕ))
    (hinv : Inv (r : ℕ) (B.updateCol q fun r' => B r' q + s * B r' p)) :
    GOAL r A (B.updateCol q fun r' => B r' q + s * B r' p) := by
  refine ⟨ColumnAddReachable.step h.1 p q s hpq, hinv, fun t ht => ?_⟩
  have hrow : (B.updateCol q fun r' => B r' q + s * B r' p) r t = B r t := by
    rw [Matrix.updateCol_apply]
    by_cases htq : t = q
    · rw [if_pos htq]
      have h1 : B r q = 0 := h.2.2 q (by rw [← htq]; exact ht)
      have h2 : B r p = 0 := by
        rcases hpQ with h3 | h3
        · exact h.2.2 p h3
        · exact h3
      have h3 : B r t = 0 := by rw [htq]; exact h1
      rw [h1, h2, h3]
      ring
    · rw [if_neg htq]
  rw [hrow]
  exact h.2.2 t ht


private lemma Rsum_update {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) (hq : (r : ℕ) < (q : ℕ)) :
    Rsum r (B.updateCol q v) = Rsum r B - (B r q).natAbs + (v r).natAbs := by
  classical
  unfold Rsum Rset
  set S : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => (r : ℕ) < (t : ℕ)) with hS
  have hmemq : q ∈ S := by
    rw [hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  have h := sum_update S
    (fun t => (B r t).natAbs)
    (fun t => ((B.updateCol q v) r t).natAbs)
    q hmemq (fun t _ htq => by
      show ((B.updateCol q v) r t).natAbs = (B r t).natAbs
      rw [Matrix.updateCol_apply, if_neg (fun hh => htq hh)])
  rw [h]
  simp only [Matrix.updateCol_self]

private lemma Rsum_le {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ) (t : Fin n)
    (ht : (r : ℕ) < (t : ℕ)) : (B r t).natAbs ≤ Rsum r B := by
  unfold Rsum
  exact Finset.single_le_sum (f := fun t : Fin n => (B r t).natAbs)
    (fun t _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)

private lemma reduce_val {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) (p q : Fin n) (r : Fin m) :
    B r q + (-(B r q / B r p)) * B r p = B r q % B r p := by
  have h1 := Int.emod_add_ediv (B r q) (B r p)
  rw [mul_comm]
  linarith

private lemma Inv_reduce {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p t : Fin n) (s : ℤ) (hp : (r : ℕ) ≤ (p : ℕ)) (ht : (r : ℕ) ≤ (t : ℕ))
    (hinv : Inv (r : ℕ) B) :
    Inv (r : ℕ) (B.updateCol t (fun i => B i t + s * B i p)) := by
  intro r' j hr hj
  rw [Matrix.updateCol_apply]
  by_cases hjr : j = t
  · rw [if_pos hjr]
    have h1 : B r' t = 0 := hinv r' t hr (by omega)
    have h2 : B r' p = 0 := hinv r' p hr (by omega)
    rw [h1, h2, mul_zero, add_zero]
  · rw [if_neg hjr]
    exact hinv r' j hr hj

private def Nz {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ) : Finset (Fin n) :=
  (Qset (r : ℕ)).filter (fun t => B r t ≠ 0)

private lemma mem_Nz {m n : ℕ} {r : Fin m} {B : Matrix (Fin m) (Fin n) ℤ} {t : Fin n} :
    t ∈ Nz r B ↔ (r : ℕ) ≤ (t : ℕ) ∧ B r t ≠ 0 := by
  rw [Nz, Finset.mem_filter, mem_Qset]

private lemma Nz_eq_empty_iff {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ) :
    Nz r B = ∅ ↔ ∀ t : Fin n, (r : ℕ) ≤ (t : ℕ) → B r t = 0 := by
  rw [Nz]
  constructor
  · intro h
    intro t ht
    by_contra hne
    have h1 : t ∈ Finset.filter (fun t => B r t ≠ 0) (Qset (r : ℕ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, hne⟩
    rw [h] at h1
    exact absurd h1 (Finset.not_mem_empty _)
  · intro h
    rw [Finset.filter_eq_empty_iff]
    intro t ht hne
    exact hne (h t (Finset.mem_filter.mp ht).2)

private lemma row_of_Nz_empty {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : Nz r B = ∅) : ∀ t : Fin n, (r : ℕ) < (t : ℕ) → B r t = 0 :=
  fun t ht => (Nz_eq_empty_iff r B).mp h t (le_of_lt ht)

private lemma nz_update_at {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) (hq : (r : ℕ) ≤ (q : ℕ)) (h1 : v r = 0) :
    Nz r (B.updateCol q v) = (Nz r B).erase q := by
  unfold Nz
  have h2 : (fun t => ((B.updateCol q v) r t) ≠ 0) =
      (fun t => t ≠ q ∧ B r t ≠ 0) := by
    funext t
    rw [Matrix.updateCol_apply]
    by_cases htq : t = q
    · subst htq
      rw [if_pos rfl, h1]
      simp
    · rw [if_neg htq]
      simp [htq]
  ext t
  simp only [h2, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
  tauto

private lemma nz_card_update_at {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) (hq : (r : ℕ) ≤ (q : ℕ)) (h1 : v r = 0)
    (h0 : B r q ≠ 0) :
    (Nz r (B.updateCol q v)).card = (Nz r B).card - 1 := by
  rw [nz_update_at r B q v hq h1]
  rw [Finset.card_erase_of_mem]
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, h0⟩

private lemma nz_singleton_card_one {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : (Nz r B).card = 1) : ∃ p ∈ Nz r B, Nz r B = {p} := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  exact ⟨p, by rw [hp]; exact Finset.mem_singleton_self p, hp⟩

private lemma one_nonzero {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : (Nz r B).card = 1) :
    ∃ p : Fin n, (r : ℕ) ≤ (p : ℕ) ∧ B r p ≠ 0 ∧ ∀ t : Fin n, (r : ℕ) ≤ (t : ℕ) → t ≠ p → B r t = 0 := by
  obtain ⟨p, hpN, hp⟩ := nz_singleton_card_one r B h
  have hp1 := mem_Nz.mp hpN
  refine ⟨p, hp1.1, hp1.2, fun t ht htt => ?_⟩
  by_contra hne
  have h2 : t ∈ Nz r B := mem_Nz.mpr ⟨ht, hne⟩
  rw [hp] at h2
  exact htt (by simpa using h2)

private lemma Nz_card_lt_of_subset {m n : ℕ} (r : Fin m) {B C : Matrix (Fin m) (Fin n) ℤ}
    (h : Nz r C ⊂ Nz r B) : (Nz r C).card < (Nz r B).card :=
  Finset.card_lt_card h

private lemma Nz_ssubset_of_erase {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p : Fin n) (hp : p ∈ Nz r B) :
    (Nz r B).erase p ⊂ Nz r B :=
  Finset.erase_ssubset hp

private lemma Nz_update_at_ssubset {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) (hq : (r : ℕ) ≤ (q : ℕ)) (h1 : v r = 0)
    (h0 : B r q ≠ 0) : Nz r (B.updateCol q v) ⊂ Nz r B := by
  rw [nz_update_at r B q v hq h1]
  exact Nz_ssubset_of_erase r B q (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, h0⟩)

private lemma card_filter_lt_of_subset {α : Type*} [DecidableEq α] {s t : Finset α} {p : α → Prop}
    [DecidablePred p] (h : s ⊆ t) (hp : ∀ x ∈ t, p x → x ∈ s) :
    (t.filter p).card ≤ s.card := by
  have hsub : t.filter p ⊆ s := fun x hx => hp x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  exact Finset.card_le_card hsub

private lemma Nz_card_update_le {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) : (Nz r (B.updateCol q v)).card ≤ (Nz r B).card + 1 := by
  have h1 : Nz r (B.updateCol q v) ⊆ insert q (Nz r B) := by
    intro t ht
    have ht1 := (mem_Nz.mp ht).1
    have ht2 := (mem_Nz.mp ht).2
    rw [Matrix.updateCol_apply] at ht2
    by_cases htq : t = q
    · rw [htq]; exact Finset.mem_insert_self _ _
    · rw [if_neg htq] at ht2
      exact Finset.mem_insert_of_mem (mem_Nz.mpr ⟨ht1, ht2⟩)
  calc (Nz r (B.updateCol q v)).card ≤ (insert q (Nz r B)).card := Finset.card_le_card h1
    _ ≤ (Nz r B).card + 1 := Finset.card_insert_le _ _

private lemma entry_updateCol_other {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) (i : Fin m) (j : Fin n) (hj : j ≠ q) :
    (B.updateCol q v) i j = B i j := by
  rw [Matrix.updateCol_apply, if_neg hj]

private lemma entry_updateCol_self {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) (i : Fin m) :
    (B.updateCol q v) i q = v i := by
  rw [Matrix.updateCol_self]

private lemma Nz_zero_of_row {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : ∀ t : Fin n, (r : ℕ) ≤ (t : ℕ) → B r t = 0) : Nz r B = ∅ := by
  rw [Nz, Finset.filter_eq_empty_iff]
  intro t ht hne
  exact hne (h t (Finset.mem_filter.mp ht).2)

private lemma row_zero_of_Nz_empty {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : Nz r B = ∅) : ∀ t : Fin n, (r : ℕ) < (t : ℕ) → B r t = 0 := by
  intro t ht
  by_contra hne
  have h1 : t ∈ Nz r B := mem_Nz.mpr ⟨le_of_lt ht, hne⟩
  rw [h] at h1
  exact absurd h1 (Finset.not_mem_empty _)

private lemma Nz_card_one_row {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : (Nz r B).card = 1) :
    ∃ p : Fin n, Nz r B = {p} :=
  Finset.card_eq_one.mp h

private lemma Ssum_erase_eq_of_card_one {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p : Fin n) (h : Nz r B = {p}) : Ssum r B = (B r p).natAbs := by
  unfold Ssum
  have hmem : p ∈ Qset (r : ℕ) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (mem_Nz.mp (by rw [h]; exact Finset.mem_singleton_self p)).1⟩
  exact Finset.sum_eq_single_of_mem p hmem (fun t ht htp => by
    have h1 : (r : ℕ) ≤ (t : ℕ) := (Finset.mem_filter.mp ht).2
    have hne : B r t = 0 := by
      by_contra hne
      have h2 : t ∈ Nz r B := mem_Nz.mpr ⟨h1, hne⟩
      rw [h] at h2
      have h3 : t = p := by simpa using h2
      exact htp h3
    rw [hne, Int.natAbs_zero])

private lemma row_zero_of_Nz_singleton {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p : Fin n) (h : Nz r B = {p}) : ∀ t : Fin n, (r : ℕ) < (t : ℕ) → t ≠ p → B r t = 0 := by
  intro t ht htne
  by_contra hne
  have h2 : t ∈ Nz r B := mem_Nz.mpr ⟨le_of_lt ht, hne⟩
  rw [h] at h2
  exact htne (by simpa using h2)


private lemma swap_facts {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) (r : Fin m) (p : Fin n)
    (hrn : (r : ℕ) < n) (hpr : p ≠ ⟨(r : ℕ), hrn⟩)
    (hp : ∀ q : Fin n, (r : ℕ) ≤ (q : ℕ) → q ≠ p → B r q = 0) :
    let rc : Fin n := ⟨(r : ℕ), hrn⟩
    ((B.updateCol rc (fun i => B i rc + B i p)).updateCol p
        (fun i => (B.updateCol rc (fun i => B i rc + B i p)) i p
          - (B.updateCol rc (fun i => B i rc + B i p)) i rc)) r rc = B r p ∧
    ((B.updateCol rc (fun i => B i rc + B i p)).updateCol p
        (fun i => (B.updateCol rc (fun i => B i rc + B i p)) i p
          - (B.updateCol rc (fun i => B i rc + B i p)) i rc)) r p = 0 := by
  intro rc
  have hbrc : B r rc = 0 := hp rc (le_refl _) (Ne.symm hpr)
  constructor
  · simp only [Matrix.updateCol_apply]
    split_ifs with h1 h2 h3 h4 <;> omega
  · simp only [Matrix.updateCol_apply]
    split_ifs with h1 h2 h3 h4 <;> omega

private lemma hzQ_of_Nz_singleton {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p : Fin n) (h : Nz r B = {p}) :
    ∀ q : Fin n, (r : ℕ) ≤ (q : ℕ) → q ≠ p → B r q = 0 := by
  intro q hq hqp
  by_contra hne
  have h2 : q ∈ Nz r B := mem_Nz.mpr ⟨hq, hne⟩
  rw [h] at h2
  exact hqp (by simpa using h2)

private lemma card_one_swap_case {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p : Fin n) (h : Nz r B = {p}) (hp : (r : ℕ) ≤ (p : ℕ)) (hpne : B r p ≠ 0)
    (hrn : (r : ℕ) < n) (hinv : Inv (r : ℕ) B) :
    ∃ C, ColumnAddReachable B C ∧ Inv (r : ℕ) C ∧ ∀ t : Fin n, (r : ℕ) < (t : ℕ) → C r t = 0 := by
  set rc : Fin n := ⟨(r : ℕ), hrn⟩ with hrc
  have hzQ := hzQ_of_Nz_singleton r B p h
  by_cases hpr : p = rc
  · refine ⟨B, ColumnAddReachable.refl B, hinv, fun t ht => ?_⟩
    exact hzQ t (le_of_lt ht) (fun hh => by
      rw [hh, hpr] at ht
      exact Nat.lt_irrefl _ ht)
  · have hrcp : rc ≠ p := Ne.symm hpr
    have hR1 : ColumnAddReachable B (B.updateCol rc (fun i => B i rc + 1 * B i p)) :=
      ColumnAddReachable.step (ColumnAddReachable.refl B) p rc 1 hpr
    have hI1 : Inv (r : ℕ) (B.updateCol rc (fun i => B i rc + 1 * B i p)) :=
      Inv_step r B p rc 1 hp (le_refl _) hinv
    have hR2 : ColumnAddReachable B
        ((B.updateCol rc (fun i => B i rc + 1 * B i p)).updateCol p
          (fun i => (B.updateCol rc (fun i => B i rc + 1 * B i p)) i p
            + (-1) * (B.updateCol rc (fun i => B i rc + 1 * B i p)) i rc)) :=
      ColumnAddReachable.step hR1 rc p (-1) hrcp
    have hI2 : Inv (r : ℕ)
        ((B.updateCol rc (fun i => B i rc + 1 * B i p)).updateCol p
          (fun i => (B.updateCol rc (fun i => B i rc + 1 * B i p)) i p
            + (-1) * (B.updateCol rc (fun i => B i rc + 1 * B i p)) i rc)) :=
      Inv_step r (B.updateCol rc (fun i => B i rc + 1 * B i p)) rc p (-1) (le_refl _) hp hI1
    refine ⟨_, hR2, hI2, fun t ht => ?_⟩
    have htr : t ≠ rc := by
      intro hh
      rw [hh, hrc] at ht
      exact Nat.lt_irrefl _ ht
    by_cases htq : t = p
    · rw [htq]
      have hf := (swap_facts B r p hrn hpr hzQ).2
      beta_reduce at hf
      have heq : ((B.updateCol rc (fun i => B i rc + 1 * B i p)).updateCol p
          (fun i => (B.updateCol rc (fun i => B i rc + 1 * B i p)) i p
            + (-1) * (B.updateCol rc (fun i => B i rc + 1 * B i p)) i rc))
          = ((B.updateCol rc (fun i => B i rc + B i p)).updateCol p
          (fun i => (B.updateCol rc (fun i => B i rc + B i p)) i p
            - (B.updateCol rc (fun i => B i rc + B i p)) i rc)) := by
        congr 2 <;> · funext i; ring
      rw [heq]
      exact hf
    · rw [Matrix.updateCol_apply, if_neg (fun hh => htq hh),
        Matrix.updateCol_apply, if_neg (fun hh => htr hh)]
      exact hzQ t (le_of_lt ht) htq


private lemma Ssum_update_at_le {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p q : Fin n) (s : ℤ) (hq : (r : ℕ) ≤ (q : ℕ))
    (hval : B r q + s * B r p = B r q % B r p)
    (hy : B r p ≠ 0) (hle : (B r p).natAbs ≤ (B r q).natAbs) :
    Ssum r (B.updateCol q (fun i' => B i' q + s * B i' p)) ≤ Ssum r B := by
  rw [Ssum_update r B q _ hq]
  have hval' : ((B r q + s * B r p).natAbs) = (B r q % B r p).natAbs := by rw [hval]
  rw [hval']
  by_cases hx : B r q = 0
  · rw [hx, Int.zero_emod, Int.natAbs_zero]
    exact Nat.sub_le_iff_le_add.mpr (by omega)
  · have h5 : (B r q % B r p).natAbs ≤ (B r q).natAbs :=
      le_of_lt (natAbs_emod_lt_of_le hy hle hx)
    have h6 : (B r q).natAbs ≤ Ssum r B := Ssum_le r B q hq
    omega


private lemma Nz_card_pos {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : Nz r B ≠ ∅) : 0 < (Nz r B).card :=
  Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)

private lemma nz_card_gt_one_entries {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : 1 < (Nz r B).card) :
    ∃ t ∈ Nz r B, ∃ u ∈ Nz r B, t ≠ u :=
  Finset.one_lt_card.mp h

private lemma Ssum_reduce_lt {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p q : Fin n) (s : ℤ) (hq : (r : ℕ) ≤ (q : ℕ))
    (hval : B r q + s * B r p = B r q % B r p)
    (hp : B r p ≠ 0) (hle : (B r p).natAbs ≤ (B r q).natAbs) (hx : B r q ≠ 0) :
    Ssum r (B.updateCol q (fun i => B i q + s * B i p)) < Ssum r B :=
  Ssum_update_lt r B p q _ hq hval hp hle hx

private lemma Nz_entry_reduce {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (p q : Fin n) :
    (B.updateCol q (fun i => B i q + (-(B i q / B i p)) * B i p)) r q = B r q % B r p := by
  rw [Matrix.updateCol_self]
  have h1 := Int.emod_add_ediv (B r q) (B r p)
  rw [mul_comm]
  linarith


private def enc {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  Ssum r B * (n + 1) + (Nz r B).card

private lemma enc_lt_of_Ssum_lt {m n : ℕ} (r : Fin m) {B C : Matrix (Fin m) (Fin n) ℤ}
    (h : Ssum r C < Ssum r B) : enc r C < enc r B := by
  unfold enc
  have h1 : (Nz r C).card ≤ n := le_trans (Finset.card_le_univ _) (by simp)
  have h2 : (Ssum r C + 1) * (n + 1) ≤ Ssum r B * (n + 1) := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at h2
  omega

private lemma enc_lt_of_Ssum_eq {m n : ℕ} (r : Fin m) {B C : Matrix (Fin m) (Fin n) ℤ}
    (h1 : Ssum r C = Ssum r B) (h2 : (Nz r C).card < (Nz r B).card) :
    enc r C < enc r B := by
  unfold enc
  rw [h1]
  omega

private lemma Nz_card_update_other {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (q : Fin n) (v : Fin m → ℤ) (h1 : v r = 0) (hq : q ∉ Nz r B) :
    Nz r (B.updateCol q v) = Nz r B := by
  ext t
  rw [mem_Nz, mem_Nz]
  constructor
  · rintro ⟨ht1, ht2⟩
    refine ⟨ht1, ?_⟩
    by_cases htq : t = q
    · rw [htq, Matrix.updateCol_self, h1] at ht2
      exact (ht2 rfl).elim
    · rwa [Matrix.updateCol_apply, if_neg htq] at ht2
  · rintro ⟨ht1, ht2⟩
    refine ⟨ht1, ?_⟩
    by_cases htq : t = q
    · subst htq
      exact (hq (mem_Nz.mpr ⟨ht1, ht2⟩)).elim
    · rw [Matrix.updateCol_apply, if_neg htq]
      exact ht2


private lemma Nz_singleton_of_card_one {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : (Nz r B).card = 1) : ∃ p : Fin n, Nz r B = {p} :=
  Finset.card_eq_one.mp h


private lemma Nz_ne_empty_of_Ssum_ne_zero {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (h : Ssum r B ≠ 0) : Nz r B ≠ ∅ := by
  intro hem
  apply h
  unfold Ssum
  rw [show ∑ t ∈ Qset (r : ℕ), (B r t).natAbs
      = ∑ t ∈ Qset (r : ℕ), (if B r t = 0 then 0 else (B r t).natAbs) from by
    apply Finset.sum_congr rfl
    intro t _
    by_cases hb : B r t = 0 <;> simp [hb]]
  have h1 : (Qset (r : ℕ)).filter (fun t => ¬B r t = 0) = Nz r B := by
    ext t
    simp [Nz, and_comm]
  have h2 : ∑ t ∈ Qset (r : ℕ), (if B r t = 0 then 0 else (B r t).natAbs)
      = ∑ t ∈ (Qset (r : ℕ)).filter (fun t => ¬B r t = 0), (B r t).natAbs := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hb : B r t = 0 <;> simp [hb]
  rw [h2, h1, hem]
  simp



private lemma row_clear {m n : ℕ} (r : Fin m) (B : Matrix (Fin m) (Fin n) ℤ)
    (hinv : Inv (r : ℕ) B) :
    ∃ C, ColumnAddReachable B C ∧ Inv (r : ℕ) C ∧ ∀ t : Fin n, (r : ℕ) < (t : ℕ) → C r t = 0 := by
  have rec : ∀ s, ∀ B, Ssum r B = s → Inv (r:ℕ) B →
      ∃ C, ColumnAddReachable B C ∧ Inv (r:ℕ) C ∧ ∀ t : Fin n, (r:ℕ) < (t:ℕ) → C r t = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro B hB hinv
      by_cases h0 : Ssum r B = 0
      · refine ⟨B, ColumnAddReachable.refl B, hinv, fun t ht => ?_⟩
        exact (Ssum_eq_zero_iff r B).mp h0 t (le_of_lt ht)
      · have hNZne := Nz_ne_empty_of_Ssum_ne_zero r B h0
        obtain ⟨p, hpN⟩ := Finset.nonempty_iff_ne_empty.mpr hNZne
        have hpQ : (r : ℕ) ≤ (p : ℕ) := (mem_Nz.mp hpN).1
        have hpne : B r p ≠ 0 := (mem_Nz.mp hpN).2
        by_cases hsingle : ∀ t ∈ Nz r B, t = p
        · have hNz : Nz r B = {p} :=
            Finset.eq_singleton_iff_unique_mem.mpr ⟨hpN, hsingle⟩
          by_cases hrn : (r : ℕ) < n
          · obtain ⟨C, hC, hinvC, hrowC⟩ := card_one_swap_case r B p hNz hpQ hpne hrn hinv
            exact ⟨C, hC, hinvC, hrowC⟩
          · push_neg at hrn
            refine ⟨B, ColumnAddReachable.refl B, hinv, fun t ht => ?_⟩
            have h2 : t = p := hsingle t (mem_Nz.mpr ⟨le_of_lt ht, ?_⟩)
            · rw [h2]
              by_contra hb
              have h3 : (t : ℕ) < n := t.isLt
              omega
            · by_contra hb
              have h3 : (t : ℕ) < n := t.isLt
              omega
        · push_neg at hsingle
          obtain ⟨t, htN, htp⟩ := hsingle
          have htQ : (r : ℕ) ≤ (t : ℕ) := (mem_Nz.mp htN).1
          have htne : B r t ≠ 0 := (mem_Nz.mp htN).2
          by_cases hle : (B r p).natAbs ≤ (B r t).natAbs
          · have hlt : Ssum r (B.updateCol t (fun i => B i t + (-(B i t / B i p)) * B i p)) < Ssum r B :=
              Ssum_reduce_lt r B p t (-(B r t / B r p)) htQ (by
                show B r t + (-(B r t / B r p)) * B r p = B r t % B r p
                have h1 := Int.emod_add_ediv (B r t) (B r p)
                rw [mul_comm]
                linarith) hpne hle htne
            obtain ⟨C, hC, hinvC, hrowC⟩ := ih _
              (by rw [← hB]; exact hlt) _
              rfl (Inv_reduce r B p t _ hpQ htQ hinv)
            exact ⟨C, ColumnAddReachable_trans
              (ColumnAddReachable.step (ColumnAddReachable.refl B) p t (-(B r t / B r p))
                (fun hh => htp hh.symm)) hC, hinvC, hrowC⟩
          · push_neg at hle
            have hlt : Ssum r (B.updateCol p (fun i => B i p + (-(B i p / B i t)) * B i t)) < Ssum r B :=
              Ssum_reduce_lt r B t p (-(B r p / B r t)) hpQ (by
                show B r p + (-(B r p / B r t)) * B r t = B r p % B r t
                have h1 := Int.emod_add_ediv (B r p) (B r t)
                rw [mul_comm]
                linarith) htne (le_of_lt hle) hpne
            obtain ⟨C, hC, hinvC, hrowC⟩ := ih _
              (by rw [← hB]; exact hlt) _
              rfl (Inv_reduce r B t p _ htQ hpQ hinv)
            exact ⟨C, ColumnAddReachable_trans
              (ColumnAddReachable.step (ColumnAddReachable.refl B) t p (-(B r p / B r t))
                (fun hh => htp hh)) hC, hinvC, hrowC⟩
  exact rec (Ssum r B) B rfl hinv


private lemma hnf_aux {m n : ℕ} :
    ∀ d, ∀ k : ℕ, m - k = d → ∀ A : Matrix (Fin m) (Fin n) ℤ, Inv k A →
      ∃ B, ColumnAddReachable A B ∧ Inv m B := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hk A hA
    by_cases hkm : k < m
    · obtain ⟨C, hC, hinvC, hrowC⟩ := row_clear ⟨k, hkm⟩ A hA
      have hInv : Inv (k + 1) C := by
        intro i j h1 h2
        by_cases hi : (i : ℕ) < k
        · exact hinvC i j hi h2
        · push_neg at hi
          have hik : (i : ℕ) = k := by omega
          have h3 : C i j = C ⟨k, hkm⟩ j := by
            congr 1
            exact Fin.ext hik
          rw [h3]
          exact hrowC j (by
            have h4 : (k : ℕ) < (j : ℕ) := by omega
            exact h4)
      obtain ⟨D, hD, hInvD⟩ := ih (m - (k + 1)) (by omega) (k + 1) (by omega) C hInv
      exact ⟨D, ColumnAddReachable_trans hC hD, hInvD⟩
    · push_neg at hkm
      exact ⟨A, ColumnAddReachable.refl A, fun i j h1 h2 => hA i j (by omega) h2⟩
/-- 12. Theorem: using column additions, any `m × n` matrix `A` can be transformed
into `B` whose entries strictly above the diagonal are zero (`[B]_{i,j} = 0` whenever `i < j`). -/
theorem exists_zero_above_diagonal_of_columnAddReachable {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ B, ColumnAddReachable A B ∧ ∀ (i : Fin m) (j : Fin n), (i : ℕ) < (j : ℕ) → B i j = 0 := by
  obtain ⟨B, hB, hInv⟩ := hnf_aux m 0 (by omega) A (fun i j h1 _ => absurd h1 (by omega))
  exact ⟨B, hB, fun i j h => hInv i j i.isLt h⟩


/- Helper matrix whose first `k` columns agree with `A` and whose remaining columns
are standard basis vectors. -/
private def triColsH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (j : ℕ) < k then A i j else if i = j then (1 : ℤ) else 0

private lemma triCols_zeroH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : triColsH A 0 = 1 := by
  ext i j
  rw [triColsH, if_neg (Nat.not_lt_zero _), Matrix.one_apply]

private lemma triCols_cardH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : triColsH A n = A := by
  ext i j
  rw [triColsH, if_pos j.isLt]

private lemma triCols_unitH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {k : ℕ}
    {j : Fin n} (hj : k ≤ (j : ℕ)) (i : Fin n) :
    triColsH A k i j = if i = j then (1 : ℤ) else 0 := by
  rw [triColsH, if_neg (Nat.not_lt.2 hj)]

private def triStateH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (kk : Fin n)
    (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  (triColsH A ((kk : ℕ) + 1)).updateCol kk (fun r => if r ∈ s then 0 else A r kk)

private lemma triState_emptyH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (kk : Fin n) :
    triStateH A kk ∅ = triColsH A ((kk : ℕ) + 1) := by
  funext r j
  rw [triStateH, Matrix.updateCol_apply]
  by_cases hj : j = kk
  · subst hj
    simp [triColsH]
  · rw [if_neg hj]

private lemma triState_insertH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {kk a : Fin n}
    (hane : a ≠ kk) (hka : (kk : ℕ) < (a : ℕ)) (s : Finset (Fin n)) (ha : a ∉ s) :
    triStateH A kk (insert a s)
      = (triStateH A kk s).updateCol kk
          (fun r => triStateH A kk s r kk + (-A a kk) * triStateH A kk s r a) := by
  classical
  have hcol : ∀ r, triStateH A kk s r a = if r = a then (1 : ℤ) else 0 := by
    intro r
    rw [triStateH, Matrix.updateCol_ne hane]
    exact triCols_unitH A hka r
  have hkk : ∀ r, triStateH A kk s r kk = if r ∈ s then 0 else A r kk := by
    intro r
    rw [triStateH, Matrix.updateCol_self]
  have hkk2 : ∀ r, triStateH A kk (insert a s) r kk = if r ∈ insert a s then 0 else A r kk := by
    intro r
    rw [triStateH, Matrix.updateCol_self]
  have hfun : ∀ r, (if r ∈ insert a s then (0 : ℤ) else A r kk)
      = (if r ∈ s then 0 else A r kk) + (-A a kk) * (if r = a then 1 else 0) := by
    intro r
    by_cases hrs : r ∈ s
    · have hra : r ≠ a := fun h => ha (h ▸ hrs)
      rw [if_pos (Finset.mem_insert_of_mem hrs), if_pos hrs, if_neg hra, mul_zero, add_zero]
    · by_cases hra : r = a
      · subst hra
        rw [if_pos (Finset.mem_insert_self _ _), if_neg ha, if_pos rfl, mul_one]
        ring
      · rw [if_neg (by simp [hra, hrs]), if_neg hrs, if_neg hra, mul_zero, add_zero]
  funext r j
  by_cases hj : j = kk
  · subst hj
    rw [hkk2 r, Matrix.updateCol_self, hkk r, hcol r]
    exact hfun r
  · rw [Matrix.updateCol_ne hj]
    rw [show triStateH A kk (insert a s) r j = triColsH A ((kk : ℕ) + 1) r j from by
      rw [triStateH, Matrix.updateCol_ne hj]]
    rw [show triStateH A kk s r j = triColsH A ((kk : ℕ) + 1) r j from by
      rw [triStateH, Matrix.updateCol_ne hj]]

private lemma triState_f_invariantH {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hinv : ColumnAddInvariant f) (A : Matrix (Fin n) (Fin n) ℤ) (kk : Fin n)
    (s : Finset (Fin n)) (hs : ∀ a ∈ s, (kk : ℕ) < (a : ℕ)) :
    f (triStateH A kk s) = f (triColsH A ((kk : ℕ) + 1)) := by
  induction s using Finset.induction_on with
  | empty => rw [triState_emptyH]
  | insert a s ha ih =>
    have hsub : ∀ b ∈ s, (kk : ℕ) < (b : ℕ) := fun b hb => hs b (Finset.mem_insert_of_mem hb)
    have hka : (kk : ℕ) < (a : ℕ) := hs a (Finset.mem_insert_self a s)
    have hane : a ≠ kk := fun h => by subst h; exact Nat.lt_irrefl _ hka
    rw [triState_insertH A hane hka s ha]
    exact (hinv (triStateH A kk s) a kk (-A a kk) hane).trans (ih hsub)

private lemma triCols_neH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {k : ℕ} {j : Fin n}
    (hj : (j : ℕ) ≠ k) (r : Fin n) :
    triColsH A (k + 1) r j = triColsH A k r j := by
  rw [triColsH, triColsH]
  by_cases h : (j : ℕ) < k
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg (by omega), if_neg h]

private lemma triCols_succ_fH {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hinv : ColumnAddInvariant f)
    (hhom : HomogeneousCols f) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ (i j : Fin n), i < j → A i j = 0) (kk : Fin n) :
    f (triColsH A ((kk : ℕ) + 1)) = A kk kk * f (triColsH A kk) := by
  have hinv_f := triState_f_invariantH f hinv A kk
    (Finset.univ.filter (fun j : Fin n => (kk : ℕ) < (j : ℕ)))
    (fun a ha => (Finset.mem_filter.1 ha).2)
  have heq : triStateH A kk (Finset.univ.filter (fun j : Fin n => (kk : ℕ) < (j : ℕ)))
      = (triColsH A kk).updateCol kk (fun r => A kk kk * (triColsH A kk) r kk) := by
    funext r j
    by_cases hj : j = kk
    · rw [hj]
      rw [triStateH, Matrix.updateCol_self, Matrix.updateCol_self]
      by_cases hr : (kk : ℕ) < (r : ℕ)
      · rw [if_pos (by simpa using hr), triCols_unitH A (k := kk) (j := kk) (le_refl kk) r]
        have hne : r ≠ kk := ne_of_gt hr
        rw [if_neg hne, mul_zero]
      · rw [if_neg (by simpa using hr)]
        by_cases hr2 : r = kk
        · rw [hr2]
          rw [triCols_unitH A (k := kk) (j := kk) (le_refl kk) kk, if_pos rfl]
          ring
        · have hlt : r < kk := by
            rcases lt_or_gt_of_ne (fun h => hr2 (Fin.ext h)) with h | h
            · exact h
            · exact absurd h hr
          rw [triColsH, if_neg (by omega), if_neg hr2, hA r kk hlt]
          ring
    · rw [triStateH, Matrix.updateCol_ne hj, Matrix.updateCol_ne hj]
      have hjne : (j : ℕ) ≠ kk := fun h => hj (Fin.ext h)
      exact triCols_neH A hjne r
  have hhom_app := hhom kk (triColsH A kk) (fun r => (triColsH A kk) r kk) (A kk kk)
  rw [← heq, hinv_f] at hhom_app
  rw [updateCol_eq_self] at hhom_app
  exact hhom_app

private lemma triCols_fH {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hinv : ColumnAddInvariant f)
    (hhom : HomogeneousCols f) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ (i j : Fin n), i < j → A i j = 0) :
    f A = (∏ j : Fin n, A j j) * f 1 := by
  have h : ∀ k ≤ n, f (triColsH A k)
      = (∏ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k), A j j) * f 1 := by
    intro k hk
    induction k with
    | zero => rw [triCols_zeroH]; simp
    | succ k ih =>
      have hkn : k < n := hk
      have hstep := triCols_succ_fH f hinv hhom A hA ⟨k, hkn⟩
      rw [hstep, ih (Nat.le_of_succ_le hk)]
      have hfilter : Finset.univ.filter (fun j : Fin n => (j : ℕ) < k + 1)
          = insert ⟨k, hkn⟩ (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        show (j : ℕ) < k + 1 ↔ j = ⟨k, hkn⟩ ∨ (j : ℕ) < k
        rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
        exact or_comm
      rw [hfilter, Finset.prod_insert (by simp)]
      ring
  have hn := h n (le_refl n)
  rw [triCols_cardH, Finset.filter_true_of_mem (fun j _ => j.isLt)] at hn
  simpa using hn
private lemma detRec_upper_triangularH {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ (i j : Fin n), i < j → A i j = 0) :
    detRec n A = ∏ i : Fin n, A i i := by
  rw [det_eq_mathlib]
  have htri : Aᵀ.BlockTriangular id := by
    intro i j hij
    rw [Matrix.transpose_apply]
    exact hA j i hij
  rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular htri]
  simp [Matrix.transpose_apply]

/-- 13. Theorem: if `f` is column-addition invariant and homogeneous, and the entries
strictly above the diagonal of `A` are zero (`[A]_{i,j} = 0` for `i < j`), then `f A = f(I_n) det A`. -/
theorem eq_smul_det_of_columnAddInvariant_homogeneous_of_upperTriangular {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hinv : ColumnAddInvariant f)
    (hhom : HomogeneousCols f) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ (i j : Fin n), i < j → A i j = 0) :
    f A = f 1 * detRec n A := by
  have h := triCols_fH f hinv hhom A hA
  rw [h, detRec_upper_triangularH A hA]
  ring

/-- 14. Definition (保乘的 / multiplicative): `m 1 = 1` and `m (s t) = m s * m t`. -/
def IsMultiplicative (m : ℤ → ℤ) : Prop :=
  m 1 = 1 ∧ ∀ s t, m (s * t) = m s * m t

private lemma IsMultiplicative.prod {m : ℤ → ℤ} (hm : IsMultiplicative m) {ι : Type*}
    (t : Finset ι) (g : ι → ℤ) :
    m (∏ i ∈ t, g i) = ∏ i ∈ t, m (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hm.1
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hm.2, ih]

private lemma detRec_of_upperTriangular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ (i j : Fin n), i < j → A i j = 0) :
    detRec n A = ∏ k : Fin n, A k k := by
  rw [det_eq_mathlib]
  exact Matrix.det_of_lowerTriangular A (fun i j hij => hA i j hij)

/-- The matrix whose columns after `k` are the unit vectors and whose columns
before `k` are those of `A`. -/
private def triCols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (j : ℕ) < k then A i j else if i = j then (1 : ℤ) else 0

private lemma triCols_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : triCols A 0 = 1 := by
  ext i j
  rw [triCols, if_neg (Nat.not_lt_zero _), Matrix.one_apply]

private lemma triCols_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : triCols A n = A := by
  ext i j
  rw [triCols, if_pos j.isLt]

private lemma triCols_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {k : ℕ}
    {j : Fin n} (hj : k ≤ (j : ℕ)) (i : Fin n) :
    triCols A k i j = if i = j then (1 : ℤ) else 0 := by
  rw [triCols, if_neg (Nat.not_lt.2 hj)]

private def triState {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (kk : Fin n)
    (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  (triCols A ((kk : ℕ) + 1)).updateCol kk (fun r => if r ∈ s then 0 else A r kk)

private lemma triState_empty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (kk : Fin n) :
    triState A kk ∅ = triCols A ((kk : ℕ) + 1) := by
  funext r j
  rw [triState, Matrix.updateCol_apply]
  by_cases hj : j = kk
  · subst hj
    simp [triCols]
  · rw [if_neg hj]

private lemma triState_insert {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {kk a : Fin n}
    (hane : a ≠ kk) (hka : (kk : ℕ) < (a : ℕ)) (s : Finset (Fin n)) (ha : a ∉ s) :
    triState A kk (insert a s)
      = (triState A kk s).updateCol kk
          (fun r => triState A kk s r kk + (-A a kk) * triState A kk s r a) := by
  classical
  have hcol : ∀ r, triState A kk s r a = if r = a then (1 : ℤ) else 0 := by
    intro r
    rw [triState, Matrix.updateCol_ne hane]
    exact triCols_unit A hka r
  have hkk : ∀ r, triState A kk s r kk = if r ∈ s then 0 else A r kk := by
    intro r
    rw [triState, Matrix.updateCol_self]
  have hkk2 : ∀ r, triState A kk (insert a s) r kk = if r ∈ insert a s then 0 else A r kk := by
    intro r
    rw [triState, Matrix.updateCol_self]
  have hfun : ∀ r, (if r ∈ insert a s then (0 : ℤ) else A r kk)
      = (if r ∈ s then 0 else A r kk) + (-A a kk) * (if r = a then 1 else 0) := by
    intro r
    by_cases hrs : r ∈ s
    · have hra : r ≠ a := fun h => ha (h ▸ hrs)
      rw [if_pos (Finset.mem_insert_of_mem hrs), if_pos hrs, if_neg hra, mul_zero, add_zero]
    · by_cases hra : r = a
      · subst hra
        rw [if_pos (Finset.mem_insert_self _ _), if_neg ha, if_pos rfl, mul_one]
        ring
      · rw [if_neg (by simp [hra, hrs]), if_neg hrs, if_neg hra, mul_zero, add_zero]
  funext r j
  by_cases hj : j = kk
  · subst hj
    rw [hkk2 r, Matrix.updateCol_self, hkk r, hcol r]
    exact hfun r
  · rw [Matrix.updateCol_ne hj]
    rw [show triState A kk (insert a s) r j = triCols A ((kk : ℕ) + 1) r j from by
      rw [triState, Matrix.updateCol_ne hj]]
    rw [show triState A kk s r j = triCols A ((kk : ℕ) + 1) r j from by
      rw [triState, Matrix.updateCol_ne hj]]

private lemma triState_f_invariant {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ)
    (hinv : ColumnAddInvariant f) (A : Matrix (Fin n) (Fin n) ℤ) (kk : Fin n)
    (s : Finset (Fin n)) (hs : ∀ a ∈ s, (kk : ℕ) < (a : ℕ)) :
    f (triState A kk s) = f (triCols A ((kk : ℕ) + 1)) := by
  induction s using Finset.induction_on with
  | empty => rw [triState_empty]
  | insert a s ha ih =>
    have hsub : ∀ b ∈ s, (kk : ℕ) < (b : ℕ) := fun b hb => hs b (Finset.mem_insert_of_mem hb)
    have hka : (kk : ℕ) < (a : ℕ) := hs a (Finset.mem_insert_self a s)
    have hane : a ≠ kk := fun h => by subst h; exact Nat.lt_irrefl _ hka
    rw [triState_insert A hane hka s ha]
    exact (hinv (triState A kk s) a kk (-A a kk) hane).trans (ih hsub)

private lemma triCols_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {k : ℕ} {j : Fin n}
    (hj : (j : ℕ) ≠ k) (r : Fin n) :
    triCols A (k + 1) r j = triCols A k r j := by
  rw [triCols, triCols]
  by_cases h : (j : ℕ) < k
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg (by omega), if_neg h]

private lemma triCols_succ_f {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (m : ℤ → ℤ)
    (_hm : IsMultiplicative m) (hinv : ColumnAddInvariant f)
    (hhom : MultiplicativeHomogeneous m f) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ (i j : Fin n), i < j → A i j = 0) (kk : Fin n) :
    f (triCols A ((kk : ℕ) + 1)) = m (A kk kk) * f (triCols A kk) := by
  have hinv_f := triState_f_invariant f hinv A kk
    (Finset.univ.filter (fun j : Fin n => (kk : ℕ) < (j : ℕ)))
    (fun a ha => (Finset.mem_filter.1 ha).2)
  have heq : triState A kk (Finset.univ.filter (fun j : Fin n => (kk : ℕ) < (j : ℕ)))
      = (triCols A kk).updateCol kk (fun r => A kk kk * (triCols A kk) r kk) := by
    funext r j
    by_cases hj : j = kk
    · rw [hj]
      rw [triState, Matrix.updateCol_self, Matrix.updateCol_self]
      by_cases hr : (kk : ℕ) < (r : ℕ)
      · rw [if_pos (by simpa using hr), triCols_unit A (k := kk) (j := kk) (le_refl kk) r]
        have hne : r ≠ kk := ne_of_gt hr
        rw [if_neg hne, mul_zero]
      · rw [if_neg (by simpa using hr)]
        by_cases hr2 : r = kk
        · rw [hr2]
          rw [triCols_unit A (k := kk) (j := kk) (le_refl kk) kk, if_pos rfl]
          ring
        · have hlt : r < kk := by
            rcases lt_or_gt_of_ne (fun h => hr2 (Fin.ext h)) with h | h
            · exact h
            · exact absurd h hr
          rw [triCols, if_neg (by omega), if_neg hr2, hA r kk hlt]
          ring
    · rw [triState, Matrix.updateCol_ne hj, Matrix.updateCol_ne hj]
      have hjne : (j : ℕ) ≠ kk := fun h => hj (Fin.ext h)
      exact triCols_ne A hjne r
  have hhom_app := hhom kk (triCols A kk) (fun r => (triCols A kk) r kk) (A kk kk)
  rw [← heq, hinv_f] at hhom_app
  rw [updateCol_eq_self] at hhom_app
  exact hhom_app

private lemma triCols_f {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (m : ℤ → ℤ)
    (hm : IsMultiplicative m) (hinv : ColumnAddInvariant f)
    (hhom : MultiplicativeHomogeneous m f) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ (i j : Fin n), i < j → A i j = 0) :
    f A = (∏ j : Fin n, m (A j j)) * f 1 := by
  have h : ∀ k ≤ n, f (triCols A k)
      = (∏ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) < k), m (A j j)) * f 1 := by
    intro k hk
    induction k with
    | zero => rw [triCols_zero]; simp
    | succ k ih =>
      have hkn : k < n := hk
      have hstep := triCols_succ_f f m hm hinv hhom A hA ⟨k, hkn⟩
      rw [hstep, ih (Nat.le_of_succ_le hk)]
      have hfilter : Finset.univ.filter (fun j : Fin n => (j : ℕ) < k + 1)
          = insert ⟨k, hkn⟩ (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        show (j : ℕ) < k + 1 ↔ j = ⟨k, hkn⟩ ∨ (j : ℕ) < k
        rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
        exact or_comm
      rw [hfilter, Finset.prod_insert (by simp)]
      ring
  have hn := h n (le_refl n)
  rw [triCols_card, Finset.filter_true_of_mem (fun j _ => j.isLt)] at hn
  simpa using hn

private lemma detRec_columnAdd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n) (s : ℤ)
    (hpq : p ≠ q) :
    detRec n (M.updateCol q (fun i => M i q + s * M i p)) = detRec n M := by
  rw [det_eq_mathlib, det_eq_mathlib]
  have e : M.updateCol q (fun i => M i q + s * M i p)
      = M.updateCol q ((fun i => M i q) + s • (fun i => M i p)) := by
    funext i j
    rw [Matrix.updateCol_apply, Matrix.updateCol_apply]
    split_ifs with h
    · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · rfl
  rw [e, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_eq_zero hpq]
  rw [show M.updateCol q (fun i => M i q) = M from updateCol_eq_self M q]
  ring

/-- 15. Theorem: if `f` is column-addition invariant, homogeneous with respect to
the multiplicative `m`, then `f A = f(I) m(det A)`. -/
theorem eq_smul_m_det_of_columnAddInvariant_multiplicative_homogeneous {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (m : ℤ → ℤ) (hm : IsMultiplicative m)
    (hinv : ColumnAddInvariant f) (hhom : MultiplicativeHomogeneous m f) :
    ∀ A, f A = f 1 * m (detRec n A) := by
  intro A
  obtain ⟨B, hreach, hB⟩ := exists_zero_above_diagonal_of_columnAddReachable A
  have key : ∀ {X Y : Matrix (Fin n) (Fin n) ℤ}, ColumnAddReachable X Y →
      f X = f Y ∧ detRec n X = detRec n Y := by
    intro X Y hXY
    induction hXY with
    | refl => exact ⟨rfl, rfl⟩
    | step h p q s hpq ih =>
      obtain ⟨hf, hd⟩ := ih
      constructor
      · rw [hf]
        exact (hinv _ p q s hpq).symm
      · rw [hd]
        exact (detRec_columnAdd _ p q s hpq).symm
  obtain ⟨hinv', hdet⟩ := key hreach
  rw [hinv', hdet]
  have hp := IsMultiplicative.prod hm Finset.univ (fun j => B j j)
  rw [detRec_of_upperTriangular B hB, triCols_f f m hm hinv hhom B hB, hp]
  ring

/-- 9. Theorem: if `f` is invariant under column additions and homogeneous in each
column, then `f A = f(I) det A`; if `f(I) = 1` then `f = det`. -/
theorem eq_smul_det_of_columnAddInvariant_homogeneous {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hinv : ColumnAddInvariant f)
    (hhom : HomogeneousCols f) :
    (∀ A, f A = f 1 * detRec n A) ∧ (f 1 = 1 → f = detRec n) := by
  have hid : IsMultiplicative (id : ℤ → ℤ) := ⟨rfl, fun s t => rfl⟩
  have hhom' : MultiplicativeHomogeneous (id : ℤ → ℤ) f := hhom
  have hmain := eq_smul_m_det_of_columnAddInvariant_multiplicative_homogeneous f id hid hinv hhom'
  have hmain' : ∀ A, f A = f 1 * detRec n A := fun A => by
    rw [hmain A]; rfl
  refine ⟨hmain', fun h1 => ?_⟩
  funext A
  rw [hmain' A, h1, one_mul]


/-- 16. Theorem: same conclusion for an `A` whose entries strictly above the diagonal
are zero (`[A]_{i,j} = 0` for `i < j`): `f A = f(I_n) m(det A)`. -/
theorem eq_smul_m_det_of_columnAddInvariant_multiplicative_homogeneous_of_upperTriangular
    {n : ℕ} (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (m : ℤ → ℤ) (hm : IsMultiplicative m)
    (hinv : ColumnAddInvariant f) (hhom : MultiplicativeHomogeneous m f)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ (i j : Fin n), i < j → A i j = 0) :
    f A = f 1 * m (detRec n A) := by
  have hp := IsMultiplicative.prod hm Finset.univ (fun j => A j j)
  rw [detRec_of_upperTriangular A hA, triCols_f f m hm hinv hhom A hA, hp]
  ring

/-- 17. Theorem: if `f` is column-addition invariant and satisfies
`f(…, s x, …) = |s| f(…, x, …)`, then `f A = f(I) |det A|`. -/
theorem eq_smul_abs_det_of_columnAddInvariant_abs_homogeneous {n : ℕ}
    (f : Matrix (Fin n) (Fin n) ℤ → ℤ) (hinv : ColumnAddInvariant f)
    (hhom : ∀ (j : Fin n) (a : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) (s : ℤ),
      f (a.updateCol j (fun i => s * x i)) = |s| * f (a.updateCol j x)) :
    ∀ A, f A = f 1 * |detRec n A| := by
  intro A
  have hm : IsMultiplicative (fun z : ℤ => |z|) := by
    refine ⟨by norm_num, fun s t => ?_⟩
    exact abs_mul s t
  have hhom' : MultiplicativeHomogeneous (fun z : ℤ => |z|) f := hhom
  exact eq_smul_m_det_of_columnAddInvariant_multiplicative_homogeneous f (fun z => |z|)
    hm hinv hhom' A

end Det
