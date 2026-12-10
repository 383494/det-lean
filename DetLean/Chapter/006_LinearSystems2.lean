import DetLean.Chapter.«005_LinearSystems1»

/-!
# Linear systems, continued

A singular example system, solvability for every right-hand side, uniqueness
criteria through homogeneous solutions, the equivalence between a nonzero
homogeneous solution and a vanishing determinant, the zero matrix, the two
adjugate cases, and the summary of the solution structure of `A X = B`.
-/

namespace Det

open Matrix

/-! ## 6.1 A singular example -/

/-- 6.1 Example: for `A = [[1, 1], [-1, -1]]`, `det A = 0`; the system
`A X = [1, b]ᵀ` has several solutions when `b = -1`, and none when `b = 0`. -/
theorem example_det_zero_system :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; -1, -1]
    det 2 A = 0 ∧
      (∃ X Y : Matrix (Fin 2) (Fin 1) ℚ,
        X ≠ Y ∧
          A.map (fun x => (x : ℚ)) * X = (!![1; -1] : Matrix (Fin 2) (Fin 1) ℚ) ∧
          A.map (fun x => (x : ℚ)) * Y = (!![1; -1] : Matrix (Fin 2) (Fin 1) ℚ)) ∧
      (∀ X : Matrix (Fin 2) (Fin 1) ℚ,
        A.map (fun x => (x : ℚ)) * X ≠ (!![1; 0] : Matrix (Fin 2) (Fin 1) ℚ)) := by
  dsimp only
  refine ⟨?_, ⟨!![1; 0], !![0; 1], ?_, ?_, ?_⟩, ?_⟩
  · decide +kernel
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro X hX
    have h0 := congrFun (congrFun hX 0) 0
    have h1 := congrFun (congrFun hX 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
    linarith

/-! ## 6.2–6.3 Solvability and the determinant -/

/-- 6.2 Theorem: if `det A ≠ 0`, then for every `B` there is a `C` with
`A C = B`. -/
theorem solvable_of_det_ne_zero (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : det n A ≠ 0) (B : Matrix (Fin n) (Fin 1) ℤ) :
    ∃ C : Matrix (Fin n) (Fin 1) ℚ,
      A.map (fun x => (x : ℚ)) * C = B.map (fun x => (x : ℚ)) := by
  refine ⟨(((det n A : ℚ))⁻¹ • (adjugate n A).map (fun x => (x : ℚ))) *
    B.map (fun x => (x : ℚ)), ?_⟩
  have hinv := (inverse_via_adjugate n A h).2
  rw [← Matrix.mul_assoc, hinv]
  simp

/-- 6.3 Theorem (converse): if `A C = B` is solvable for every `B`, then
`det A ≠ 0` (equivalently, if `det A = 0`, some `B` is unsolvable). -/
theorem det_ne_zero_of_solvable_for_all (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ B : Matrix (Fin n) (Fin 1) ℤ,
      ∃ C : Matrix (Fin n) (Fin 1) ℚ,
        A.map (fun x => (x : ℚ)) * C = B.map (fun x => (x : ℚ))) :
    det n A ≠ 0 := by
  intro hd
  choose C hC using fun k => h (fun j _ => identityMatrix n j k)
  let P : Matrix (Fin n) (Fin n) ℚ := fun i k => C k i 0
  have hAP : A.map (fun x => (x : ℚ)) * P = 1 := by
    ext i k
    have hk := congrFun (congrFun (hC k) i) 0
    simpa [P, Matrix.mul_apply, identityMatrix, delta, Matrix.one_apply, Fin.ext_iff] using hk
  have hdet : (det n A : ℚ) = (A.map (fun x => (x : ℚ))).det := by
    rw [det, det_eq_mathlib]
    exact Int.cast_det A
  have hone : (det n A : ℚ) * P.det = 1 := by
    rw [hdet, ← Matrix.det_mul, hAP, Matrix.det_one]
  have : (det n A : ℚ) ≠ 0 := by
    intro hz
    rw [hz] at hone
    simp at hone
  exact this (by exact_mod_cast hd)

/-! ## 6.4–6.6 Uniqueness and homogeneous solutions -/

/-- 6.4 Theorem: given a solution `C` of `A C = B`: (1) if `A X = 0` has only
the zero solution, then `A X = B` has a unique solution; (2) if a nonzero `D`
satisfies `A D = 0`, then the solution is not unique. -/
theorem solution_uniqueness_criteria (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin 1) ℤ) (C : Matrix (Fin n) (Fin 1) ℚ)
    (hC : A.map (fun x => (x : ℚ)) * C = B.map (fun x => (x : ℚ))) :
    ((∀ X : Matrix (Fin n) (Fin 1) ℚ, A.map (fun x => (x : ℚ)) * X = 0 → X = 0) →
      ∀ Y : Matrix (Fin n) (Fin 1) ℚ,
        A.map (fun x => (x : ℚ)) * Y = B.map (fun x => (x : ℚ)) → Y = C) ∧
    ((∃ D : Matrix (Fin n) (Fin 1) ℚ, D ≠ 0 ∧ A.map (fun x => (x : ℚ)) * D = 0) →
      ∃ Y : Matrix (Fin n) (Fin 1) ℚ,
        Y ≠ C ∧ A.map (fun x => (x : ℚ)) * Y = B.map (fun x => (x : ℚ))) := by
  constructor
  · intro huniq Y hY
    have h : A.map (fun x => (x : ℚ)) * (Y - C) = 0 := by
      rw [Matrix.mul_sub, hY, hC, sub_self]
    have := huniq _ h
    rwa [sub_eq_zero] at this
  · rintro ⟨D, hD, hAD⟩
    refine ⟨C + D, ?_, ?_⟩
    · intro hCD
      apply hD
      have := congrArg (fun M => M - C) hCD
      simpa using this
    · rw [Matrix.mul_add, hC, hAD, add_zero]

/-- 6.5 Theorem: if `A X = 0` has a nonzero solution, then `det A = 0`
(contrapositively, if `det A ≠ 0`, only the zero solution). -/
theorem det_eq_zero_of_homogeneous (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (X : Matrix (Fin n) (Fin 1) ℚ) (hX : X ≠ 0)
    (h : A.map (fun x => (x : ℚ)) * X = 0) : det n A = 0 := by
  have hv : (fun i => X i 0) ≠ 0 := by
    intro h0
    apply hX
    ext i j
    fin_cases j
    exact congrFun h0 i
  have hmv : (A.map (fun x => (x : ℚ))) *ᵥ (fun i => X i 0) = 0 := by
    ext i
    have := congrFun (congrFun h i) 0
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have hdet : (A.map (fun x => (x : ℚ))).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv, hmv⟩
  have hq : (det n A : ℚ) = 0 := by
    rw [det, det_eq_mathlib, Int.cast_det]
    exact hdet
  exact_mod_cast hq

/-- 6.6 Theorem: if `det A = 0`, then `A X = 0` has a nonzero solution
(contrapositively, if only the zero solution exists, then `det A ≠ 0`). -/
theorem exists_nonzero_homogeneous_of_det_eq_zero (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : det n A = 0) :
    ∃ X : Matrix (Fin n) (Fin 1) ℚ, X ≠ 0 ∧ A.map (fun x => (x : ℚ)) * X = 0 := by
  have hdet : (A.map (fun x => (x : ℚ))).det = 0 := by
    have hq : (A.det : ℚ) = 0 := by
      rw [← det_eq_mathlib]
      exact_mod_cast h
    rwa [← Int.cast_det]
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨fun i _ => v i, ?_, ?_⟩
  · intro h0
    apply hv
    ext i
    have := congrFun (congrFun h0 i) 0
    simpa using this
  · ext i j
    fin_cases j
    have := congrFun hmv i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

/-! ## 6.7–6.9 The adjugate cases -/

/-- 6.7 Example: if `A` is the zero `5`-level matrix, then `A S = 0` for every
nonzero `5 × 1` matrix `S`. -/
theorem example_zero_matrix (S : Matrix (Fin 5) (Fin 1) ℤ) (_hS : S ≠ 0) :
    (0 : Matrix (Fin 5) (Fin 5) ℤ) * S = 0 := by
  simp

/-- 6.8 Example: if `det A = 0`, `A ≠ 0` and `adj A ≠ 0`, then a nonzero column
of the adjugate is a nonzero solution of `A X = 0`. -/
theorem example_adjugate_column_solution (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hd : det n A = 0) (_hA : A ≠ 0) (hadj : adjugate n A ≠ 0) :
    ∃ j : Fin n, col (Fin n) (Fin n) (adjugate n A) j ≠ 0 ∧ A * col (Fin n) (Fin n) (adjugate n A) j = 0 := by
  have h0 : A * adjugate n A = 0 := by
    have h := (adjugate_mul_det n A).2
    rw [hd] at h
    simpa using h
  have hcol : ∀ j : Fin n, A * col (Fin n) (Fin n) (adjugate n A) j = 0 := by
    intro j
    ext p
    have h := congrFun (congrFun h0 p) j
    simpa [Matrix.mul_apply, col, Matrix.col_apply] using h
  obtain ⟨j, hj⟩ : ∃ j : Fin n, col (Fin n) (Fin n) (adjugate n A) j ≠ 0 := by
    obtain ⟨p, q, hpq⟩ : ∃ p q, adjugate n A p q ≠ 0 := by
      by_contra hcon
      apply hadj
      ext p q
      by_contra h
      exact hcon ⟨p, q, h⟩
    refine ⟨q, fun hq => hpq ?_⟩
    have := congrFun (congrFun hq p) 0
    simpa [col] using this
  exact ⟨j, hj, hcol j⟩

private theorem submatrix_det_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n → Fin n) (h : A.det = 0) : (A.submatrix i j).det = 0 := by
  have hfac : A.submatrix i j
      = (1 : Matrix (Fin n) (Fin n) ℤ).submatrix i id *
        (A * (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id j) := by
    rw [show (1 : Matrix (Fin n) (Fin n) ℤ).submatrix i id *
          (A * (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id j)
        = (A * (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id j).submatrix i id from by
      ext a b
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single (i a)]
      · simp
      · intro c _ hc
        rw [if_neg (fun h2 => hc h2.symm)]
        simp
      · intro hc
        exact absurd (Finset.mem_univ _) hc]
    rw [show A * (1 : Matrix (Fin n) (Fin n) ℤ).submatrix id j = A.submatrix id j from by
      ext a b
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      rw [Finset.sum_eq_single (j b)]
      · simp
      · intro c _ hc
        rw [if_neg hc]
        simp
      · intro hc
        exact absurd (Finset.mem_univ _) hc]
    rfl
  rw [hfac, Matrix.det_mul, Matrix.det_mul, h]
  ring

/-- 6.9 Example: if `det A = 0`, `A ≠ 0` but `adj A = 0`, take an `r`-level
submatrix with nonzero determinant and no nonzero `(r + 1)`-level submatrix,
and an `(r + 1)`-level submatrix `E` extending it; a nonzero column of `adj E`,
placed in the corresponding columns and zero elsewhere, gives a nonzero `W`
with `A W = 0`.

The support of `W` is the column selection `j` of `E`, not the row selection:
`adj E` is indexed by the rows of `E` on one side and its columns on the other,
and the relation `E * adj E = det E • 1` couples the columns of `A` selected by
`j` with the rows selected by `i`.  With `W` supported on `j` and
`W (j t) = adj E t k` one gets `A W = 0` because on the rows `i` this is
`E * adj E = 0`, and on any other row `q` it is the expansion along the last row
of the vanishing `(r + 1)`-level minor formed by the rows `i` together with `q`
and the columns `j`. -/
theorem example_adjugate_zero_case (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hd : det n A = 0) (hA : A ≠ 0) (_hadj : adjugate n A = 0) :
    ∃ (r : ℕ) (i j : Fin (r + 1) → Fin n) (k : Fin (r + 1))
      (W : Matrix (Fin n) (Fin 1) ℤ),
      r < n ∧ Function.Injective i ∧ Function.Injective j ∧
        (∃ i' j' : Fin r → Fin n, det r (submatrixSel r r A i' j') ≠ 0) ∧
        (∀ i' j' : Fin (r + 1) → Fin n,
          det (r + 1) (submatrixSel (r + 1) (r + 1) A i' j') = 0) ∧
        (∀ p : Fin n, (∀ t : Fin (r + 1), j t ≠ p) → W p 0 = 0) ∧
        (∀ t : Fin (r + 1),
          W (j t) 0 = adjugate (r + 1) (submatrixSel (r + 1) (r + 1) A i j) t k) ∧
        W ≠ 0 ∧ A * W = 0 := by
  classical
  have hAdet : A.det = 0 := by
    rw [← det_eq_mathlib]
    exact hd
  set P : ℕ → Prop := fun s => ∃ i j : Fin s → Fin n, det s (submatrixSel s s A i j) ≠ 0
    with hPdef
  set r : ℕ := Nat.findGreatest P n with hrdef
  have hP0 : P 0 := ⟨Fin.elim0, Fin.elim0, by
    show detRec 0 (submatrixSel 0 0 A Fin.elim0 Fin.elim0) ≠ 0
    simp [detRec]⟩
  have hP1 : P 1 := by
    obtain ⟨p, q, hpq⟩ : ∃ p q, A p q ≠ 0 := by
      by_contra h
      apply hA
      ext p q
      by_contra h'
      exact h ⟨p, q, h'⟩
    refine ⟨fun _ => p, fun _ => q, ?_⟩
    show detRec 1 (submatrixSel 1 1 A (fun _ => p) (fun _ => q)) ≠ 0
    rw [detRec_one]
    simpa [submatrixSel] using hpq
  have hrle : r ≤ n := Nat.findGreatest_le (P := P) n
  have hrP : P r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hr0]
      exact hP0
    · exact Nat.findGreatest_spec (P := P) (m := 1) (n := n) (by omega) hP1
  have hrn : r < n := by
    have hnotPn : ¬ P n := by
      rintro ⟨i', j', hi'⟩
      apply hi'
      rw [show det n (submatrixSel n n A i' j')
        = (submatrixSel n n A i' j').det from det_eq_mathlib n _]
      rw [show submatrixSel n n A i' j' = A.submatrix i' j' from rfl]
      exact submatrix_det_eq_zero A i' j' hAdet
    have hne : r ≠ n := fun h => hnotPn (h ▸ hrP)
    omega
  have hmax : ∀ i' j' : Fin (r + 1) → Fin n,
      det (r + 1) (submatrixSel (r + 1) (r + 1) A i' j') = 0 := by
    intro i' j'
    have hnot : ¬ P (r + 1) :=
      Nat.findGreatest_is_greatest (P := P) (k := r + 1) (n := n) (by omega) (by omega)
    by_contra h
    exact hnot ⟨i', j', h⟩
  obtain ⟨i', j', hij'⟩ := hrP
  have hi'inj : Function.Injective i' := by
    intro a b hab
    by_contra hne
    apply hij'
    rw [show det r (submatrixSel r r A i' j')
      = (submatrixSel r r A i' j').det from det_eq_mathlib r _]
    exact Matrix.det_zero_of_row_eq hne (by funext l; simp [submatrixSel, hab])
  have hj'inj : Function.Injective j' := by
    intro a b hab
    by_contra hne
    apply hij'
    rw [show det r (submatrixSel r r A i' j')
      = (submatrixSel r r A i' j').det from det_eq_mathlib r _]
    exact Matrix.det_zero_of_column_eq hne (by intro l; simp [submatrixSel, hab])
  obtain ⟨q0, hq0⟩ : ∃ q : Fin n, q ∉ Set.range i' := by
    by_contra h
    push_neg at h
    have hcard := Fintype.card_le_of_surjective i' h
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨c0, hc0⟩ : ∃ c : Fin n, c ∉ Set.range j' := by
    by_contra h
    push_neg at h
    have hcard := Fintype.card_le_of_surjective j' h
    simp only [Fintype.card_fin] at hcard
    omega
  let embI : Fin (r + 1) → Fin n := Fin.snoc i' q0
  let embJ : Fin (r + 1) → Fin n := Fin.snoc j' c0
  have hIinj : Function.Injective embI :=
    Fin.snoc_injective_of_injective hi'inj hq0
  have hJinj : Function.Injective embJ :=
    Fin.snoc_injective_of_injective hj'inj hc0
  let E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := submatrixSel (r + 1) (r + 1) A embI embJ
  let k : Fin (r + 1) := Fin.last r
  have hkey : adjugate (r + 1) E k k ≠ 0 := by
    rw [show adjugate (r + 1) E = E.adjugate from rfl,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hsign : (-1 : ℤ) ^ ((k : ℕ) + (k : ℕ)) = 1 := by
      rw [show ((k : ℕ) + (k : ℕ)) = 2 * r by simp [k]; omega]
      rw [pow_mul]
      norm_num
    rw [hsign, one_mul]
    have hsub : E.submatrix k.succAbove k.succAbove = submatrixSel r r A i' j' := by
      ext a b
      simp only [E, embI, embJ, k, Matrix.submatrix_apply, submatrixSel, Fin.succAbove_last,
        Fin.snoc_castSucc]
    rw [hsub]
    rw [show (submatrixSel r r A i' j').det
      = det r (submatrixSel r r A i' j') from (det_eq_mathlib r _).symm]
    exact hij'
  let W : Matrix (Fin n) (Fin 1) ℤ :=
    fun p _ => ∑ t : Fin (r + 1), if embJ t = p then adjugate (r + 1) E t k else 0
  have hWemb : ∀ t : Fin (r + 1), W (embJ t) 0 = adjugate (r + 1) E t k := by
    intro t
    show (∑ s : Fin (r + 1), if embJ s = embJ t then adjugate (r + 1) E s k else 0) = _
    rw [Finset.sum_eq_single t]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg]
      exact fun h => hb (hJinj h)
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hpad : ∀ p : Fin n, (∀ t : Fin (r + 1), embJ t ≠ p) → W p 0 = 0 := by
    intro p hp
    show (∑ t : Fin (r + 1), if embJ t = p then adjugate (r + 1) E t k else 0) = 0
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg]
    exact hp t
  have hWne : W ≠ 0 := by
    intro h
    have h2 : W (embJ k) 0 = 0 := by
      have := congrFun (congrFun h (embJ k)) 0
      simpa using this
    rw [hWemb k] at h2
    exact hkey h2
  have hEW : ∀ q : Fin n, (A * W) q 0
      = ∑ t : Fin (r + 1), A q (embJ t) * adjugate (r + 1) E t k := by
    intro q
    have hstep : (A * W) q 0 = ∑ p : Fin n, ∑ t : Fin (r + 1),
        A q p * (if embJ t = p then adjugate (r + 1) E t k else 0) := by
      show (∑ p : Fin n, A q p *
        (∑ t : Fin (r + 1), if embJ t = p then adjugate (r + 1) E t k else 0)) = _
      simp only [Finset.mul_sum]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp
  refine ⟨r, embI, embJ, k, W, hrn, hIinj, hJinj, ⟨i', j', hij'⟩, hmax, hpad, hWemb,
    hWne, ?_⟩
  ext q jj
  fin_cases jj
  show (A * W) q 0 = (0 : Matrix (Fin n) (Fin 1) ℤ) q 0
  rw [hEW q, Matrix.zero_apply]
  set M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    submatrixSel (r + 1) (r + 1) A (Fin.snoc i' q) embJ with hM
  have hMdet : M.det = 0 := by
    have h := hmax (Fin.snoc i' q) embJ
    rw [det] at h
    rwa [det_eq_mathlib] at h
  rw [Matrix.det_succ_row _ (Fin.last r)] at hMdet
  rw [show (∑ t : Fin (r + 1), A q (embJ t) * adjugate (r + 1) E t k)
      = ∑ t : Fin (r + 1), (-1 : ℤ) ^ ((Fin.last r : ℕ) + (t : ℕ)) *
          M (Fin.last r) t * (M.submatrix (Fin.last r).succAbove t.succAbove).det from by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hsub : M.submatrix (Fin.last r).succAbove t.succAbove
        = E.submatrix (Fin.last r).succAbove t.succAbove := by
      ext a b
      simp only [hM, E, embI, Matrix.submatrix_apply, submatrixSel, Fin.succAbove_last,
        Fin.snoc_castSucc]
    have hadj : adjugate (r + 1) E t k
        = (-1 : ℤ) ^ ((Fin.last r : ℕ) + (t : ℕ)) *
          (E.submatrix (Fin.last r).succAbove t.succAbove).det := by
      rw [show adjugate (r + 1) E = E.adjugate from rfl,
        Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hMlast : M (Fin.last r) t = A q (embJ t) := by
      simp [hM, submatrixSel]
    rw [hadj, hsub, hMlast]
    ring]
  exact hMdet


/-! ## 6.10 Summary -/

/-- 6.10 Theorem (summary): for an `n`-level `A`, if `det A ≠ 0` then
`A X = B` has a unique solution; if `det A = 0` then it either has no solution
or more than one. -/
theorem summary_solution_structure (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin 1) ℤ) :
    (det n A ≠ 0 →
      ∃! X : Matrix (Fin n) (Fin 1) ℚ,
        A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ))) ∧
    (det n A = 0 →
      (¬ ∃ X : Matrix (Fin n) (Fin 1) ℚ,
          A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ))) ∨
        ∃ X Y : Matrix (Fin n) (Fin 1) ℚ,
          X ≠ Y ∧
            A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ)) ∧
            A.map (fun x => (x : ℚ)) * Y = B.map (fun x => (x : ℚ))) := by
  constructor
  · intro hd
    obtain ⟨X, hX⟩ := solvable_of_det_ne_zero n A hd B
    refine ⟨X, hX, ?_⟩
    intro Y hY
    have h : A.map (fun x => (x : ℚ)) * (Y - X) = 0 := by
      rw [Matrix.mul_sub, hY, hX, sub_self]
    have hinv := (inverse_via_adjugate n A hd).1
    have hz : Y - X = 0 := by
      calc Y - X = (1 : Matrix (Fin n) (Fin n) ℚ) * (Y - X) := by rw [Matrix.one_mul]
        _ = (((det n A : ℚ))⁻¹ • (adjugate n A).map (fun x => (x : ℚ))) *
              (A.map (fun x => (x : ℚ)) * (Y - X)) := by
            rw [← hinv, Matrix.mul_assoc]
        _ = 0 := by rw [h, Matrix.mul_zero]
    exact sub_eq_zero.mp hz
  · intro hd
    by_cases hsol : ∃ X : Matrix (Fin n) (Fin 1) ℚ,
        A.map (fun x => (x : ℚ)) * X = B.map (fun x => (x : ℚ))
    · right
      obtain ⟨X, hX⟩ := hsol
      obtain ⟨D, hD, hAD⟩ := exists_nonzero_homogeneous_of_det_eq_zero n A hd
      refine ⟨X, X + D, ?_, hX, ?_⟩
      · intro h
        apply hD
        simpa using h
      · rw [Matrix.mul_add, hX, hAD, add_zero]
    · exact Or.inl hsol

end Det
