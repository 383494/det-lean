import DetLean.Chapter.«005_LinearSystems1»

/-!
# The Binet--Cauchy formula

The determinant of a product of rectangular matrices as a sum of products of
minors, two numerical examples, the full expansion of the determinant, the
sign rule for permuted columns, the determinant of a matrix with permuted
columns, the minor expansion over permutations, and a sum over distinct
indices.
-/

namespace Det

open Matrix

private lemma det_mul_square (n : ℕ) (B A : Matrix (Fin n) (Fin n) ℤ) :
    det n (B * A) = det n B * det n A := by
  have h1 : det n (B * A) = (B * A).det := det_eq_mathlib n _
  have h2 : det n B = B.det := det_eq_mathlib n _
  have h3 : det n A = A.det := det_eq_mathlib n _
  rw [h1, h2, h3]
  exact Matrix.det_mul B A

private lemma rank_map_rat_eq_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h : M.det ≠ 0) : (M.map (Int.castRingHom ℚ)).rank = n := by
  have hq : (M.map (Int.castRingHom ℚ)).det ≠ 0 := by
    intro hd
    apply h
    have hdet : (M.map (Int.castRingHom ℚ)).det = ((M.det : ℤ) : ℚ) := by
      rw [show M.map (Int.castRingHom ℚ) = (Int.castRingHom ℚ).mapMatrix M from rfl,
        ← RingHom.map_det (Int.castRingHom ℚ) M]
      rfl
    rw [hdet] at hd
    exact_mod_cast hd
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hq
  have h2 := hli.rank_matrix
  rwa [Fintype.card_fin] at h2

private lemma det_mul_rect_zero (m n : ℕ) (h : m < n) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin m) ℤ) : det n (B * A) = 0 := by
  have h1 : det n (B * A) = (B * A).det := det_eq_mathlib n _
  rw [h1]
  by_contra hne
  have hq := rank_map_rat_eq_of_det_ne_zero (B * A) hne
  have hmap : (B * A).map (Int.castRingHom ℚ)
      = B.map (Int.castRingHom ℚ) * A.map (Int.castRingHom ℚ) := Matrix.map_mul
  have h2 : (B.map (Int.castRingHom ℚ) * A.map (Int.castRingHom ℚ)).rank
      ≤ (A.map (Int.castRingHom ℚ)).rank := Matrix.rank_mul_le_right _ _
  have h3 : (A.map (Int.castRingHom ℚ)).rank ≤ m := Matrix.rank_le_height _
  rw [hmap] at hq
  rw [hq] at h2
  omega

private lemma det_mul_rect_expansion (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin m) ℤ) :
    det n (B * A) = ∑ g : Fin n → Fin m,
      (∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤˣ) : ℤ) * ∏ p, B (σ p) (g p)) * ∏ p, A (g p) p := by
  have hdet : det n (B * A)
      = ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤˣ) : ℤ) * ∏ i, (B * A) (σ i) i := by
    rw [show det n (B * A) = (B * A).det from det_eq_mathlib n _, Matrix.det_apply']
    rfl
  rw [hdet]
  have step : ∀ σ : Equiv.Perm (Fin n),
      ((σ.sign : ℤˣ) : ℤ) * ∏ i, (B * A) (σ i) i
        = ∑ g : Fin n → Fin m,
            ((σ.sign : ℤˣ) : ℤ) * (∏ p, B (σ p) (g p)) * ∏ p, A (g p) p := by
    intro σ
    rw [show (∏ i, (B * A) (σ i) i) = ∏ i, ∑ j, B (σ i) j * A j i from by
      apply Finset.prod_congr rfl
      intro i _
      rw [Matrix.mul_apply]]
    rw [Fintype.prod_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.sum_congr rfl (fun σ _ => step σ)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_mul]

private lemma sum_sign_prod_B (m n : ℕ) (B : Matrix (Fin n) (Fin m) ℤ)
    (J : {J : Finset (Fin m) // J.card = n}) (σ : Equiv.Perm (Fin n)) :
    (∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤˣ) : ℤ) *
        ∏ p, B (τ p) ((J.1.orderEmbOfFin J.2) (σ p)))
      = ((σ.sign : ℤˣ) : ℤ) *
        det n (submatrixSel n n B (fun i => i) (J.1.orderEmbOfFin J.2)) := by
  have hM : (∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤˣ) : ℤ) *
        ∏ p, B (τ p) ((J.1.orderEmbOfFin J.2) (σ p)))
      = (Matrix.of fun i j => B i ((J.1.orderEmbOfFin J.2) (σ j))).det := by
    rw [Matrix.det_apply']
    rfl
  rw [hM]
  have hsub : (Matrix.of fun i j => B i ((J.1.orderEmbOfFin J.2) (σ j)))
      = (submatrixSel n n B (fun i => i) (J.1.orderEmbOfFin J.2)).submatrix id σ := by
    ext i j
    rfl
  rw [hsub, Matrix.det_permute']
  congr 1
  exact (det_eq_mathlib n _).symm

private lemma sum_sign_prod_A (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (J : {J : Finset (Fin m) // J.card = n}) (σ : Equiv.Perm (Fin n)) :
    (∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤˣ) : ℤ) *
        ∏ p, A ((J.1.orderEmbOfFin J.2) (τ p)) (σ p))
      = ((σ.sign : ℤˣ) : ℤ) *
        det n (submatrixSel n n A (J.1.orderEmbOfFin J.2) (fun j => j)) := by
  have hM : (∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤˣ) : ℤ) *
        ∏ p, A ((J.1.orderEmbOfFin J.2) (τ p)) (σ p))
      = (Matrix.of fun i j => A ((J.1.orderEmbOfFin J.2) i) (σ j)).det := by
    rw [Matrix.det_apply']
    rfl
  rw [hM]
  have hsub : (Matrix.of fun i j => A ((J.1.orderEmbOfFin J.2) i) (σ j))
      = (submatrixSel n n A (J.1.orderEmbOfFin J.2) (fun j => j)).submatrix id σ := by
    ext i j
    rfl
  rw [hsub, Matrix.det_permute']
  congr 1
  exact (det_eq_mathlib n _).symm

/-! ## 8.1 The Binet--Cauchy formula -/

/- Helper for Binet--Cauchy index enumeration. -/
private lemma image_perm_orderEmbOfFin {m n : ℕ} (J : Finset (Fin m)) (hJ : J.card = n)
    (σ : Equiv.Perm (Fin n)) :
    Finset.univ.image (fun p => J.orderEmbOfFin hJ (σ p)) = J := by
  rw [show (fun p => J.orderEmbOfFin hJ (σ p)) = (J.orderEmbOfFin hJ : Fin n → Fin m) ∘ σ from rfl]
  rw [← Finset.image_image]
  rw [show Finset.univ.image σ = (Finset.univ : Finset (Fin n)) from by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨σ.symm x, by simp⟩⟩]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    exact Finset.orderEmbOfFin_mem J hJ p
  · intro hx
    exact ⟨(J.orderIsoOfFin hJ).symm ⟨x, hx⟩, by
      show ((J.orderIsoOfFin hJ) ((J.orderIsoOfFin hJ).symm ⟨x, hx⟩) : Fin m) = x
      rw [OrderIso.apply_symm_apply]⟩

private lemma sum_over_distinct_indices_aux {m n : ℕ} (f : (Fin n → Fin m) → ℤ)
    (hf : ∀ k : Fin n → Fin m, ¬ Function.Injective k → f k = 0) :
    (∑ k : Fin n → Fin m, f k) =
        ∑ k : {k : Fin n → Fin m // Function.Injective k}, f k.1 ∧
      (∑ k : {k : Fin n → Fin m // Function.Injective k}, f k.1) =
        ∑ J : {J : Finset (Fin m) // J.card = n},
          ∑ σ : Equiv.Perm (Fin n), f (fun p => J.1.orderEmbOfFin J.2 (σ p)) := by
  have h1 : (∑ k : Fin n → Fin m, f k)
      = ∑ k ∈ (Finset.univ : Finset (Fin n → Fin m)).filter (fun k => Function.Injective k), f k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : Function.Injective k
    · simp [h]
    · simp [h, hf k h]
  let g : {k : Fin n → Fin m // Function.Injective k} → {J : Finset (Fin m) // J.card = n} :=
    fun k => ⟨Finset.univ.image k.1, by
      rw [Finset.card_image_of_injective _ k.2, Finset.card_univ, Fintype.card_fin]⟩
  have hstep : ∀ J : {J : Finset (Fin m) // J.card = n},
      (∑ σ : Equiv.Perm (Fin n), f (fun p => J.1.orderEmbOfFin J.2 (σ p)))
        = ∑ k ∈ (Finset.univ.filter (fun k => g k = J)), f k.1 := by
    intro J
    refine Finset.sum_bij
      (fun (σ : Equiv.Perm (Fin n)) _ =>
        (⟨fun p => J.1.orderEmbOfFin J.2 (σ p),
          (J.1.orderEmbOfFin J.2).injective.comp σ.injective⟩ :
            {k : Fin n → Fin m // Function.Injective k}))
      ?_ ?_ ?_ ?_
    · intro σ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      apply Subtype.ext
      exact image_perm_orderEmbOfFin J.1 J.2 σ
    · intro σ _ τ _ h
      apply Equiv.ext
      intro p
      exact (J.1.orderEmbOfFin J.2).injective (congrFun (congrArg Subtype.val h) p)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk' : ∀ p, k.1 p ∈ J.1 := by
        intro p
        rw [← congrArg Subtype.val hk]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
      let e : Fin n ≃ J.1 := Equiv.ofBijective (fun p => (⟨k.1 p, hk' p⟩ : J.1))
        ⟨fun p q h => k.2 (Subtype.ext_iff.mp h),
         fun x => by
           obtain ⟨x, hx⟩ := x
           rw [show J.1 = Finset.univ.image k.1 from (congrArg Subtype.val hk).symm] at hx
           obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
           exact ⟨p, rfl⟩⟩
      refine ⟨e.trans (J.1.orderIsoOfFin J.2).symm.toEquiv, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      funext p
      show (J.1.orderEmbOfFin J.2) ((e.trans (J.1.orderIsoOfFin J.2).symm.toEquiv) p) = k.1 p
      rw [show (J.1.orderEmbOfFin J.2) = (fun i => ((J.1.orderIsoOfFin J.2) i : Fin m)) from rfl]
      show ((J.1.orderIsoOfFin J.2) ((J.1.orderIsoOfFin J.2).symm (e p)) : Fin m) = k.1 p
      rw [OrderIso.apply_symm_apply]
      rfl
    · intro σ _
      rfl
  constructor
  · rw [h1]
    refine Finset.sum_bij (fun a ha => ⟨a, ?_⟩) ?_ ?_ ?_ ?_
    · simp at ha
      exact ha
    · intro a ha
      simp
    · intro a1 ha1 a2 ha2 h
      exact Subtype.mk.injEq .. ▸ h
    · intro b _
      exact ⟨b.1, by simp [b.2], Subtype.ext rfl⟩
    · intro a _
      rfl
  · rw [Finset.sum_congr rfl (fun J _ => hstep J)]
    exact (Finset.sum_fiberwise (s := Finset.univ) g (fun k => f k.1)).symm

private lemma det_mul_rect_sum (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin m) ℤ) :
    det n (B * A) =
      ∑ J : {J : Finset (Fin m) // J.card = n},
        det n (submatrixSel n n B (fun i => i) (J.1.orderEmbOfFin J.2)) *
          det n (submatrixSel n n A (J.1.orderEmbOfFin J.2) (fun j => j)) := by
  have hexp := det_mul_rect_expansion m n A B
  rw [hexp]
  have hf : ∀ g : Fin n → Fin m, ¬ Function.Injective g →
      (∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤˣ) : ℤ) * ∏ p, B (σ p) (g p)) * ∏ p, A (g p) p = 0 := by
    intro g hg
    have hdet : (∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤˣ) : ℤ) * ∏ p, B (σ p) (g p))
        = (Matrix.of fun i j => B i (g j)).det := by
      rw [Matrix.det_apply']
      rfl
    rw [hdet]
    obtain ⟨p, q, hgpq, hpq⟩ := Function.not_injective_iff.mp hg
    rw [Matrix.det_zero_of_column_eq (i := p) (j := q) hpq (fun i => by
      simp only [Matrix.of_apply]
      rw [hgpq])]
    exact zero_mul _
  have hsplit := sum_over_distinct_indices_aux
    (fun g => (∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤˣ) : ℤ) * ∏ p, B (σ p) (g p)) * ∏ p, A (g p) p) hf
  rw [hsplit.1, hsplit.2]
  apply Finset.sum_congr rfl
  intro J _
  have hperm : ∀ σ : Equiv.Perm (Fin n),
      ((∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤˣ) : ℤ) *
          ∏ p, B (τ p) ((J.1.orderEmbOfFin J.2) (σ p))))
        * (∏ p, A ((J.1.orderEmbOfFin J.2) (σ p)) p)
      = ((σ.sign : ℤˣ) : ℤ) * det n (submatrixSel n n B (fun i => i) (J.1.orderEmbOfFin J.2))
        * (∏ p, A ((J.1.orderEmbOfFin J.2) (σ p)) p) := by
    intro σ
    rw [sum_sign_prod_B]
  rw [Finset.sum_congr rfl (fun σ _ => hperm σ)]
  have hfac : (∑ σ : Equiv.Perm (Fin n),
        ((σ.sign : ℤˣ) : ℤ) * det n (submatrixSel n n B (fun i => i) (J.1.orderEmbOfFin J.2))
          * (∏ p, A ((J.1.orderEmbOfFin J.2) (σ p)) p))
      = det n (submatrixSel n n B (fun i => i) (J.1.orderEmbOfFin J.2))
        * (∑ σ : Equiv.Perm (Fin n),
            ((σ.sign : ℤˣ) : ℤ) * ∏ p, A ((J.1.orderEmbOfFin J.2) (σ p)) p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  rw [hfac]
  have hAid : (∑ σ : Equiv.Perm (Fin n),
        ((σ.sign : ℤˣ) : ℤ) * ∏ p, A ((J.1.orderEmbOfFin J.2) (σ p)) p)
      = det n (submatrixSel n n A (J.1.orderEmbOfFin J.2) (fun j => j)) := by
    have h := sum_sign_prod_A m n A J (1 : Equiv.Perm (Fin n))
    simpa using h
  rw [hAid]

/-- 8.1 Theorem (Binet--Cauchy): for `A` of size `m × n` and `B` of size
`n × m`:
(1) if `n > m`, then `det (B A) = 0`;
(2) if `n ≤ m`, then
`det (B A) = ∑_{j₁ < ⋯ < jₙ} det (B{1,…,n}{j₁,…,jₙ}) det (A{j₁,…,jₙ}{1,…,n})`;
in particular `det (B A) = det B det A` when `n = m`. -/
theorem binetCauchy (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin m) ℤ) :
    (m < n → det n (B * A) = 0) ∧
      (n ≤ m → det n (B * A) =
        ∑ J : {J : Finset (Fin m) // J.card = n},
          det n (submatrixSel n n B (fun i => i) (J.1.orderEmbOfFin J.2)) *
            det n (submatrixSel n n A (J.1.orderEmbOfFin J.2) (fun j => j))) ∧
      (∀ (h : m = n),
        det n (B * A) = det n (h ▸ B) * det n (h ▸ A)) := by
  refine ⟨fun h => det_mul_rect_zero m n h A B, fun _ => det_mul_rect_sum m n A B, ?_⟩
  intro h
  cases h
  exact det_mul_square _ B A

/-! ## 8.2 A numerical example -/

/-- 8.2 Example: for `A = [[1,3,5],[2,4,6]]` and `B = [[7,10],[8,11],[9,12]]`,
`det (A B) = 36` while `det (B A) = 0`, and the Binet--Cauchy sum over the
`2`-subsets reproduces `det (A B) = 36`. -/
theorem example_binetCauchy :
    let A : Matrix (Fin 2) (Fin 3) ℤ := !![1, 3, 5; 2, 4, 6]
    let B : Matrix (Fin 3) (Fin 2) ℤ := !![7, 10; 8, 11; 9, 12]
    det 2 (A * B) = 36 ∧ det 3 (B * A) = 0 ∧
      (∑ J : {J : Finset (Fin 3) // J.card = 2},
        det 2 (submatrixSel 2 2 A (fun i => i) (J.1.orderEmbOfFin J.2)) *
          det 2 (submatrixSel 2 2 B (J.1.orderEmbOfFin J.2) (fun j => j))) = 36 := by
  dsimp only
  native_decide

/-! ## 8.3 Non-commuting matrices with equal determinants -/

/-- 8.3 Example: for `A = [[3,2],[10,7]]` and `B = [[5,4],[11,9]]`, `A B ≠ B A`
but `det (A B) = 1 = det (B A)`, since `det (A B) = det A det B = det (B A)`. -/
theorem example_determinants_equal :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![3, 2; 10, 7]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![5, 4; 11, 9]
    A * B ≠ B * A ∧ det 2 (A * B) = 1 ∧ det 2 (B * A) = 1 ∧
      det 2 (A * B) = det 2 A * det 2 B ∧ det 2 (B * A) = det 2 B * det 2 A := by
  dsimp only
  decide +kernel

/-! ## 8.4 The full expansion -/

/-- 8.4 Theorem (full expansion): for distinct `j₁, …, jₙ`,
`det A = ∑_{i₁,…,iₙ distinct} s(i₁,…,iₙ) s(j₁,…,jₙ) [A]_{i₁,j₁} ⋯ [A]_{iₙ,jₙ}`. -/
theorem fullExpansionDistinct (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (j : Fin n → Fin n) (hj : Function.Injective j) :
    det n A = ∑ σ : Equiv.Perm (Fin n),
      s (List.ofFn fun p => ((σ p : Fin n) : ℤ)) * s (List.ofFn fun p => ((j p : Fin n) : ℤ)) *
        ∏ p : Fin n, A (σ p) (j p) :=
  (fullExpansion n hn A j hj).1

/-- 8.4 Theorem (full expansion, special case): with `j_p = p` and
`s(1,…,n) = 1`, `det A = ∑ s(i₁,…,iₙ) [A]_{i₁,1} ⋯ [A]_{iₙ,n}`. -/
theorem fullExpansionDistinct_special (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    det n A = ∑ σ : Equiv.Perm (Fin n),
      s (List.ofFn fun p => ((σ p : Fin n) : ℤ)) * ∏ p : Fin n, A (σ p) p :=
  (fullExpansion n hn A id Function.injective_id).2

/-! ## 8.5 The sign rule for permuted columns -/

/-- 8.5 Theorem (column swap and sign): if `A = [a₁, …, aₙ]` and `ℓ₁, …, ℓₙ`
are distinct, then `det [a_{ℓ₁}, …, a_{ℓₙ}] = s(ℓ₁, …, ℓₙ) det A`. -/
theorem columnSwapSign (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (ℓ : Fin n → Fin n)
    (hℓ : Function.Injective ℓ) :
    det n (fromColumns n n (fun j => col (Fin n) (Fin n) A (ℓ j)))
      = s (List.ofFn fun j => ((ℓ j : Fin n) : ℤ)) * det n A :=
  columnSwap n A ℓ hℓ

private lemma sgn_sub_eq_sgn_sub {a b c d : ℤ} (h : a < b ↔ c < d) (h' : b < a ↔ d < c) :
    sgn (a - b) = sgn (c - d) := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · rw [sgn_eq_neg_one_of_neg (by omega), sgn_eq_neg_one_of_neg (by omega)]
  · rw [sgn_eq_zero_of_eq_zero (by omega), sgn_eq_zero_of_eq_zero (by omega)]
  · rw [sgn_eq_one_of_pos (by omega), sgn_eq_one_of_pos (by omega)]

private lemma s_map_strictMono_fin {n m : ℕ} (l : List (Fin n)) (g : Fin n → Fin m)
    (hg : StrictMono g) :
    s (l.map fun i => ((g i : Fin m) : ℤ)) = s (l.map fun i => ((i : Fin n) : ℤ)) := by
  induction l using List.reverseRecOn with
  | nil => simp [s]
  | append_singleton c x ih =>
    rw [List.map_append, List.map_append]
    simp only [List.map_singleton, List.singleton_append]
    rw [s_append_singleton, s_append_singleton, ih]
    congr 1
    rw [List.map_map, List.map_map]
    congr 2
    ext y
    apply sgn_sub_eq_sgn_sub
    · change ((g x : Fin m) : ℤ) < ((g y : Fin m) : ℤ) ↔ ((x : Fin n) : ℤ) < ((y : Fin n) : ℤ)
      have h := hg.lt_iff_lt (a := x) (b := y)
      rw [Fin.lt_def, Fin.lt_def] at h
      constructor
      · intro hh
        exact_mod_cast h.mp (by exact_mod_cast hh)
      · intro hh
        exact_mod_cast h.mpr (by exact_mod_cast hh)
    · change ((g y : Fin m) : ℤ) < ((g x : Fin m) : ℤ) ↔ ((y : Fin n) : ℤ) < ((x : Fin n) : ℤ)
      have h := hg.lt_iff_lt (a := y) (b := x)
      rw [Fin.lt_def, Fin.lt_def] at h
      constructor
      · intro hh
        exact_mod_cast h.mp (by exact_mod_cast hh)
      · intro hh
        exact_mod_cast h.mpr (by exact_mod_cast hh)

/-! ## 8.6 Determinants with permuted columns -/

/-- 8.6 Theorem: for an `n × m` matrix `C` (`m ≥ n`) with distinct chosen
columns `k₁, …, kₙ` and `j₁, …, jₙ` their increasing rearrangement,
`det [c_{k₁}, …, c_{kₙ}] = s(k₁, …, kₙ) det [c_{j₁}, …, c_{jₙ}]`. -/
theorem det_permuted_columns (n m : ℕ) (C : Matrix (Fin n) (Fin m) ℤ)
    (k : Fin n → Fin m) (hk : Function.Injective k) :
    let J : Finset (Fin m) := Finset.univ.image k
    let hJ : J.card = n := by
      rw [Finset.card_image_of_injective _ hk, Finset.card_univ, Fintype.card_fin]
    det n (submatrixSel n n C (fun i => i) k)
      = s (List.ofFn fun p => ((k p : Fin m) : ℤ)) *
          det n (submatrixSel n n C (fun i => i) (J.orderEmbOfFin hJ)) := by
  dsimp only
  let J : Finset (Fin m) := Finset.univ.image k
  have hJ : J.card = n := by
    rw [Finset.card_image_of_injective _ hk, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃ J := Equiv.ofBijective (fun p => (⟨k p, by simp [J]⟩ : J))
    ⟨fun p q h => hk (Subtype.ext_iff.mp h),
     fun x => by
       obtain ⟨x, hx⟩ := x
       rw [show J = Finset.univ.image k from rfl] at hx
       obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
       exact ⟨p, rfl⟩⟩
  let σ : Equiv.Perm (Fin n) := e.trans (J.orderIsoOfFin hJ).symm.toEquiv
  have hk' : k = fun p => (J.orderEmbOfFin hJ) (σ p) := by
    funext p
    exact (congrArg Subtype.val (OrderIso.apply_symm_apply (J.orderIsoOfFin hJ) (e p))).symm
  have hsub : submatrixSel n n C (fun i => i) k
      = (submatrixSel n n C (fun i => i) (J.orderEmbOfFin hJ)).submatrix id σ := by
    ext i j
    simp only [submatrixSel, Matrix.submatrix_apply, id]
    rw [hk']
  rw [hsub]
  have hdet : det n ((submatrixSel n n C (fun i => i) (J.orderEmbOfFin hJ)).submatrix id σ)
      = (σ.sign : ℤ) * det n (submatrixSel n n C (fun i => i) (J.orderEmbOfFin hJ)) := by
    have h1 : ((submatrixSel n n C (fun i => i) (J.orderEmbOfFin hJ)).submatrix id σ).det
        = (↑↑(Equiv.Perm.sign σ) : ℤ) * (submatrixSel n n C (fun i => i) (J.orderEmbOfFin hJ)).det :=
      Matrix.det_permute' σ _
    have h2 : det n ((submatrixSel n n C (fun i => i) (J.orderEmbOfFin hJ)).submatrix id σ)
        = ((submatrixSel n n C (fun i => i) (J.orderEmbOfFin hJ)).submatrix id σ).det :=
      det_eq_mathlib n _
    have h3 : det n (submatrixSel n n C (fun i => i) (J.orderEmbOfFin hJ))
        = (submatrixSel n n C (fun i => i) (J.orderEmbOfFin hJ)).det :=
      det_eq_mathlib n _
    rw [h2, h1, h3]
  rw [hdet]
  have hs : s (List.ofFn fun i => ((σ i : Fin n) : ℤ))
      = s (List.ofFn fun p => ((k p : Fin m) : ℤ)) := by
    rw [hk']
    have h := s_map_strictMono_fin (List.ofFn σ) (J.orderEmbOfFin hJ)
      (J.orderEmbOfFin hJ).strictMono
    rw [List.map_ofFn, List.map_ofFn] at h
    exact h.symm
  rw [show ((σ.sign : ℤ)) = permSign n σ from rfl, permSign_eq_s, hs]

/-! ## 8.7 Minor expansion over permutations -/

/-- 8.7 Theorem: for `D` of size `m × n` (`m ≥ n`) and `i₁ < ⋯ < iₙ`,
`det (D{i₁,…,iₙ}{1,…,n}) = ∑_k s(k₁,…,kₙ) [D]_{k₁,1} ⋯ [D]_{kₙ,n}`, summed
over the permutations `k` of `i₁, …, iₙ`. -/
theorem det_minor_permutations (n m : ℕ) (D : Matrix (Fin m) (Fin n) ℤ)
    (I : Finset (Fin m)) (hI : I.card = n) :
    det n (submatrixSel n n D (I.orderEmbOfFin hI) (fun j => j))
      = ∑ σ : Equiv.Perm (Fin n),
          s (List.ofFn fun p => ((I.orderEmbOfFin hI (σ p) : Fin m) : ℤ)) *
            ∏ p : Fin n, D (I.orderEmbOfFin hI (σ p)) p := by
  show detRec n (fun a b => D (I.orderEmbOfFin hI a) b) = _
  rw [det_eq_zigzag]
  unfold detZigzag
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [show (σ.sign : ℤ) = permSign n σ from rfl, permSign_eq_s]
  have h := s_map_strictMono_fin (List.ofFn σ) (I.orderEmbOfFin hI)
    (I.orderEmbOfFin hI).strictMono
  rw [List.map_ofFn, List.map_ofFn] at h
  exact h.symm

/-! ## 8.8 Sums over distinct indices -/

/-- 8.8 Theorem: if `f(k₁, …, kₙ) = 0` whenever two indices coincide, then
`∑_{k₁,…,kₙ} f = ∑_{distinct k} f
 = ∑_{j₁ < ⋯ < jₙ} ∑_{k permutation of j} f(k₁, …, kₙ)`. -/
theorem sum_over_distinct_indices {m n : ℕ} (f : (Fin n → Fin m) → ℤ)
    (hf : ∀ k : Fin n → Fin m, ¬ Function.Injective k → f k = 0) :
    (∑ k : Fin n → Fin m, f k) =
        ∑ k : {k : Fin n → Fin m // Function.Injective k}, f k.1 ∧
      (∑ k : {k : Fin n → Fin m // Function.Injective k}, f k.1) =
        ∑ J : {J : Finset (Fin m) // J.card = n},
          ∑ σ : Equiv.Perm (Fin n), f (fun p => J.1.orderEmbOfFin J.2 (σ p)) := by
  have h := sum_over_distinct_indices_aux f hf
  exact ⟨h.1, h.2⟩

end Det
