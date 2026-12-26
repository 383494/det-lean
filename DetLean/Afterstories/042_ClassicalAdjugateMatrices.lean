import DetLean.Prelude
import DetLean.Matrix.Basic
import DetLean.Determinant.Definition
import DetLean.Afterstories.«061_CauchyBinetAndPermutationSigns»
import Mathlib.Tactic

/-!
# Properties of the classical adjugate

Cancellation laws for addition and multiplication, the transpose and scaling
behaviour of the adjugate, a formula for minors of the adjugate, and block
multiplication of matrices.
-/

namespace Det

open Matrix

/-! ## Cancellation laws -/

/-- 1. Theorem: for numbers `x, y, z`, if `x + y = x + z` or `y + x = z + x`, then `y = z`. -/
theorem add_cancel (x y z : ℤ) : x + y = x + z ∨ y + x = z + x → y = z := by
  rintro (h | h) <;> omega

/-- 2. Theorem: for matrices `A, B, C`, if `A + B = A + C` or `B + A = C + A`, then `B = C`. -/
theorem matrix_add_cancel {m n : Type*} (A B C : Matrix m n ℤ) :
    A + B = A + C ∨ B + A = C + A → B = C := by
  rintro (h | h) <;> ext i j <;> simpa using congrFun (congrFun h i) j

/-- 3. Theorem: for numbers `x, y, z` with `x ≠ 0`, if `xy = xz` or `yx = zx`, then `y = z`. -/
theorem mul_cancel_of_ne_zero (x y z : ℤ) (hx : x ≠ 0) :
    x * y = x * z ∨ y * x = z * x → y = z := by
  rintro (h | h)
  · exact mul_left_cancel₀ hx h
  · exact mul_right_cancel₀ hx h

/-- 4. Theorem: for matrices `A, B` and a number `x ≠ 0`, if `xA = xB`, then `A = B`. -/
theorem matrix_smul_cancel {m n : Type*} (x : ℤ) (hx : x ≠ 0)
    (A B : Matrix m n ℤ) : x • A = x • B → A = B := by
  intro h
  ext i j
  have := congrFun (congrFun h i) j
  simp only [smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hx this

/-- 5. Theorem: if `A` is an `n`-square matrix with `det A ≠ 0`, then `AB = AC` implies
`B = C` (for `n × m` matrices `B, C`), and `FA = GA` implies `F = G` (for `m × n`
matrices `F, G`). -/
theorem matrix_mul_cancel_of_det_ne_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) (B C : Matrix (Fin n) (Fin m) ℤ)
    (F G : Matrix (Fin m) (Fin n) ℤ) :
    (A * B = A * C → B = C) ∧ (F * A = G * A → F = G) := by
  have cancel : ∀ {m n : Type} (x : ℤ), x ≠ 0 → ∀ A B : Matrix m n ℤ, x • A = x • B → A = B := by
    intro m n x hx A B h
    ext i j
    have := congrFun (congrFun h i) j
    simp only [smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hx this
  constructor
  · intro h
    have h1 := congrArg (fun M => A.adjugate * M) h
    simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h1
    exact cancel A.det hA B C h1
  · intro h
    have h1 := congrArg (fun M => M * A.adjugate) h
    simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h1
    exact cancel A.det hA F G h1

/-- If `x` is in the kernel of `A`, and some square submatrix of `A` (given by an
increasing selection `i` of rows) is invertible, then `x = 0`. -/
private theorem mulVec_eq_zero_of_submatrix_det_ne_zero {s n : ℕ}
    (A : Matrix (Fin s) (Fin n) ℤ) (i : Fin n → Fin s)
    (hA : (A.submatrix i id).det ≠ 0) (x : Fin n → ℤ) :
    A *ᵥ x = 0 → x = 0 := by
  intro hx
  have h1 : (A.submatrix i id) *ᵥ x = 0 := by
    ext p
    simpa [submatrix] using congrFun hx (i p)
  have h2 : (A.submatrix i id).adjugate *ᵥ ((A.submatrix i id) *ᵥ x) = 0 := by rw [h1, mulVec_zero]
  rw [mulVec_mulVec, Matrix.adjugate_mul] at h2
  have h3 : (A.submatrix i id).det • x = 0 := by
    rwa [smul_mulVec_assoc, Matrix.one_mulVec] at h2
  funext k
  have := congrFun h3 k
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hA

/-- 6. Theorem: generalization of (5). If `A` is `s × n` and has an `n`-square submatrix
`L = A[i₁,…,iₙ | 1,…,n]` of nonzero determinant, then `AB = AC` implies `B = C`;
similarly, if `H` is `n × t` with an `n`-square submatrix `K = H[1,…,n | j₁,…,jₙ]` of
nonzero determinant, then `FH = GH` implies `F = G`. -/
theorem matrix_mul_cancel_of_submatrix_det_ne_zero {s n m₁ m₂ t : ℕ}
    (A : Matrix (Fin s) (Fin n) ℤ) (i : Fin n → Fin s) (hi : StrictMono i)
    (hA : (A.submatrix i id).det ≠ 0)
    (B C : Matrix (Fin n) (Fin m₁) ℤ)
    (H : Matrix (Fin n) (Fin t) ℤ) (j : Fin n → Fin t) (hj : StrictMono j)
    (hH : (H.submatrix id j).det ≠ 0)
    (F G : Matrix (Fin m₂) (Fin n) ℤ) :
    (A * B = A * C → B = C) ∧ (F * H = G * H → F = G) := by
  constructor
  · intro h
    have h' : A * (B - C) = 0 := by rw [Matrix.mul_sub, h, sub_self]
    ext k l
    have hcol : A *ᵥ ((B - C) *ᵥ Pi.single l 1) = 0 := by
      rw [mulVec_mulVec, h', zero_mulVec]
    have key := mulVec_eq_zero_of_submatrix_det_ne_zero A i hA _ hcol
    have h2 := congrFun key k
    simp only [Pi.sub_apply, mulVec, dotProduct, Pi.single_apply] at h2
    rw [Finset.sum_eq_single l] at h2
    · have h3 : B k l - C k l = 0 := by simpa using h2
      exact sub_eq_zero.mp h3
    · intro b _ hb
      simp [hb]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  · intro h
    have h' : (F - G) * H = 0 := by rw [Matrix.sub_mul, h, sub_self]
    have hT : Hᵀ * (F - G)ᵀ = 0 := by rw [← Matrix.transpose_mul, h', Matrix.transpose_zero]
    have hdet : (Hᵀ.submatrix j id).det ≠ 0 := by
      rwa [← Matrix.det_transpose, Matrix.transpose_submatrix]
    ext k l
    have hcol : Hᵀ *ᵥ ((F - G)ᵀ *ᵥ Pi.single k 1) = 0 := by
      rw [mulVec_mulVec, hT, zero_mulVec]
    have key := mulVec_eq_zero_of_submatrix_det_ne_zero Hᵀ j hdet _ hcol
    have h2 := congrFun key l
    simp only [mulVec, dotProduct, Pi.single_apply] at h2
    rw [Finset.sum_eq_single k] at h2
    · have h3 : F k l - G k l = 0 := by simpa [Matrix.transpose_apply] using h2
      exact sub_eq_zero.mp h3
    · intro b _ hb
      simp [hb]
    · intro hk
      exact absurd (Finset.mem_univ k) hk


/-- Cardinality of the complement of a finset of a finite type. -/
private theorem card_compl {n : ℕ} (I : Finset (Fin n)) : (Finset.univ \ I).card = n - I.card := by
  rw [Finset.card_sdiff (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]

private lemma orderEmb_image_succAbove {m : ℕ} (p : Fin (m+1))
    (h : (Finset.image p.succAbove (Finset.univ : Finset (Fin m))).card = m) :
    (Finset.image p.succAbove (Finset.univ : Finset (Fin m))).orderEmbOfFin h = p.succAbove :=
  (Finset.orderEmbOfFin_unique h
    (fun y => Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩) (Fin.strictMono_succAbove p)).symm

private lemma compl_singleton_eq_image_succAbove {m : ℕ} (p : Fin (m+1)) :
    Finset.univ \ {p} = Finset.image p.succAbove (Finset.univ : Finset (Fin m)) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun hx => Fin.exists_succAbove_eq hx, fun ⟨y, hy⟩ => by rw [← hy]; exact Fin.succAbove_ne _ _⟩
private lemma adjugate_submatrix_succAbove_succAbove_det {m : ℕ} (A : Matrix (Fin (m+2)) (Fin (m+2)) ℤ)
    (u v : Fin (m+2)) :
    ((adjugate (m+2) A).submatrix v.succAbove u.succAbove).det =
      (-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * A.det ^ ((m+2) - 2) * A u v := by
  have h1 : (-1 : ℤ) ^ ((v : ℕ) + (u : ℕ)) *
      ((A.adjugate).submatrix v.succAbove u.succAbove).det = A.det ^ ((m+2) - 2) * A u v := by
    have h := Matrix.adjugate_adjugate A (by simp : Fintype.card (Fin (m+2)) ≠ 1)
    have h2 : A.adjugate.adjugate u v = A.det ^ ((m+2) - 2) * A u v := by
      rw [h]; simp [smul_apply, smul_eq_mul]
    rw [← h2, Matrix.adjugate_fin_succ_eq_det_submatrix A.adjugate u v]
  have hsign : (-1 : ℤ) ^ ((v : ℕ) + (u : ℕ)) * (-1 : ℤ) ^ ((v : ℕ) + (u : ℕ)) = 1 := by
    rw [← pow_add]
    have : (-1 : ℤ) ^ (((v : ℕ) + (u : ℕ)) + ((v : ℕ) + (u : ℕ))) =
        ((-1 : ℤ) ^ 2) ^ ((v : ℕ) + (u : ℕ)) := by
      rw [← pow_mul]; congr 1; ring
    rw [this]; norm_num
  have h3 : (-1 : ℤ) ^ ((v : ℕ) + (u : ℕ)) *
      ((-1 : ℤ) ^ ((v : ℕ) + (u : ℕ)) * ((A.adjugate).submatrix v.succAbove u.succAbove).det) =
      ((A.adjugate).submatrix v.succAbove u.succAbove).det := by
    rw [← mul_assoc, hsign, one_mul]
  rw [show adjugate (m+2) A = A.adjugate from rfl, ← h3, h1]
  rw [show (u : ℕ) + (v : ℕ) = (v : ℕ) + (u : ℕ) from Nat.add_comm _ _]
  ring


-- orderEmbOfFin of the complement at the single index equals the missing element
private lemma orderEmbOfFin_compl_eq {m : ℕ} (j : Fin (m+1) → Fin (m+2)) (hj : StrictMono j)
    (v : Fin (m+2)) (hv : v ∉ Finset.image j Finset.univ) (x : Fin ((m+2) - (m+1))) :
    (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
      (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
        Fintype.card_fin]) x = v := by
  have hs : (Finset.univ \ Finset.image j Finset.univ : Finset (Fin (m+2))) = {v} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
    intro y hy
    rw [Finset.mem_sdiff] at hy
    by_contra h
    have hcard : (Finset.univ \ Finset.image j Finset.univ : Finset (Fin (m+2))).card = 1 := by
      rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ, Fintype.card_fin]
      omega
    have hsub : ({v, y} : Finset (Fin (m+2))) ⊆ Finset.univ \ Finset.image j Finset.univ := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy.2⟩
    have h2 : ({v, y} : Finset (Fin (m+2))).card = 2 := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr (Ne.symm h)), Finset.card_singleton]
    have := Finset.card_le_card hsub
    rw [hcard, h2] at this
    omega
  have hmem := Finset.orderEmbOfFin_mem (Finset.univ \ Finset.image j Finset.univ)
    (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
      Fintype.card_fin]) x
  have hmem' : ((Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
      (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
        Fintype.card_fin]) x : Fin (m+2)) ∈ ({v} : Finset (Fin (m+2))) := hs ▸ hmem
  exact Finset.mem_singleton.mp hmem'


private lemma orderEmbOfFin_compl_succAbove {m : ℕ} (u : Fin (m+1)) :
    ((Finset.univ \ Finset.image u.succAbove Finset.univ : Finset (Fin (m+1))).orderEmbOfFin
      (by rw [card_compl, Finset.card_image_of_injective _ (Fin.strictMono_succAbove u).injective,
        Finset.card_univ, Fintype.card_fin]) : Fin ((m+1) - m) → Fin (m+1))
      (⟨0, by omega⟩ : Fin ((m+1) - m)) = u := by
  have h2 : (Finset.univ \ Finset.image u.succAbove Finset.univ : Finset (Fin (m+1))).card = 1 := by
    rw [card_compl, Finset.card_image_of_injective _ (Fin.strictMono_succAbove u).injective,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hsub : Subsingleton (Fin ((m+1) - m)) := by
    have h1 : (m+1) - m = 1 := by omega
    rw [h1]
    infer_instance
  have huniq := Finset.orderEmbOfFin_unique
    (s := Finset.univ \ Finset.image u.succAbove Finset.univ)
    (h := by rw [card_compl, Finset.card_image_of_injective _ (Fin.strictMono_succAbove u).injective,
        Finset.card_univ, Fintype.card_fin])
    (f := fun _ : Fin ((m+1) - m) => u)
    (fun _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      intro h
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h
      exact Fin.succAbove_ne u y hy⟩)
    (fun a b hab => absurd (hsub.elim a b ▸ hab) (lt_irrefl _))
  exact (congrFun huniq ⟨0, by omega⟩).symm


private lemma sum_succAbove_eq {m : ℕ} (u : Fin (m+1)) :
    (∑ p : Fin m, (((u.succAbove p : Fin (m+1)) : ℕ))) =
    (∑ p : Fin (m+1), ((p : Fin (m+1)) : ℕ)) - (u : ℕ) := by
  have himg : Finset.image u.succAbove (Finset.univ : Finset (Fin m)) = Finset.univ \ {u} := by
    ext x
    rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨Finset.mem_univ _, Fin.succAbove_ne u y⟩
    · rintro ⟨-, hx⟩
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hx
      exact ⟨z, Finset.mem_univ _, hz⟩
  have h1 : (∑ p : Fin m, (((u.succAbove p : Fin (m+1)) : ℕ))) =
      ∑ x ∈ (Finset.image u.succAbove (Finset.univ : Finset (Fin m))), ((x : Fin (m+1)) : ℕ) := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Fin.succAbove_right_injective hab
  rw [h1, himg]
  have h := Finset.sum_sdiff (Finset.subset_univ ({u} : Finset (Fin (m+1))))
      (f := fun x : Fin (m+1) => ((x : Fin (m+1)) : ℕ))
  have h2 : (∑ x ∈ ({u} : Finset (Fin (m+1))), ((x : Fin (m+1)) : ℕ)) = (u : ℕ) := by simp
  simp only [h2] at h
  omega


-- parity helper
private lemma neg_one_pow_eq_of_even {a b : ℕ} (h : (a + b) % 2 = 0) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have h' : a % 2 = b % 2 := by omega
  conv_lhs => rw [← Nat.div_add_mod a 2]
  conv_rhs => rw [← Nat.div_add_mod b 2]
  rw [h', pow_add, pow_add, pow_mul, pow_mul]
  norm_num


-- The parity identity used in the k = n - 1 case.
private lemma neg_one_pow_sum_succAbove {m' : ℕ} (u v : Fin (m'+2)) :
    (-1 : ℤ) ^ (∑ p : Fin (m'+1), (((v.succAbove p : Fin (m'+2)) : ℕ) +
      (((u.succAbove p : Fin (m'+2)) : ℕ)))) = (-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) := by
  apply neg_one_pow_eq_of_even
  rw [Finset.sum_add_distrib]
  have h1 := sum_succAbove_eq v
  have h2 := sum_succAbove_eq u
  have heven : (∑ p : Fin (m'+2), ((p : Fin (m'+2)) : ℕ)) * 2 = (m'+2)*(m'+2-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) (m'+2)]
    exact Finset.sum_range_id_mul_two (m'+2)
  have h5 : m' + 2 - 1 = m' + 1 := by omega
  rw [h5] at heven
  have hkey : (∑ p : Fin (m'+1), (((v.succAbove p : Fin (m'+2)) : ℕ) +
      (((u.succAbove p : Fin (m'+2)) : ℕ)))) + ((u : ℕ) + (v : ℕ)) =
      2 * (∑ p : Fin (m'+2), ((p : Fin (m'+2)) : ℕ)) := by
    have h1' : (∑ p : Fin (m'+1), (((v.succAbove p : Fin (m'+2)) : ℕ))) =
        (∑ p : Fin (m'+2), ((p : Fin (m'+2)) : ℕ)) - (v : ℕ) := h1
    have h2' : (∑ p : Fin (m'+1), (((u.succAbove p : Fin (m'+2)) : ℕ))) =
        (∑ p : Fin (m'+2), ((p : Fin (m'+2)) : ℕ)) - (u : ℕ) := h2
    have hpu : (∑ p : Fin (m'+1), (((v.succAbove p : Fin (m'+2)) : ℕ) +
        (((u.succAbove p : Fin (m'+2)) : ℕ)))) =
        (∑ p : Fin (m'+1), (((v.succAbove p : Fin (m'+2)) : ℕ))) +
        (∑ p : Fin (m'+1), (((u.succAbove p : Fin (m'+2)) : ℕ))) := Finset.sum_add_distrib
    have huS : (u : ℕ) ≤ (∑ p : Fin (m'+2), ((p : Fin (m'+2)) : ℕ)) :=
      Finset.single_le_sum (f := fun p : Fin (m'+2) => (p : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ u)
    have hvS : (v : ℕ) ≤ (∑ p : Fin (m'+2), ((p : Fin (m'+2)) : ℕ)) :=
      Finset.single_le_sum (f := fun p : Fin (m'+2) => (p : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v)
    omega
  rw [← Finset.sum_add_distrib, hkey]
  exact Nat.mod_eq_zero_of_dvd ⟨_, rfl⟩

/-- The sum of the values of an increasing selection equals the sum over its image. -/
noncomputable def blockEquiv' {n n0 : ℕ} (J : Finset (Fin n)) (hJ : J.card = n0) :
    Fin n0 ⊕ Fin (n - n0) ≃ Fin n :=
  Equiv.ofBijective
    (fun x => match x with
      | Sum.inl p => J.orderEmbOfFin hJ p
      | Sum.inr q => (Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ]) q)
    (by
      have hJ' : Set.range (J.orderEmbOfFin hJ) = (J : Set (Fin n)) := Finset.range_orderEmbOfFin _ _
      have hJac' : Set.range ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ])) =
          ((Finset.univ \ J : Finset (Fin n)) : Set (Fin n)) := Finset.range_orderEmbOfFin _ _
      constructor
      · intro a b hab
        rcases a with a|a <;> rcases b with b|b
        · exact congrArg Sum.inl ((J.orderEmbOfFin hJ).injective hab)
        · exfalso
          have h1 : J.orderEmbOfFin hJ a ∈ J := Finset.mem_coe.mp (hJ' ▸ Set.mem_range_self a)
          have h2 : (Finset.univ \ J).orderEmbOfFin _ b ∈ Finset.univ \ J :=
            Finset.mem_coe.mp (hJac' ▸ Set.mem_range_self b)
          have h3 : (J.orderEmbOfFin hJ) a = (Finset.univ \ J).orderEmbOfFin _ b := hab
          rw [h3] at h1
          exact (Finset.mem_sdiff.mp h2).2 h1
        · exfalso
          have h1 : J.orderEmbOfFin hJ b ∈ J := Finset.mem_coe.mp (hJ' ▸ Set.mem_range_self b)
          have h2 : (Finset.univ \ J).orderEmbOfFin _ a ∈ Finset.univ \ J :=
            Finset.mem_coe.mp (hJac' ▸ Set.mem_range_self a)
          have h3 : (J.orderEmbOfFin hJ) b = (Finset.univ \ J).orderEmbOfFin _ a := hab.symm
          rw [h3] at h1
          exact (Finset.mem_sdiff.mp h2).2 h1
        · exact congrArg Sum.inr (((Finset.univ \ J).orderEmbOfFin _).injective hab)
      · intro y
        by_cases hy : y ∈ J
        · obtain ⟨p, hp⟩ := Set.mem_range.mp (hJ' ▸ (Finset.mem_coe.mpr hy))
          exact ⟨Sum.inl p, hp⟩
        · obtain ⟨q, hq⟩ := Set.mem_range.mp (hJac' ▸ (Finset.mem_coe.mpr
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
              : y ∈ (Finset.univ \ J : Finset (Fin n)))))
          exact ⟨Sum.inr q, hq⟩)

private lemma exists_perm_image_eq {n : ℕ} (I J : Finset (Fin n)) (h : I.card = J.card) :
    ∃ e : Equiv.Perm (Fin n), Finset.image e I = J := by
  refine ⟨(blockEquiv' I rfl).symm.trans (blockEquiv' J h.symm), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, hp⟩ : ∃ p, I.orderEmbOfFin rfl p = y :=
      Set.mem_range.mp (Finset.range_orderEmbOfFin I rfl ▸ (Finset.mem_coe.mpr hy))
    have h1 : (blockEquiv' I rfl) (Sum.inl p) = y := by rw [← hp]; rfl
    rw [← h1]
    show (blockEquiv' J h.symm) ((blockEquiv' I rfl).symm ((blockEquiv' I rfl)
      (Sum.inl p))) ∈ J
    rw [Equiv.symm_apply_apply]
    have h2 : (blockEquiv' J h.symm) (Sum.inl p) = J.orderEmbOfFin h.symm p := rfl
    rw [h2]
    exact Finset.mem_coe.mp (Finset.range_orderEmbOfFin J h.symm ▸ Set.mem_range_self p)
  · intro hx
    obtain ⟨p, hp⟩ : ∃ p, J.orderEmbOfFin h.symm p = x :=
      Set.mem_range.mp (Finset.range_orderEmbOfFin J _ ▸ (Finset.mem_coe.mpr hx))
    refine Finset.mem_image.mpr ⟨I.orderEmbOfFin rfl p,
      Finset.mem_coe.mp (Finset.range_orderEmbOfFin I rfl ▸ Set.mem_range_self p), ?_⟩
    show (blockEquiv' J h.symm) ((blockEquiv' I rfl).symm ((blockEquiv' I rfl) (Sum.inl p))) = x
    rw [Equiv.symm_apply_apply, ← hp]
    rfl


private lemma orderEmbOfFin_sdiff_singleton {n r : ℕ} (S : Finset (Fin n)) (hS : S.card = r)
    (x : Fin n) (hx : x ∉ S) (hxr : (insert x S).card = r + 1)
    (idx : Fin (r+1)) (hidx : ((insert x S).orderEmbOfFin hxr) idx = x) (q : Fin r) :
    ((insert x S).orderEmbOfFin hxr) (idx.succAbove q) = (S.orderEmbOfFin hS) q := by
  -- The map F q := insert.emb (idx.succAbove q) is a strictly monotone enumeration of S:
  -- lands in S: it is in insert x S and differs from x since succAbove avoids idx.
  have hmem : ∀ q, ((insert x S).orderEmbOfFin hxr) (idx.succAbove q) ∈ S := by
    intro q
    have h1 : ((insert x S).orderEmbOfFin hxr) (idx.succAbove q) ∈ insert x S :=
      Finset.orderEmbOfFin_mem _ _ _
    rw [Finset.mem_insert] at h1
    rcases h1 with h | h
    · exfalso
      have h2 : idx.succAbove q = idx := ((insert x S).orderEmbOfFin hxr).injective (by rw [h, hidx])
      exact Fin.succAbove_ne idx q h2
    · exact h
  have hmono : StrictMono (fun q : Fin r => ((insert x S).orderEmbOfFin hxr) (idx.succAbove q)) :=
    fun a b hab => ((insert x S).orderEmbOfFin hxr).strictMono
      ((Fin.strictMono_succAbove idx) hab)
  exact congrFun (Finset.orderEmbOfFin_unique hS hmem hmono) q



/-- A strictly monotone selection splits as its last value plus the selection of the
smaller indices. -/
private lemma image_erase_orderEmb {n k : ℕ} (j : Fin (k+1) → Fin n) (hj : StrictMono j)
    (p : Fin (k+1)) :
    ∃ j' : Fin k → Fin n, StrictMono j' ∧
      Finset.image j' Finset.univ = Finset.image j Finset.univ \ {j p} := by
  refine ⟨fun q => j (p.succAbove q), fun a b hab => hj ((Fin.strictMono_succAbove p) hab), ?_⟩
  have h2 : Finset.image p.succAbove (Finset.univ : Finset (Fin k)) = Finset.univ.erase p := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨fun h => Fin.succAbove_ne p y (h ▸ hy), trivial⟩
    · rintro ⟨hx, -⟩
      exact Fin.exists_succAbove_eq hx
  rw [show Finset.image (fun q => j (p.succAbove q)) Finset.univ =
      Finset.image j (Finset.image p.succAbove Finset.univ) from by
    rw [show (fun q => j (p.succAbove q)) = (j ∘ p.succAbove) from rfl, Finset.image_image]]
  rw [h2, Finset.image_erase hj.injective]
  rw [← Finset.erase_eq]


private lemma image_eq_insert_last {n k : ℕ} (j : Fin (k+1) → Fin n) (hj : StrictMono j) :
    Finset.image j Finset.univ =
      insert (j (Fin.last k)) (Finset.image (fun p : Fin k => j p.castSucc) Finset.univ) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last p with ⟨q, hq⟩ | hlast
    · right
      refine ⟨q, ?_⟩
      rw [← hq]
    · left
      exact congrArg j hlast
  · rintro (hlast | ⟨q, hq⟩)
    · exact ⟨Fin.last k, hlast.symm ▸ rfl⟩
    · exact ⟨q.castSucc, hq⟩


private lemma sum_image_eq_sum {n k : ℕ} (i : Fin k → Fin n) (hi : StrictMono i) :
    (∑ p : Fin k, ((i p : ℕ))) = ∑ x ∈ Finset.image i Finset.univ, (x : ℕ) := by
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact hi.injective hab

private lemma orderEmbOfFin_compl_mem {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k)
    (p : Fin (n - k)) :
    ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ])) p ∈ Finset.univ \ J :=
  Finset.orderEmbOfFin_mem _ _ _

private lemma neg_one_pow_sum_compl {n : ℕ} (J : Finset (Fin n)) :
    (-1 : ℤ) ^ ((∑ x ∈ J, (x : ℕ)) + (∑ x ∈ Finset.univ \ J, (x : ℕ))) =
      (-1 : ℤ) ^ (∑ x : Fin n, (x : ℕ)) := by
  apply neg_one_pow_eq_of_even
  have h := Finset.sum_sdiff (Finset.subset_univ J) (f := fun x : Fin n => (x : ℕ))
  have h' : (∑ x ∈ J, (x : ℕ)) + (∑ x ∈ Finset.univ \ J, (x : ℕ)) = ∑ x : Fin n, (x : ℕ) := by
    rw [add_comm]
    exact h
  rw [h']
  have : (∑ x : Fin n, (x : ℕ)) + (∑ x : Fin n, (x : ℕ)) = 2 * (∑ x : Fin n, (x : ℕ)) := by ring
  rw [this]
  exact Nat.mod_eq_zero_of_dvd ⟨_, rfl⟩


-- For a StrictMono j, the image enumeration is j.
private lemma orderEmb_image_eq {n k : ℕ} (j : Fin k → Fin n) (hj : StrictMono j) :
    ((Finset.image j Finset.univ).orderEmbOfFin (by rw [Finset.card_image_of_injective _ hj.injective,
      Finset.card_univ, Fintype.card_fin]) : Fin k → Fin n) = j := by
  funext x
  exact (congrFun (Finset.orderEmbOfFin_unique _ (fun y => Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩) hj) x).symm


private lemma eq_compl_singleton {m : ℕ} (j : Fin m → Fin (m+1)) (hj : StrictMono j) (v : Fin (m+1))
    (hv : v ∉ Finset.image j Finset.univ) :
    (Finset.univ \ Finset.image j Finset.univ : Finset (Fin (m+1))) = {v} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
  intro x hx
  rw [Finset.mem_sdiff] at hx
  by_contra h
  have hcard : (Finset.univ \ Finset.image j Finset.univ : Finset (Fin (m+1))).card = 1 := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hj.injective, Finset.card_univ, Fintype.card_fin]
    omega
  have hsub : ({v, x} : Finset (Fin (m+1))) ⊆ Finset.univ \ Finset.image j Finset.univ := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx.2⟩
  have h2 : ({v, x} : Finset (Fin (m+1))).card = 2 := by
    rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr (Ne.symm h)), Finset.card_singleton]
  have := Finset.card_le_card hsub
  rw [hcard, h2] at this
  omega


-- strict mono i : Fin m -> Fin (m+1) equals v.succAbove where v is the missing element
private lemma eq_succAbove_of_strictMono {m : ℕ} (i : Fin m → Fin (m+1)) (hi : StrictMono i)
    (v : Fin (m+1)) (hv : v ∉ Finset.image i Finset.univ) :
    i = v.succAbove := by
  have himg : Finset.image i Finset.univ = Finset.univ \ {v} := by
    have hcard : (Finset.image i Finset.univ : Finset (Fin (m+1))).card = m := by
      rw [Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin]
    ext x
    constructor
    · intro hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h
      rw [Finset.mem_singleton] at h
      exact hv (h ▸ hx)
    · intro hx
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      by_contra hcon
      have hsub : Finset.image i Finset.univ ⊆ Finset.univ \ {x} := by
        intro z hz
        rw [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, fun h => hcon ?_⟩
        rw [← h]; exact hz
      have heq : Finset.image i Finset.univ = (Finset.univ \ {x} : Finset (Fin (m+1))) := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_singleton, hcard]
        omega
      have hv1 : v ∈ Finset.image i Finset.univ := by
        rw [heq, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨Finset.mem_univ _, fun h => hx.2 h.symm⟩
      exact hv hv1
  have himg2 : Finset.image v.succAbove (Finset.univ : Finset (Fin m)) = Finset.univ \ {v} := by
    ext x
    rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨y, -, rfl⟩
      exact ⟨Finset.mem_univ _, Fin.succAbove_ne v y⟩
    · rintro ⟨-, hx⟩
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hx
      exact ⟨z, Finset.mem_univ _, hz⟩
  funext p
  have h1 : i p ∈ Finset.univ \ {v} := by rw [← himg]; exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have h2 : v.succAbove p ∈ Finset.univ \ {v} := by
    rw [← himg2]; exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  -- both enumerate the same set in increasing order
  have hcardv : (Finset.univ \ {v} : Finset (Fin (m+1))).card = m := by
    rw [card_compl, Finset.card_singleton]; simp [Fintype.card_fin]
  have h1 := Finset.orderEmbOfFin_unique (s := Finset.univ \ {v}) (h := hcardv)
    (f := i) (fun x => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => hv (Finset.mem_singleton.mp h ▸ Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)⟩) hi
  have h2 := Finset.orderEmbOfFin_unique (s := Finset.univ \ {v}) (h := hcardv)
    (f := v.succAbove) (fun x => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => Fin.succAbove_ne v x (Finset.mem_singleton.mp h)⟩)
    (Fin.strictMono_succAbove v)
  exact congrFun (h1.trans h2.symm) p


private lemma det_adjugate_submatrix_one (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin 1 → Fin n) (hi : StrictMono i) (hj : StrictMono j) :
    ((adjugate n A).submatrix i j).det =
      A.det ^ (1 - 1) * (-1 : ℤ) ^ (∑ p : Fin 1, ((j p : ℕ) + (i p : ℕ))) *
        (A.submatrix
          (fun x : Fin (n - 1) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
              Fintype.card_fin]) x)
          (fun y : Fin (n - 1) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
              Fintype.card_fin]) y)).det := by
  match n with
  | 0 => exact absurd (i 0).isLt (by simp)
  | m + 1 =>
    have hJcard : (Finset.univ \ Finset.image j Finset.univ : Finset (Fin (m+1))).card = m := by
      rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ, Fintype.card_fin]
      omega
    have hIcard : (Finset.univ \ Finset.image i Finset.univ : Finset (Fin (m+1))).card = m := by
      rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin]
      omega
    have himgJ : Finset.image j (Finset.univ : Finset (Fin 1)) = {j 0} := by
      ext x; simp [Fin.forall_fin_one]
    have himgI : Finset.image i (Finset.univ : Finset (Fin 1)) = {i 0} := by
      ext x; simp [Fin.forall_fin_one]
    have hJ : (Finset.univ \ Finset.image j Finset.univ : Finset (Fin (m+1))).orderEmbOfFin hJcard =
        (j 0).succAbove := by
      refine (Finset.orderEmbOfFin_unique hJcard ?_ (Fin.strictMono_succAbove _)).symm
      intro x
      rw [himgJ, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨Finset.mem_univ _, fun h => Fin.succAbove_ne _ _ h⟩
    have hI : (Finset.univ \ Finset.image i Finset.univ : Finset (Fin (m+1))).orderEmbOfFin hIcard =
        (i 0).succAbove := by
      refine (Finset.orderEmbOfFin_unique hIcard ?_ (Fin.strictMono_succAbove _)).symm
      intro x
      rw [himgI, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨Finset.mem_univ _, fun h => Fin.succAbove_ne _ _ h⟩
    have hsub : (A.submatrix
          (fun x : Fin (m + 1 - 1) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
              Fintype.card_fin]) x)
          (fun y : Fin (m + 1 - 1) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
              Fintype.card_fin]) y)) =
        A.submatrix (j 0).succAbove (i 0).succAbove := by
      rw [show (fun x : Fin (m + 1 - 1) => (Finset.univ \ Finset.image j Finset.univ : Finset (Fin (m+1))).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
              Fintype.card_fin]) x) = (j 0).succAbove from funext (fun x => congrFun hJ x),
        show (fun y : Fin (m + 1 - 1) => (Finset.univ \ Finset.image i Finset.univ : Finset (Fin (m+1))).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
              Fintype.card_fin]) y) = (i 0).succAbove from funext (fun y => congrFun hI y)]
    rw [hsub]
    rw [det_fin_one, Fin.sum_univ_one, submatrix_apply]
    rw [show adjugate (m + 1) A = A.adjugate from rfl, Matrix.adjugate_fin_succ_eq_det_submatrix]
    have h1 : (1 - 1 : ℕ) = 0 := rfl
    rw [h1, pow_zero, one_mul, pow_add]
    rfl

/-! ## Properties of the adjugate -/

/-- 7. Theorem: for an `n`-square matrix `A`, `adj(Aᵀ) = (adj(A))ᵀ`. -/
theorem adjugate_transpose (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    adjugate n Aᵀ = (adjugate n A)ᵀ := by
  exact (Matrix.adjugate_transpose A).symm

/-- 8. Theorem: for an `n`-square matrix `A` and a number `c`,
`adj(cA) = c^(n-1) adj(A)`. -/
theorem adjugate_smul (n : ℕ) (c : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    adjugate n (c • A) = c ^ (n - 1) • adjugate n A := by
  simpa using Matrix.adjugate_smul c A

/- Helper for the Jacobi minor formula: a strictly monotone index map `j : Fin k → Fin n`
with `k < n` omits at least one element of `Fin n`. -/

private lemma exists_notMem_image {n k : ℕ} (j : Fin k → Fin n) (hj : StrictMono j) (h : k < n) :
    ∃ y : Fin n, y ∉ Finset.image j Finset.univ := by
  by_contra hcon
  push_neg at hcon
  have hsub : (Finset.image j Finset.univ : Finset (Fin n)) = Finset.univ := by
    ext x
    simp [hcon x]
  have hcard : (Finset.image j Finset.univ : Finset (Fin n)).card = k := by
    rw [Finset.card_image_of_injective _ hj.injective, Finset.card_univ, Fintype.card_fin]
  rw [hsub, Finset.card_univ, Fintype.card_fin] at hcard
  omega

private lemma image_eq_compl_singleton {n k : ℕ} (j : Fin k → Fin n) (hj : StrictMono j)
    (hk : k = n - 1) (y : Fin n) (hy : y ∉ Finset.image j Finset.univ) :
    Finset.image j Finset.univ = Finset.univ \ {y} := by
  have hcard : (Finset.image j Finset.univ : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_image_of_injective _ hj.injective, Finset.card_univ, Fintype.card_fin, hk]
  ext x
  constructor
  · intro hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h
    rw [Finset.mem_singleton] at h
    exact hy (h ▸ hx)
  · intro hx
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
    by_contra hcon
    have hsub : Finset.image j Finset.univ ⊆ Finset.univ \ {x} := by
      intro z hz
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, fun h => hcon ?_⟩
      rw [← h]
      exact hz
    have heq : Finset.image j Finset.univ = (Finset.univ \ {x} : Finset (Fin n)) := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton, hcard]
    have hy1 : y ∈ Finset.image j Finset.univ := by
      rw [heq, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨Finset.mem_univ _, fun h => hx.2 h.symm⟩
    exact hy hy1



/-- Over `ℚ`, for a nonsingular matrix, `det A • A⁻¹ = adj A`. -/
private lemma det_smul_inverse_eq_adjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : A.det ≠ 0) : A.det • A⁻¹ = A.adjugate := by
  have h : A⁻¹ = A.det⁻¹ • A.adjugate := by
    rw [Matrix.inv_def]
    have : Ring.inverse A.det = A.det⁻¹ := congrFun Ring.inverse_eq_inv' A.det
    rw [this]
  rw [h, smul_smul, mul_inv_cancel₀ hA, one_smul]

set_option maxHeartbeats 1000000 in

/-- The entries of the inverse of a nonsingular matrix: `(A⁻¹) i j` is the signed
minor `(-1)^(i+j) det A[j|i]` divided by `det A`. -/


private lemma inverse_entry_eq {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ)
    (hA : A.det ≠ 0) (i0 j0 : Fin (m+1)) :
    (A⁻¹) i0 j0 = (-1 : ℚ) ^ ((i0 : ℕ) + (j0 : ℕ)) *
      (A.submatrix j0.succAbove i0.succAbove).det / A.det := by
  have h : A⁻¹ = A.det⁻¹ • A.adjugate := by
    rw [Matrix.inv_def]
    have : Ring.inverse A.det = A.det⁻¹ := congrFun Ring.inverse_eq_inv' A.det
    rw [this]
  rw [h]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h2 : A.adjugate i0 j0 = (-1 : ℚ) ^ ((j0 : ℕ) + (i0 : ℕ)) *
      (A.submatrix j0.succAbove i0.succAbove).det :=
    Matrix.adjugate_fin_succ_eq_det_submatrix A i0 j0
  rw [h2]
  rw [show (-1 : ℚ) ^ ((j0 : ℕ) + (i0 : ℕ)) = (-1 : ℚ) ^ ((i0 : ℕ) + (j0 : ℕ)) from by
    rw [Nat.add_comm]]
  field_simp


private lemma det_adjugate_submatrix_card_pred (m : ℕ) (hm : 0 < m)
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (i j : Fin m → Fin (m+1)) (hi : StrictMono i) (hj : StrictMono j) :
    ((adjugate (m+1) A).submatrix i j).det =
      A.det ^ (m - 1) * (-1 : ℤ) ^ (∑ p : Fin m, ((j p : ℕ) + (i p : ℕ))) *
        (A.submatrix
          (fun x : Fin ((m+1) - m) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
              Fintype.card_fin]) x)
          (fun y : Fin ((m+1) - m) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
              Fintype.card_fin]) y)).det := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v, hv⟩ := exists_notMem_image j hj (Nat.lt_succ_self (m'+1))
  obtain ⟨u, hu⟩ := exists_notMem_image i hi (Nat.lt_succ_self (m'+1))
  have hj' : j = v.succAbove := eq_succAbove_of_strictMono j hj v hv
  have hi' : i = u.succAbove := eq_succAbove_of_strictMono i hi u hu
  subst hj'
  subst hi'
  have hv' : v ∉ Finset.image v.succAbove Finset.univ := by
    intro h
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h
    exact Fin.succAbove_ne v y hy
  have hu' : u ∉ Finset.image u.succAbove Finset.univ := by
    intro h
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h
    exact Fin.succAbove_ne u y hy
  have hJ : (fun x : Fin ((m'+1+1) - (m'+1)) => (Finset.univ \ Finset.image v.succAbove Finset.univ).orderEmbOfFin
      (by rw [card_compl, Finset.card_image_of_injective _ (Fin.strictMono_succAbove v).injective,
        Finset.card_univ, Fintype.card_fin]) x) = (fun _ => v) :=
    funext (fun x => orderEmbOfFin_compl_eq v.succAbove (Fin.strictMono_succAbove v) v hv' x)
  have hI : (fun y : Fin ((m'+1+1) - (m'+1)) => (Finset.univ \ Finset.image u.succAbove Finset.univ).orderEmbOfFin
      (by rw [card_compl, Finset.card_image_of_injective _ (Fin.strictMono_succAbove u).injective,
        Finset.card_univ, Fintype.card_fin]) y) = (fun _ => u) :=
    funext (fun y => orderEmbOfFin_compl_eq u.succAbove (Fin.strictMono_succAbove u) u hu' y)
  rw [hJ, hI]
  have hdet1 : (A.submatrix (fun _ : Fin ((m'+1+1) - (m'+1)) => v)
      (fun _ : Fin ((m'+1+1) - (m'+1)) => u)).det = A v u := by
    have he : (m'+1+1) - (m'+1) = 1 := by omega
    have h1 : (A.submatrix (fun _ : Fin ((m'+1+1) - (m'+1)) => v)
        (fun _ : Fin ((m'+1+1) - (m'+1)) => u)) =
        Matrix.reindex (finCongr he).symm (finCongr he).symm
          (A.submatrix (fun _ : Fin 1 => v) (fun _ : Fin 1 => u)) := by
      ext a b
      rfl
    rw [h1, Matrix.det_reindex_self, det_fin_one]
    rfl
  rw [hdet1]
  have hL : ((adjugate (m'+1+1) A).submatrix u.succAbove v.succAbove).det =
      (-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) * A.det ^ ((m'+2) - 2) * A v u := by
    have h := @adjugate_submatrix_succAbove_succAbove_det m' A v u
    rw [show adjugate (m'+1+1) A = A.adjugate from rfl]
    exact h.trans (by rw [show (v : ℕ) + (u : ℕ) = (u : ℕ) + (v : ℕ) from Nat.add_comm _ _])
  rw [hL]
  have hpar : (-1 : ℤ) ^ (∑ p : Fin (m'+1), (((v.succAbove p : Fin (m'+2)) : ℕ) +
      (((u.succAbove p : Fin (m'+2)) : ℕ)))) = (-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) := by
    apply neg_one_pow_eq_of_even
    set S := ∑ p : Fin (m'+2), ((p : Fin (m'+2)) : ℕ)
    have hpu : (∑ p : Fin (m'+1), (((v.succAbove p : Fin (m'+2)) : ℕ) +
        (((u.succAbove p : Fin (m'+2)) : ℕ)))) =
        (∑ p : Fin (m'+1), (((v.succAbove p : Fin (m'+2)) : ℕ))) +
        (∑ p : Fin (m'+1), (((u.succAbove p : Fin (m'+2)) : ℕ))) := Finset.sum_add_distrib
    have h1' : (∑ p : Fin (m'+1), (((v.succAbove p : Fin (m'+2)) : ℕ))) = S - (v : ℕ) :=
      sum_succAbove_eq v
    have h2' : (∑ p : Fin (m'+1), (((u.succAbove p : Fin (m'+2)) : ℕ))) = S - (u : ℕ) :=
      sum_succAbove_eq u
    have hS : 2 * S = (m'+2)*(m'+1) := by
      have hh := Finset.sum_range_id_mul_two (m'+2)
      have h5 : m' + 2 - 1 = m' + 1 := by omega
      rw [h5] at hh
      have hSS : S = ∑ i ∈ Finset.range (m'+2), i := Fin.sum_univ_eq_sum_range (fun i => i) (m'+2)
      omega
    have huS : (u : ℕ) ≤ S :=
      Finset.single_le_sum (f := fun p : Fin (m'+2) => (p : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ u)
    have hvS : (v : ℕ) ≤ S :=
      Finset.single_le_sum (f := fun p : Fin (m'+2) => (p : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v)
    omega
  rw [hpar]
  have hm1 : m' + 1 - 1 = m' := rfl
  rw [hm1]
  have hnm : (m' + 2) - 2 = m' := rfl
  rw [hnm]
  ring


private lemma det_adjugate_rat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    A.adjugate.det = A.det ^ (n - 1) := by
  match n with
  | 0 =>
    rw [adjugate_fin_zero, det_fin_zero, det_fin_zero, Nat.zero_sub, pow_zero]
  | 1 =>
    have : Subsingleton (Fin 1) := inferInstance
    rw [adjugate_subsingleton A, Matrix.det_one, det_fin_one A, Nat.sub_self, pow_zero]
  | m + 2 =>
    by_cases hA : A.det = 0
    · have hadj : A.adjugate.det = 0 := by
        by_contra h
        have hunit : IsUnit A.adjugate.det := isUnit_iff_ne_zero.mpr h
        have hinv : IsUnit A.adjugate := Matrix.isUnit_iff_isUnit_det (A := A.adjugate) |>.mpr hunit
        have hmul : A * A.adjugate = 0 := by
          rw [Matrix.mul_adjugate, hA, zero_smul]
        have hA0 : A = 0 := by
          rw [← Matrix.mul_one A, ← Matrix.mul_nonsing_inv (A := A.adjugate) (isUnit_iff_ne_zero.mpr h), ← Matrix.mul_assoc A, hmul, Matrix.zero_mul]
        rw [hA0, adjugate_zero] at hinv
        exact not_isUnit_zero hinv
      rw [hadj, hA]
      have : m + 2 - 1 = m + 1 := by omega
      rw [this, pow_succ]
      simp
    · have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
      have hAdj : A.adjugate = A.det • A⁻¹ := by
        rw [Matrix.inv_def]
        have : (Ring.inverse A.det) = A.det⁻¹ := congrFun Ring.inverse_eq_inv' A.det
        rw [this, smul_smul, mul_inv_cancel₀ hA, one_smul]
      rw [hAdj, Matrix.det_smul, Matrix.det_nonsing_inv]
      have hinv : Ring.inverse A.det = A.det⁻¹ := congrFun Ring.inverse_eq_inv' A.det
      rw [hinv]
      have : m + 2 - 1 = m + 1 := by omega
      rw [this, pow_succ, Fintype.card_fin, pow_succ]
      field_simp
      ring


/-- Entry form of `det A • A⁻¹ = adj A`: `adj A v w = det A * (A⁻¹) v w`. -/
private lemma adjugate_entry_eq_det_mul_inv {m : ℕ} (A : Matrix (Fin (m+2)) (Fin (m+2)) ℚ)
    (hA : A.det ≠ 0) (v w : Fin (m+2)) :
    A.adjugate v w = A.det * (A⁻¹) v w := by
  have h : A.det • A⁻¹ = A.adjugate := det_smul_inverse_eq_adjugate A hA
  rw [← h]
  simp only [Matrix.smul_apply, smul_eq_mul]


private lemma det_adjugate_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.adjugate.det = A.det ^ (n - 1) := by
  have hcast : (A.map (Int.castRingHom ℚ)).det = (A.det : ℚ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℚ) A).symm
  have hcastAdj : (A.adjugate).map (Int.castRingHom ℚ) = (A.map (Int.castRingHom ℚ)).adjugate := by
    simpa using ((Int.castRingHom ℚ).map_adjugate A)
  have hQ : ((A.map (Int.castRingHom ℚ)).adjugate).det =
      (A.map (Int.castRingHom ℚ)).det ^ (n - 1) := det_adjugate_rat _
  have h1 : ((A.adjugate.det : ℤ) : ℚ) = ((A.det ^ (n - 1) : ℤ) : ℚ) := by
    rw [Int.cast_pow]
    have : (((A.adjugate).map (Int.castRingHom ℚ)).det) = ((A.adjugate.det : ℤ) : ℚ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) A.adjugate).symm
    rw [← this, hcastAdj, hQ, hcast]
  exact_mod_cast h1

private lemma rank_lt_of_det_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det = 0) :
    A.rank < n := by
  have hle : A.rank ≤ n := A.rank_le_height
  by_contra h
  push_neg at h
  have hrank : A.rank = n := le_antisymm hle h
  have hker0 : Module.finrank ℚ (LinearMap.ker A.mulVecLin) = 0 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hdim : Module.finrank ℚ (Fin n → ℚ) = n := by simp
    rw [hdim] at hsum
    have hr : Module.finrank ℚ ↥(LinearMap.range A.mulVecLin) = n := hrank
    rw [hr] at hsum
    omega
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hmem : x ∈ LinearMap.ker A.mulVecLin := hx
    rw [Submodule.finrank_eq_zero.mp hker0] at hmem
    exact hmem
  have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective A.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  have hright : ∃ B : Matrix (Fin n) (Fin n) ℚ, A * B = 1 := by
    choose B hB using fun i => hsurj (Pi.single i 1)
    refine ⟨fun i j => B j i, ?_⟩
    ext i j
    have := congrFun (hB j) i
    simp only [mulVecLin_apply, mulVec, dotProduct, Pi.single_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [eq_comm] using this
  obtain ⟨B, hB⟩ := hright
  exact Matrix.det_ne_zero_of_right_inverse hB hA

private lemma rank_submatrix_le' {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (r c : Fin k → Fin n) :
    (A.submatrix r c).rank ≤ A.rank := by
  have h := A.cRank_submatrix_le r c
  have hfin : A.cRank < Cardinal.aleph0 := by
    have h1 := A.cRank_le_card_height
    rw [Fintype.card_fin] at h1
    exact lt_of_le_of_lt h1 (Cardinal.nat_lt_aleph0 n)
  have h' := Cardinal.toNat_le_toNat h hfin
  simpa [Matrix.cRank_toNat_eq_rank] using h'

private lemma adjugate_entry_eq (m : ℕ) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ) (i j : Fin (m+1)) :
    A.adjugate i j = (-1) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix j.succAbove i.succAbove).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix A i j, add_comm]

private lemma det_eq_zero_of_rank_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (h : M.rank < n) :
    M.det = 0 := by
  by_contra hd
  push_neg at hd
  have hunit : IsUnit M := Matrix.isUnit_iff_isUnit_det (A := M) |>.mpr (isUnit_iff_ne_zero.mpr hd)
  have hrank := Matrix.rank_of_isUnit M hunit
  rw [Fintype.card_fin] at hrank
  omega

private lemma adjugate_eq_zero_of_rank_add_two_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hcase1 : A.rank + 2 ≤ n) : A.adjugate = 0 := by
  match n with
  | 0 =>
    have h := A.rank_le_height
    omega
  | m + 1 =>
    ext i j
    rw [adjugate_entry_eq m A i j]
    have hle : (A.submatrix j.succAbove i.succAbove).rank ≤ A.rank := rank_submatrix_le' A _ _
    have hlt : (A.submatrix j.succAbove i.succAbove).rank < m := by omega
    have hdet0 : (A.submatrix j.succAbove i.succAbove).det = 0 := det_eq_zero_of_rank_lt _ hlt
    rw [hdet0, mul_zero]
    rfl

private lemma adjugate_rank_le_one_of_det_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.det = 0) : A.adjugate.rank ≤ 1 := by
  have hrange : LinearMap.range A.adjugate.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro v hv
    obtain ⟨w, rfl⟩ := hv
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      Matrix.mul_adjugate, hA, zero_smul]
    simp
  have h2 := Submodule.finrank_mono hrange
  have hsum := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdim : Module.finrank ℚ (Fin n → ℚ) = n := by simp
  have hb : Module.finrank ℚ ↥(LinearMap.range A.adjugate.mulVecLin) = A.adjugate.rank := rfl
  have ha : Module.finrank ℚ ↥(LinearMap.range A.mulVecLin) = A.rank := rfl
  rw [hb] at h2
  rw [ha, hdim] at hsum
  by_cases hcase1 : A.rank + 2 ≤ n
  · rw [adjugate_eq_zero_of_rank_add_two_le A hcase1, Matrix.rank_zero] at h2 ⊢
    exact Nat.zero_le _
  · push_neg at hcase1
    have hlt : A.rank < n := rank_lt_of_det_eq_zero A hA
    have hker : Module.finrank ℚ ↥(LinearMap.ker A.mulVecLin) = 1 := by omega
    have := h2
    omega
private lemma adjugate_adjugate_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hn : 2 ≤ n) :
    A.adjugate.adjugate = A.det ^ (n - 2) • A := by
  have hdet : A.adjugate.det = A.det ^ (n - 1) := det_adjugate_rat A
  by_cases hA : A.det = 0
  · rw [hA]
    match n with
    | 0 => omega
    | 1 => omega
    | 2 =>
      have : A.adjugate.adjugate = A := by
        rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.cons_val', Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_zero,
            Matrix.cons_val_one]
      rw [this, Nat.sub_self, pow_zero, one_smul]
    | m + 3 =>
      have hle : A.rank ≤ m + 3 := by
        have := A.rank_le_height
        simpa using this
      have hzero : (0 : Matrix (Fin (m+3)) (Fin (m+3)) ℚ) = (0 : ℚ) ^ (m + 3 - 2) • A := by
        rw [zero_pow (by omega), zero_smul]
      rcases le_or_lt A.rank (m + 1) with hr | hr
      · rw [adjugate_eq_zero_of_rank_add_two_le A (by omega), adjugate_zero]
        exact hzero
      · have hrankadj : A.adjugate.rank ≤ 1 := adjugate_rank_le_one_of_det_eq_zero A hA
        rw [adjugate_eq_zero_of_rank_add_two_le A.adjugate (by omega)]
        exact hzero
  · have hunit : IsUnit A.adjugate.det := by
      rw [hdet]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hA)
    have h2 : A.adjugate * A.adjugate.adjugate = A.adjugate.det • 1 := Matrix.mul_adjugate A.adjugate
    have h3 : A.adjugate * (A.det ^ (n - 2) • A) = A.adjugate.det • 1 := by
      rw [hdet, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul]
      congr 1
      rw [← pow_succ, show n - 1 = (n - 2) + 1 from by omega]
    have h0 : A.adjugate ≠ 0 := by
      intro hz
      have h2' : A.adjugate.det • (1 : Matrix (Fin n) (Fin n) ℚ) = 0 := by
        rw [← h2, hz, Matrix.zero_mul]
      rcases smul_eq_zero.mp h2' with h | h
      · have hd : A.adjugate.det = 0 := h
        rw [hdet] at hd
        exact hA (pow_eq_zero hd)
      · exact absurd h (fun hc => by
          have := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
          simp at this)
    have hkey : A.adjugate.adjugate = A.det ^ (n - 2) • A := by
      have h4 : A.adjugate * A.adjugate.adjugate = A.adjugate * (A.det ^ (n - 2) • A) := by
        rw [h2, h3]
      have hadjunit : IsUnit A.adjugate :=
        Matrix.isUnit_iff_isUnit_det (A := A.adjugate) |>.mpr hunit
      exact IsUnit.mul_left_cancel hadjunit h4
    exact hkey
/-! ## Cauchy–Binet -/

/-- Cauchy–Binet for a product of a `k × n` and an `n × k` matrix: the determinant of the
product is the sum over the `k`-element selections of columns of the products of the
corresponding minors. -/
private lemma det_mul_cauchy_binet {n k : ℕ} (Q : Matrix (Fin k) (Fin n) ℤ)
    (P : Matrix (Fin n) (Fin k) ℤ) :
    (Q * P).det = ∑ r : {r : Fin k → Fin n // Function.Injective r},
      (∏ i, P (r.1 i) i) * (Q.submatrix id r.1).det := by
  have key : ∀ f : Fin k → Fin n, ¬ Function.Injective f →
      (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, Q (σ i) (f i) * P (f i) i) = 0 := by
    intro f hf
    obtain ⟨a, b, hab, hne⟩ : ∃ a b : Fin k, f a = f b ∧ a ≠ b := by
      by_contra h
      apply hf
      intro a b hab
      by_contra hne
      exact h ⟨a, b, hab, hne⟩
    have hsplit : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
          ∏ i, Q (σ i) (f i) * P (f i) i) =
        (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
          ∏ i, Q (σ i) (f i)) * ∏ i, P (f i) i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro σ _
      rw [Finset.prod_mul_distrib]
      ring
    rw [hsplit]
    have hdet : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, Q (σ i) (f i)) =
        Matrix.det (fun a b => Q a (f b) : Matrix (Fin k) (Fin k) ℤ) := by
      rw [Matrix.det_apply']
      rfl
    rw [hdet]
    have hcols : ∀ x, (fun a b => Q a (f b) : Matrix (Fin k) (Fin k) ℤ) x a =
        (fun a b => Q a (f b) : Matrix (Fin k) (Fin k) ℤ) x b := by
      intro x
      simp only [hab]
    rw [Matrix.det_zero_of_column_eq hne hcols, zero_mul]
  have hmain : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) * ∏ i, (Q * P) (σ i) i) =
      ∑ f : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, Q (σ i) (f i) * P (f i) i := by
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [show (Equiv.Perm.sign σ : ℤ) * ∏ i, (Q * P) (σ i) i =
        (Equiv.Perm.sign σ : ℤ) * ∑ f : Fin k → Fin n, ∏ i, Q (σ i) (f i) * P (f i) i from by
      congr 1
      simp only [Matrix.mul_apply]
      rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Fin n)))
        (fun i y => Q (σ i) y * P y i)]
      simp only [Finset.mem_univ, Fintype.piFinset_univ]]
    rw [Finset.mul_sum]
  have hfinal : (∑ f : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, Q (σ i) (f i) * P (f i) i) =
      ∑ r : {r : Fin k → Fin n // Function.Injective r},
        (∏ i, P (r.1 i) i) * (Q.submatrix id r.1).det := by
    have hdrop : (∑ f : Fin k → Fin n, ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
          ∏ i, Q (σ i) (f i) * P (f i) i) =
        ∑ f : Fin k → Fin n, if Function.Injective f then
          ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
            ∏ i, Q (σ i) (f i) * P (f i) i else 0 := by
      refine Finset.sum_congr rfl ?_
      intro f _
      by_cases hf : Function.Injective f
      · simp [hf]
      · simp [hf, key f hf]
    rw [hdrop]
    rw [show (∑ f : Fin k → Fin n, if Function.Injective f then
          ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
            ∏ i, Q (σ i) (f i) * P (f i) i else 0) =
        ∑ r : {r : Fin k → Fin n // Function.Injective r},
          ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
            ∏ i, Q (σ i) (r.1 i) * P (r.1 i) i from by
      rw [← Finset.sum_filter]
      rw [Finset.sum_subtype (p := (fun f : Fin k → Fin n => Function.Injective f))
        (Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f))
        (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]]
    refine Finset.sum_congr rfl ?_
    intro f _
    have hgroup : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
          ∏ i, Q (σ i) (f.1 i) * P (f.1 i) i) =
        (∏ i, P (f.1 i) i) * (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
          ∏ i, Q (σ i) (f.1 i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro σ _
      have hp : (∏ i, Q (σ i) (f.1 i) * P (f.1 i) i) =
          (∏ i, Q (σ i) (f.1 i)) * ∏ i, P (f.1 i) i := Finset.prod_mul_distrib
      rw [hp]
      ring
    rw [hgroup]
    have hQ : (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i, Q (σ i) (f.1 i)) = (Q.submatrix id f.1).det := by
      rw [Matrix.det_apply']
      rfl
    rw [hQ]
  exact (Matrix.det_apply' (Q * P)).trans (hmain.trans hfinal)

-- Correct factorization (LDU):
-- fromBlocks A B C D = fromBlocks 1 (B*D⁻¹) 0 1 * fromBlocks S 0 0 D * fromBlocks 1 0 (D⁻¹*C) 1
-- where S = A - B*D⁻¹*C.
set_option maxHeartbeats 1600000 in
/-- Block LDU factorization: a block matrix equals a product of unit-triangular block
matrices around the block diagonal of the Schur complement and the bottom-right block. -/
private lemma fromBlocks_eq_ldu {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (B : Matrix (Fin m) (Fin n) ℚ) (C : Matrix (Fin n) (Fin m) ℚ) (D : Matrix (Fin n) (Fin n) ℚ)
    (hD : D.det ≠ 0) :
    Matrix.fromBlocks A B C D =
      Matrix.fromBlocks 1 (B * D⁻¹) 0 1 * Matrix.fromBlocks (A - B * D⁻¹ * C) 0 0 D *
        Matrix.fromBlocks 1 0 (D⁻¹ * C) 1 := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    Matrix.one_mul]
  have hDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD)
  have hDinv2 : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hD)
  have hDC : D * (D⁻¹ * C) = C := by
    rw [← Matrix.mul_assoc, hDinv, Matrix.one_mul]
  rw [hDC]
  ext (a|a) (b|b) <;> simp [hDinv, hDinv2, Matrix.sub_mul, Matrix.mul_sub, sub_add_cancel,
    Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]



set_option maxHeartbeats 1600000 in
/-- The determinant of a block matrix factors as the determinant of the Schur
complement times the determinant of the bottom-right block. -/
private lemma fromBlocks_det_eq {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (B : Matrix (Fin m) (Fin n) ℚ) (C : Matrix (Fin n) (Fin m) ℚ) (D : Matrix (Fin n) (Fin n) ℚ)
    (hD : D.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = (A - B * D⁻¹ * C).det * D.det := by
  rw [fromBlocks_eq_ldu A B C D hD, Matrix.det_mul, Matrix.det_mul]
  have h1 : (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℚ) (B * D⁻¹) (0 : Matrix (Fin n) (Fin m) ℚ)
      (1 : Matrix (Fin n) (Fin n) ℚ)).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
  have h2 : (Matrix.fromBlocks (A - B * D⁻¹ * C) (0 : Matrix (Fin m) (Fin n) ℚ)
      (0 : Matrix (Fin n) (Fin m) ℚ) D).det = (A - B * D⁻¹ * C).det * D.det :=
    Matrix.det_fromBlocks_zero₁₂ _ _ _
  have h3 : (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℚ) 0 (D⁻¹ * C) (1 : Matrix (Fin n) (Fin n) ℚ)).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]
  rw [h1, h2, h3, one_mul, mul_one]


set_option maxHeartbeats 1600000 in
/-- The top-left block of the inverse of a block matrix is the inverse of its
Schur complement. -/
private lemma fromBlocks_inv_toBlocks₁₁ {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (B : Matrix (Fin m) (Fin n) ℚ) (C : Matrix (Fin n) (Fin m) ℚ) (D : Matrix (Fin n) (Fin n) ℚ)
    (hD : D.det ≠ 0) (hS : (A - B * D⁻¹ * C).det ≠ 0) :
    (Matrix.fromBlocks A B C D)⁻¹.toBlocks₁₁ = (A - B * D⁻¹ * C)⁻¹ := by
  set S := A - B * D⁻¹ * C
  have hD1 : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hD)
  have hD2 : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hD)
  have hS1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS)
  have hS2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS)
  have hmul : Matrix.fromBlocks A B C D *
      Matrix.fromBlocks S⁻¹ ((-S⁻¹) * B * D⁻¹) ((-D⁻¹) * C * S⁻¹)
        (D⁻¹ + D⁻¹ * C * S⁻¹ * B * D⁻¹) = 1 := by
    rw [Matrix.fromBlocks_multiply]
    have e11 : A * S⁻¹ + B * ((-D⁻¹) * C * S⁻¹) = 1 := by
      have hB : B * ((-D⁻¹) * C * S⁻¹) = -(B * D⁻¹ * C) * S⁻¹ := by
        rw [show ((-D⁻¹) * C * S⁻¹) = -(D⁻¹ * C * S⁻¹) from by
          rw [Matrix.neg_mul, Matrix.neg_mul]]
        rw [Matrix.mul_neg]
        rw [show B * (D⁻¹ * C * S⁻¹) = B * D⁻¹ * C * S⁻¹ from by
          simp only [Matrix.mul_assoc]]
        rw [show -(B * D⁻¹ * C * S⁻¹) = -(B * D⁻¹ * C) * S⁻¹ from by
          rw [Matrix.neg_mul]]
      rw [hB]
      rw [← Matrix.add_mul, show A + -(B * D⁻¹ * C) = S from by
        rw [show S = A - B * D⁻¹ * C from rfl, sub_eq_add_neg]]
      exact hS1
    have e12 : A * ((-S⁻¹) * B * D⁻¹) + B * (D⁻¹ + D⁻¹ * C * S⁻¹ * B * D⁻¹) = 0 := by
      have h1 : A * ((-S⁻¹) * B * D⁻¹) = -(A * S⁻¹ * B * D⁻¹) := by
        rw [show ((-S⁻¹) * B * D⁻¹) = -(S⁻¹ * B * D⁻¹) from by
          rw [Matrix.neg_mul, Matrix.neg_mul]]
        rw [Matrix.mul_neg]
        simp only [Matrix.mul_assoc]
      have h2 : B * (D⁻¹ + D⁻¹ * C * S⁻¹ * B * D⁻¹) =
          B * D⁻¹ + B * D⁻¹ * C * S⁻¹ * B * D⁻¹ := by
        rw [Matrix.mul_add]
        congr 1
        simp only [Matrix.mul_assoc]
      rw [h1, h2]
      have hA : A = S + B * D⁻¹ * C := by rw [show S = A - B * D⁻¹ * C from rfl]; abel
      rw [hA, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
      rw [hS1]
      simp only [Matrix.one_mul]
      abel

    have e21 : C * S⁻¹ + D * ((-D⁻¹) * C * S⁻¹) = 0 := by
      rw [show D * ((-D⁻¹) * C * S⁻¹) = -(D * D⁻¹ * C * S⁻¹) from by
        rw [show ((-D⁻¹) * C * S⁻¹) = -(D⁻¹ * C * S⁻¹) from by
          rw [Matrix.neg_mul, Matrix.neg_mul]]
        rw [Matrix.mul_neg]
        simp only [Matrix.mul_assoc]]
      rw [hD1]
      simp
    have e22 : C * ((-S⁻¹) * B * D⁻¹) + D * (D⁻¹ + D⁻¹ * C * S⁻¹ * B * D⁻¹) = 1 := by
      have h1 : C * ((-S⁻¹) * B * D⁻¹) = -(C * S⁻¹ * B * D⁻¹) := by
        rw [show ((-S⁻¹) * B * D⁻¹) = -(S⁻¹ * B * D⁻¹) from by
          rw [Matrix.neg_mul, Matrix.neg_mul]]
        rw [Matrix.mul_neg]
        simp only [Matrix.mul_assoc]
      have h2 : D * (D⁻¹ + D⁻¹ * C * S⁻¹ * B * D⁻¹) = 1 + C * S⁻¹ * B * D⁻¹ := by
        rw [Matrix.mul_add]
        rw [show D * D⁻¹ = 1 from hD1]
        congr 1
        have hassoc : D * (D⁻¹ * C * S⁻¹ * B * D⁻¹) = (D * D⁻¹) * (C * S⁻¹ * B * D⁻¹) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hD1, Matrix.one_mul]
      rw [h1, h2]
      abel
    ext (a|a) (b|b) <;> simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq]
    · exact congrFun (congrFun e11 a) b
    · exact congrFun (congrFun e12 a) b
    · exact congrFun (congrFun e21 a) b
    · exact congrFun (congrFun e22 a) b
  have hinv : (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks S⁻¹ ((-S⁻¹) * B * D⁻¹) ((-D⁻¹) * C * S⁻¹)
        (D⁻¹ + D⁻¹ * C * S⁻¹ * B * D⁻¹) := Matrix.inv_eq_right_inv hmul
  rw [hinv, Matrix.toBlocks_fromBlocks₁₁]


noncomputable def blockEquiv {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) :
    Fin k ⊕ Fin (n - k) ≃ Fin n :=
  Equiv.ofBijective
    (fun x => match x with
      | Sum.inl p => J.orderEmbOfFin hJ p
      | Sum.inr q => (Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ]) q)
    (by
      have hJ' : Set.range (J.orderEmbOfFin hJ) = (J : Set (Fin n)) := Finset.range_orderEmbOfFin _ _
      have hJac' : Set.range ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ])) =
          ((Finset.univ \ J : Finset (Fin n)) : Set (Fin n)) := Finset.range_orderEmbOfFin _ _
      constructor
      · intro a b hab
        rcases a with a|a <;> rcases b with b|b
        · exact congrArg Sum.inl ((J.orderEmbOfFin hJ).injective hab)
        · exfalso
          have h1 : J.orderEmbOfFin hJ a ∈ J := Finset.mem_coe.mp (hJ' ▸ Set.mem_range_self a)
          have h2 : (Finset.univ \ J).orderEmbOfFin _ b ∈ Finset.univ \ J :=
            Finset.mem_coe.mp (hJac' ▸ Set.mem_range_self b)
          have h3 : (J.orderEmbOfFin hJ) a = (Finset.univ \ J).orderEmbOfFin _ b := hab
          rw [h3] at h1
          exact (Finset.mem_sdiff.mp h2).2 h1
        · exfalso
          have h1 : J.orderEmbOfFin hJ b ∈ J := Finset.mem_coe.mp (hJ' ▸ Set.mem_range_self b)
          have h2 : (Finset.univ \ J).orderEmbOfFin _ a ∈ Finset.univ \ J :=
            Finset.mem_coe.mp (hJac' ▸ Set.mem_range_self a)
          have h3 : (J.orderEmbOfFin hJ) b = (Finset.univ \ J).orderEmbOfFin _ a := hab.symm
          rw [h3] at h1
          exact (Finset.mem_sdiff.mp h2).2 h1
        · exact congrArg Sum.inr (((Finset.univ \ J).orderEmbOfFin _).injective hab)
      · intro y
        by_cases hy : y ∈ J
        · obtain ⟨p, hp⟩ := Set.mem_range.mp (hJ' ▸ (Finset.mem_coe.mpr hy))
          exact ⟨Sum.inl p, hp⟩
        · obtain ⟨q, hq⟩ := Set.mem_range.mp (hJac' ▸ (Finset.mem_coe.mpr
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
              : y ∈ (Finset.univ \ J : Finset (Fin n)))))
          exact ⟨Sum.inr q, hq⟩)



set_option maxHeartbeats 1600000 in
/-- Inverse-minor identity in block form: the determinant of the top-left block of
the inverse, times the determinant, is the determinant of the bottom-right block. -/
private lemma fromBlocks_inv_toBlocks₁₁_det_mul {m n : ℕ} (A11 : Matrix (Fin m) (Fin m) ℚ)
    (A12 : Matrix (Fin m) (Fin n) ℚ) (A21 : Matrix (Fin n) (Fin m) ℚ)
    (A22 : Matrix (Fin n) (Fin n) ℚ) (h22 : A22.det ≠ 0)
    (hA : (Matrix.fromBlocks A11 A12 A21 A22).det ≠ 0) :
    ((Matrix.fromBlocks A11 A12 A21 A22)⁻¹.toBlocks₁₁).det *
        (Matrix.fromBlocks A11 A12 A21 A22).det = A22.det := by
  have hS : (A11 - A12 * A22⁻¹ * A21).det ≠ 0 := by
    intro h
    apply hA
    rw [fromBlocks_det_eq A11 A12 A21 A22 h22, h, zero_mul]
  rw [fromBlocks_inv_toBlocks₁₁ A11 A12 A21 A22 h22 hS]
  rw [fromBlocks_det_eq A11 A12 A21 A22 h22]
  have hdet : ((A11 - A12 * A22⁻¹ * A21)⁻¹).det * (A11 - A12 * A22⁻¹ * A21).det = 1 :=
    Matrix.det_nonsing_inv_mul_det (A := A11 - A12 * A22⁻¹ * A21) (isUnit_iff_ne_zero.mpr hS)
  rw [show ((A11 - A12 * A22⁻¹ * A21)⁻¹).det * ((A11 - A12 * A22⁻¹ * A21).det * A22.det) =
      (((A11 - A12 * A22⁻¹ * A21)⁻¹).det * (A11 - A12 * A22⁻¹ * A21).det) * A22.det from by
    ring]
  rw [hdet, one_mul]



set_option maxHeartbeats 1600000 in
/-- The determinant of a block matrix, expanded around an invertible top-left block. -/
private lemma fromBlocks_det_eq₁₁ {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (B : Matrix (Fin m) (Fin n) ℚ) (C : Matrix (Fin n) (Fin m) ℚ) (D : Matrix (Fin n) (Fin n) ℚ)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  haveI : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  rw [Matrix.det_fromBlocks₁₁]
  congr 2
  rw [Matrix.invOf_eq_nonsing_inv]



private lemma card_compl' {n : ℕ} (I : Finset (Fin n)) : (Finset.univ \ I).card = n - I.card := by
  rw [Finset.card_sdiff (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]

/-- blockEquiv inl is the order embedding of `J`. -/
private lemma blockEquiv_inl {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) (a : Fin k) :
    blockEquiv J hJ (Sum.inl a) = J.orderEmbOfFin hJ a := rfl

/-- blockEquiv inr is the order embedding of the complement of `J`. -/
private lemma blockEquiv_inr {n k : ℕ} (J : Finset (Fin n)) (hJ : J.card = k) (b : Fin (n-k)) :
    blockEquiv J hJ (Sum.inr b) =
      (Finset.univ \ J).orderEmbOfFin (by rw [card_compl', hJ]) b := rfl


private lemma toBlocks₂₂_one {k n : ℕ} :
    (1 : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℚ).toBlocks₂₂ = 1 := by
  rw [show (1 : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℚ) =
      Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℚ) (0 : Matrix (Fin k) (Fin n) ℚ)
        (0 : Matrix (Fin n) (Fin k) ℚ) (1 : Matrix (Fin n) (Fin n) ℚ) from
    (Matrix.fromBlocks_one).symm]
  rw [Matrix.toBlocks_fromBlocks₂₂]

private lemma toBlocks₂₁_one {k n : ℕ} :
    (1 : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℚ).toBlocks₂₁ = 0 := by
  rw [show (1 : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℚ) =
      Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℚ) (0 : Matrix (Fin k) (Fin n) ℚ)
        (0 : Matrix (Fin n) (Fin k) ℚ) (1 : Matrix (Fin n) (Fin n) ℚ) from
    (Matrix.fromBlocks_one).symm]
  rw [Matrix.toBlocks_fromBlocks₂₁]

private lemma block21 {k n : ℕ} (M : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℚ) (hM : M.det ≠ 0) :
    M.toBlocks₂₁ * M⁻¹.toBlocks₁₁ + M.toBlocks₂₂ * M⁻¹.toBlocks₂₁ = 0 := by
  have h : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  have h2 : (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) *
      (Matrix.fromBlocks M⁻¹.toBlocks₁₁ M⁻¹.toBlocks₁₂ M⁻¹.toBlocks₂₁ M⁻¹.toBlocks₂₂) = 1 := by
    rw [Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_toBlocks M⁻¹]
    exact h
  have h3 := congrArg Matrix.toBlocks₂₁ h2
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁, toBlocks₂₁_one] at h3
  exact h3

private lemma block22 {k n : ℕ} (M : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℚ) (hM : M.det ≠ 0) :
    M.toBlocks₂₁ * M⁻¹.toBlocks₁₂ + M.toBlocks₂₂ * M⁻¹.toBlocks₂₂ = 1 := by
  have h : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  have h2 : (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) *
      (Matrix.fromBlocks M⁻¹.toBlocks₁₁ M⁻¹.toBlocks₁₂ M⁻¹.toBlocks₂₁ M⁻¹.toBlocks₂₂) = 1 := by
    rw [Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_toBlocks M⁻¹]
    exact h
  have h3 := congrArg Matrix.toBlocks₂₂ h2
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂, toBlocks₂₂_one] at h3
  exact h3


/-- Rank refinement: if a block matrix is invertible but its bottom-right block is
singular, then the top-left block of its inverse is singular. -/
private lemma toBlocks₁₁_inv_det_eq_zero {k n : ℕ} (M : Matrix (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) ℚ)
    (hM : M.det ≠ 0) (h22 : M.toBlocks₂₂.det = 0) : (M⁻¹).toBlocks₁₁.det = 0 := by
  set X11 := M⁻¹.toBlocks₁₁
  set X12 := M⁻¹.toBlocks₁₂
  set X21 := M⁻¹.toBlocks₂₁
  set X22 := M⁻¹.toBlocks₂₂
  by_contra hX
  push_neg at hX
  set Y := X22 - X21 * X11⁻¹ * X12
  have hY : M.toBlocks₂₂ * Y = 1 := by
    have h1 := block22 M hM
    have h2 := block21 M hM
    have h2' : M.toBlocks₂₂ * X21 = -(M.toBlocks₂₁ * X11) := by
      have h := h2
      rw [add_comm] at h
      exact eq_neg_of_add_eq_zero_left h
    have h1' : M.toBlocks₂₂ * X22 = 1 - M.toBlocks₂₁ * X12 := by
      rw [← h1]; abel
    have hstep : M.toBlocks₂₂ * (X21 * X11⁻¹ * X12) = -(M.toBlocks₂₁ * X12) := by
      have hassoc : M.toBlocks₂₂ * (X21 * X11⁻¹ * X12) = (M.toBlocks₂₂ * X21) * X11⁻¹ * X12 := by
        simp only [Matrix.mul_assoc]
      calc M.toBlocks₂₂ * (X21 * X11⁻¹ * X12) = (M.toBlocks₂₂ * X21) * X11⁻¹ * X12 :=
            hassoc
        _ = (-(M.toBlocks₂₁ * X11)) * X11⁻¹ * X12 := by rw [h2']
        _ = -(M.toBlocks₂₁ * X12) := by
            rw [Matrix.neg_mul]
            have h : M.toBlocks₂₁ * X11 * X11⁻¹ = M.toBlocks₂₁ :=
              Matrix.mul_nonsing_inv_cancel_right (A := X11) M.toBlocks₂₁ (isUnit_iff_ne_zero.mpr hX)
            rw [h, Matrix.neg_mul]
    rw [Matrix.mul_sub, hstep, h1']
    abel
  have : M.toBlocks₂₂.det * Y.det = 1 := by rw [← Matrix.det_mul, hY, Matrix.det_one]
  rw [h22, zero_mul] at this
  exact zero_ne_one this



set_option maxHeartbeats 1600000 in
/-- Inverse-minor identity in the leading-minor form: for a nonsingular matrix,
`det((A⁻¹)[J|J]) * det A = det A[Jᶜ|Jᶜ]`. -/
private lemma inv_minor_identity_lead {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (J : Finset (Fin n)) (hJ : J.card = k) (hA : A.det ≠ 0) :
    ((A⁻¹).submatrix (J.orderEmbOfFin hJ) (J.orderEmbOfFin hJ)).det * A.det =
      (A.submatrix ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ]))
        ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ]))).det := by
  set M : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℚ := Matrix.fromBlocks
      (A.submatrix (J.orderEmbOfFin hJ) (J.orderEmbOfFin hJ))
      (A.submatrix (J.orderEmbOfFin hJ) ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ])))
      (A.submatrix ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ])) (J.orderEmbOfFin hJ))
      (A.submatrix ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ]))
        ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ])))
  have hAe : A = Matrix.reindex (blockEquiv J hJ) (blockEquiv J hJ) M := by
      ext x y
      show A x y = M ((blockEquiv J hJ).symm x) ((blockEquiv J hJ).symm y)
      have hx' : ∀ (a : Fin k), (blockEquiv J hJ) (Sum.inl a) = J.orderEmbOfFin hJ a := fun a => rfl
      have hy' : ∀ (b : Fin (n-k)), (blockEquiv J hJ) (Sum.inr b) =
          (Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ]) b := fun b => rfl
      rcases hx : (blockEquiv J hJ).symm x with a|a <;> rcases hy : (blockEquiv J hJ).symm y with b|b
      · rw [show x = J.orderEmbOfFin hJ a from by rw [← hx', ← hx, Equiv.apply_symm_apply]]
        rw [show y = J.orderEmbOfFin hJ b from by rw [← hx', ← hy, Equiv.apply_symm_apply]]
        rfl
      · rw [show x = J.orderEmbOfFin hJ a from by rw [← hx', ← hx, Equiv.apply_symm_apply]]
        rw [show y = (Finset.univ \ J).orderEmbOfFin _ b from by rw [← hy', ← hy, Equiv.apply_symm_apply]]
        rfl
      · rw [show x = (Finset.univ \ J).orderEmbOfFin _ a from by rw [← hy', ← hx, Equiv.apply_symm_apply]]
        rw [show y = J.orderEmbOfFin hJ b from by rw [← hx', ← hy, Equiv.apply_symm_apply]]
        rfl
      · rw [show x = (Finset.univ \ J).orderEmbOfFin _ a from by rw [← hy', ← hx, Equiv.apply_symm_apply]]
        rw [show y = (Finset.univ \ J).orderEmbOfFin _ b from by rw [← hy', ← hy, Equiv.apply_symm_apply]]
        rfl
  have hMdet : A.det = M.det := by
    rw [hAe, Matrix.det_reindex_self]
  have hsub : (A⁻¹).submatrix (J.orderEmbOfFin hJ) (J.orderEmbOfFin hJ) = M⁻¹.toBlocks₁₁ := by
    rw [show A = Matrix.reindex (blockEquiv J hJ) (blockEquiv J hJ) M from hAe]
    rw [Matrix.inv_reindex]
    ext a b
    show M⁻¹ ((blockEquiv J hJ).symm (J.orderEmbOfFin hJ a))
        ((blockEquiv J hJ).symm (J.orderEmbOfFin hJ b)) = M⁻¹.toBlocks₁₁ a b
    have h1 : (blockEquiv J hJ).symm (J.orderEmbOfFin hJ a) = Sum.inl a := by
      apply (blockEquiv J hJ).injective
      rw [Equiv.apply_symm_apply]
      rfl
    have h2 : (blockEquiv J hJ).symm (J.orderEmbOfFin hJ b) = Sum.inl b := by
      apply (blockEquiv J hJ).injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h1, h2]
    rfl
  have hMne : M.det ≠ 0 := by rwa [← hMdet]
  have h22eq : (A.submatrix ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ]))
        ((Finset.univ \ J).orderEmbOfFin (by rw [card_compl, hJ]))).det = M.toBlocks₂₂.det := rfl
  rw [hsub, hMdet, h22eq]
  by_cases h22 : M.toBlocks₂₂.det = 0
  · rw [toBlocks₁₁_inv_det_eq_zero M hMne h22]
    rw [h22]
    rw [zero_mul]
  · exact fromBlocks_inv_toBlocks₁₁_det_mul _ _ _ _ h22 hMne



/-- The determinant of a square submatrix of the identity selecting rows along an
injective `e` is the sign of `e`. -/
private lemma det_one_submatrix_eq_sign {n : ℕ} (e : Fin n → Fin n)
    (he : Function.Injective e) :
    ((1 : Matrix (Fin n) (Fin n) ℚ).submatrix e id).det =
      (Equiv.Perm.sign
        (Equiv.ofBijective e (Fintype.bijective_iff_injective_and_card e |>.mpr ⟨he, rfl⟩)) : ℚ) := by
  set e' := Equiv.ofBijective e (Fintype.bijective_iff_injective_and_card e |>.mpr ⟨he, rfl⟩) with he'
  have heq : (fun a => e a) = e' := by
    funext x
    exact (Equiv.ofBijective_apply e _ x).symm
  have hsub : (1 : Matrix (Fin n) (Fin n) ℚ).submatrix e id =
      (1 : Matrix (Fin n) (Fin n) ℚ).submatrix e' id := by
    congr 1
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]



/-- Permuting rows and columns along permutations multiplies the determinant by the
product of their signs. -/
private lemma det_submatrix_perm_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (r c : Equiv.Perm (Fin n)) :
    (A.submatrix r c).det = (Equiv.Perm.sign r : ℚ) * (Equiv.Perm.sign c : ℚ) * A.det := by
  have h1 : A.submatrix r c = (A.submatrix r id).submatrix id c := rfl
  rw [h1, Matrix.det_permute']
  have hrow : (A.submatrix r id).det = (Equiv.Perm.sign r : ℚ) * A.det := by
    have hT : (A.submatrix r id)ᵀ = (Aᵀ).submatrix id r := rfl
    rw [show A.submatrix r id = ((A.submatrix r id)ᵀᵀ) from (Matrix.transpose_transpose _).symm]
    rw [Matrix.det_transpose, hT, Matrix.det_permute']
    have hAT : Aᵀ.det = A.det := by rw [Matrix.det_transpose]
    rw [hAT, mul_comm]
  rw [hrow]
  ring

/-- Removing a single element from a finite set complement: `(S \ {s})ᶜ = insert s Sᶜ`. -/
private lemma compl_erase_eq_insert {n : ℕ} (S : Finset (Fin n)) (s : Fin n) (hs : s ∈ S) :
    Finset.univ \ (S \ {s}) = insert s (Finset.univ \ S) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  tauto



/-- The cofactor formula for entries of the adjugate over the integers. -/
private lemma adjugate_entry_eq_int {m : ℕ} (A : Matrix (Fin (m+2)) (Fin (m+2)) ℤ)
    (u v : Fin (m+2)) :
    adjugate (m+2) A u v =
      (-1 : ℤ) ^ ((u : ℕ) + (v : ℕ)) *
        (A.submatrix v.succAbove u.succAbove).det := by
  show A.adjugate u v = _
  rw [Matrix.adjugate_apply]
  rw [Matrix.det_succ_row (A.updateRow v (Pi.single u 1)) v]
  rw [Finset.sum_eq_single u]
  · rw [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
    have hM : ((A.updateRow v (Pi.single u 1)).submatrix v.succAbove u.succAbove) =
        A.submatrix v.succAbove u.succAbove := by
      ext a b
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
      rw [Matrix.updateRow_ne (Fin.succAbove_ne v a)]
    rw [hM]
    rw [Nat.add_comm (v : ℕ) (u : ℕ)]
  · intro b _ hb
    have h1 : A.updateRow v (Pi.single u 1) v b = 0 := by
      rw [Matrix.updateRow_self]
      exact Pi.single_eq_of_ne hb 1
    rw [h1]
    ring
  · intro hu
    exact absurd (Finset.mem_univ u) hu




/-- Splitting a sum over `Fin (k+1)` into the sum over `castSucc` plus the last term. -/
private lemma sum_castSucc_add_last {n k : ℕ} (i : Fin (k+1) → Fin n) :
    (∑ q : Fin k, ((i q.castSucc : Fin n) : ℕ)) + (i (Fin.last k) : ℕ) =
      (∑ q : Fin (k+1), ((i q : Fin n) : ℕ)) := by
  rw [← Fin.sum_univ_castSucc (f := fun q : Fin (k+1) => ((i q : Fin n) : ℕ))]



/-- Row expansion of a square submatrix of a rectangular matrix along its last row. -/
private lemma det_submatrix_row_expand_gen {n N : ℕ} (A : Matrix (Fin (N+1)) (Fin n) ℤ)
    (c : Fin (N+1) → Fin n) (hc : StrictMono c) :
    (A.submatrix id c).det =
      ∑ p : Fin (N+1), (-1 : ℤ) ^ ((p : ℕ) + N) * A (Fin.last N) (c p) *
        (A.submatrix Fin.castSucc (fun q => c (p.succAbove q))).det := by
  have h := Matrix.det_succ_row (A.submatrix id c) (Fin.last N)
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro p _
  have hval : ((Fin.last N : Fin (N+1)) : ℕ) = N := rfl
  have h3 : (A.submatrix id c).submatrix (Fin.last N).succAbove p.succAbove =
      A.submatrix Fin.castSucc (fun q => c (p.succAbove q)) := by
    ext a b
    simp only [Matrix.submatrix_apply, id_eq]
    congr 1
    exact Fin.succAbove_last_apply a
  rw [h3]
  rw [show (A.submatrix id c) (Fin.last N) p = A (Fin.last N) (c p) from rfl]
  rw [hval, Nat.add_comm N (p : ℕ)]



/-- The complement of the image of `r ∘ castSucc` is the complement of the image of `r`
together with the last value: `(r∘castSucc)ᶜ = insert (r (last k)) (rᶜ)`. -/
private lemma image_compl_castSucc_eq_insert {n k : ℕ} (r : Fin (k+1) → Fin n)
    (hr : StrictMono r) :
    (Finset.univ \ Finset.image (fun q : Fin k => r q.castSucc) Finset.univ) =
      insert (r (Fin.last k)) (Finset.univ \ Finset.image r Finset.univ) := by
  have h1 : Finset.image r Finset.univ =
      insert (r (Fin.last k)) (Finset.image (fun q : Fin k => r q.castSucc) Finset.univ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨p, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last p with ⟨q, hq⟩ | hp
      · right
        exact ⟨q, by rw [hq]⟩
      · left
        rw [hp]
    · rintro (rfl | ⟨q, rfl⟩)
      · exact ⟨Fin.last k, rfl⟩
      · exact ⟨q.castSucc, rfl⟩
  have h2 : r (Fin.last k) ∉ Finset.image (fun q : Fin k => r q.castSucc) Finset.univ := by
    intro hmem
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hmem
    exact Fin.castSucc_ne_last q (hr.injective hq)
  have h3 : Finset.univ \ Finset.image r Finset.univ =
      (Finset.univ \ Finset.image (fun q : Fin k => r q.castSucc) Finset.univ) \ {r (Fin.last k)} := by
    rw [h1, Finset.sdiff_insert]
    rw [Finset.erase_eq]
  rw [h3]
  rw [show (Finset.univ \ Finset.image (fun q : Fin k => r q.castSucc) Finset.univ) \ {r (Fin.last k)} =
      (Finset.univ \ Finset.image (fun q : Fin k => r q.castSucc) Finset.univ).erase (r (Fin.last k))
      from (Finset.erase_eq _ _).symm]
  have hmem : r (Fin.last k) ∈ Finset.univ \ Finset.image (fun q : Fin k => r q.castSucc) Finset.univ :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩
  exact (Finset.insert_erase hmem).symm



/-- The exponent bookkeeping of the induction step: the total sign of the `p`-th term,
after substituting the inductive hypothesis for the `k`-minor, is that of
`(∑ i + ∑ j) + k + p`. -/
private lemma exponent_induction_step {n k : ℕ} (i j : Fin (k+1) → Fin n) (p : Fin (k+1)) :
    ((p : ℕ) + k) + ((i (Fin.last k) : ℕ) + (j p : ℕ)) +
      ((∑ q : Fin k, ((j (p.succAbove q) : Fin n) : ℕ)) +
        (∑ q : Fin k, ((i q.castSucc : Fin n) : ℕ))) =
    ((∑ x : Fin (k+1), ((i x : Fin n) : ℕ)) + (∑ x : Fin (k+1), ((j x : Fin n) : ℕ))) +
      k + (p : ℕ) := by
  have h1 := Fin.sum_univ_castSucc (f := fun q : Fin (k+1) => ((i q : Fin n) : ℕ))
  have h2 := Fin.sum_univ_succAbove (f := fun q : Fin (k+1) => ((j q : Fin n) : ℕ)) p
  omega



/-- The sign of a composition of permutations is the product of the signs. -/
private lemma sign_symm_trans {n : ℕ} (e f : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (e.symm.trans f) = Equiv.Perm.sign e * Equiv.Perm.sign f := by
  have h : (e.symm.trans f) = (f * e.symm) := by
    ext x
    rfl
  rw [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_symm, mul_comm]


/-- General Laplace expansion along a row set `R` (of size `k`), summed over all column
sets of size `k`; obtained from the column version applied to `Aᵀ`. -/
private lemma laplace_row_selected {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (R : Finset (Fin n)) (hR : R.card = k) :
    A.det = ∑ I : {I : Finset (Fin n) // I.card = k},
      Matrix.det (A.submatrix (R.orderEmbOfFin hR) (I.1.orderEmbOfFin I.2)) *
        (-1 : ℤ) ^ ((∑ x ∈ R, (x : ℕ)) + ∑ x ∈ I.1, (x : ℕ)) *
        det (n - k) ((submatrixDel A R I.1).transpose.submatrix
          (finCongr (by rw [I.2])) (finCongr (by rw [hR]))) := by
  have h := laplace_selected_columns n hn k hk hkn Aᵀ R hR
  rw [show det n Aᵀ = detRec n Aᵀ from rfl, det_eq_mathlib, Matrix.det_transpose] at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro I _
  have h1 : submatrixSel k k Aᵀ (I.1.orderEmbOfFin I.2) (R.orderEmbOfFin hR) =
      (A.submatrix (R.orderEmbOfFin hR) (I.1.orderEmbOfFin I.2))ᵀ := by
    ext a b
    rfl
  rw [h1]
  rw [show det k (A.submatrix (R.orderEmbOfFin hR) (I.1.orderEmbOfFin I.2))ᵀ =
      Matrix.det (A.submatrix (R.orderEmbOfFin hR) (I.1.orderEmbOfFin I.2))ᵀ from
    det_eq_mathlib k _]
  rw [Matrix.det_transpose]
  rw [show (∑ i ∈ I.1, ((i : Fin n) : ℕ)) + (∑ i ∈ R, ((i : Fin n) : ℕ)) =
      (∑ x ∈ R, ((x : Fin n) : ℕ)) + (∑ x ∈ I.1, ((x : Fin n) : ℕ)) from Nat.add_comm _ _]
  rw [show (submatrixDel Aᵀ I.1 R) = (submatrixDel A R I.1)ᵀ from by
    ext a b
    simp only [submatrixDel, Matrix.submatrix_apply, Matrix.transpose_apply]]



/-- If a column of a square matrix is a scalar multiple of a standard unit vector, the
determinant factors into that scalar, a sign, and the complementary minor. -/
private lemma det_eq_mul_det_succAbove_col {m : ℕ} (M : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (lam : ℤ) (c0 r0 : Fin (m+1)) (h : ∀ u, M u c0 = lam * if u = r0 then 1 else 0) :
    M.det = lam * (-1 : ℤ) ^ ((r0 : ℕ) + (c0 : ℕ)) *
      (M.submatrix r0.succAbove c0.succAbove).det := by
  rw [Matrix.det_succ_column M c0]
  rw [Finset.sum_eq_single r0]
  · rw [h r0, if_pos rfl, mul_one]
    ring
  · intro b _ hb
    rw [h b, if_neg hb]
    ring
  · intro hb
    exact absurd (Finset.mem_univ r0) hb



/-- The image of `r ∘ castSucc` is the image of `r` with its last value removed. -/
private lemma image_castSucc_eq_erase {n k : ℕ} (r : Fin (k+1) → Fin n) (hr : StrictMono r) :
    Finset.image (fun q : Fin k => r q.castSucc) Finset.univ =
      (Finset.image r Finset.univ).erase (r (Fin.last k)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨?_, ⟨q.castSucc, hq⟩⟩
    rw [← hq]
    exact fun h => Fin.castSucc_ne_last q (hr.injective h)
  · rintro ⟨hx, q, hq⟩
    have hq' : q ≠ Fin.last k := by
      intro h
      exact hx (h ▸ hq.symm)
    have hlt : (q : ℕ) < k := by
      have h1 : (q : ℕ) < k + 1 := q.isLt
      have h2 : (q : ℕ) ≠ k := fun h => hq' (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
    refine ⟨⟨q, hlt⟩, ?_⟩
    show r (Fin.castSucc ⟨q, hlt⟩) = x
    rw [show Fin.castSucc ⟨q, hlt⟩ = q from Fin.ext rfl, hq]



/-- The increasing enumeration of the complement of an injective selection. -/
noncomputable def complementEmb {n k : ℕ} (i : Fin k → Fin n) (hi : Function.Injective i) :
    Fin (n - k) → Fin n :=
  (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
    (by rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_image_of_injective _ hi,
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin])



/-- The position of a newly inserted element in the sorted enumeration of `insert x S`. -/
private lemma orderEmb_insert_index_exists {N s : ℕ} (S : Finset (Fin N)) (hS : S.card = s)
    (x : Fin N) (hx : x ∉ S) :
    ∃ idx : Fin (s+1), (insert x S).orderEmbOfFin
      (by rw [Finset.card_insert_of_notMem hx, hS]) idx = x := by
  have hmem : x ∈ insert x S := Finset.mem_insert_self x S
  have hrange : x ∈ Set.range ((insert x S).orderEmbOfFin
      (by rw [Finset.card_insert_of_notMem hx, hS])) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr hmem
  exact hrange



/-- Two cardinality proofs give the same ordered enumeration. -/
private lemma orderEmbOfFin_proof_irrel {N : ℕ} (S : Finset (Fin N)) {k : ℕ} (h1 h2 : S.card = k) :
    S.orderEmbOfFin h1 = S.orderEmbOfFin h2 :=
  RelEmbedding.ext (funext_iff.mp (Finset.orderEmbOfFin_unique h1
    (fun x => Finset.orderEmbOfFin_mem _ _ _) (S.orderEmbOfFin h2).strictMono).symm)

/-- Skipping the position of an inserted element from the ordered enumeration of
`insert x S` gives the ordered enumeration of `S`. -/
private lemma orderEmb_insert_succAbove {N s : ℕ} (S : Finset (Fin N)) (hS : S.card = s)
    (x : Fin N) (hx : x ∉ S) (idx : Fin (s+1))
    (hidx : (insert x S).orderEmbOfFin (by rw [Finset.card_insert_of_notMem hx, hS]) idx = x)
    (q : Fin s) :
    ((insert x S).orderEmbOfFin (by rw [Finset.card_insert_of_notMem hx, hS]))
        (idx.succAbove q) = S.orderEmbOfFin hS q := by
  have hmem : ∀ q, (insert x S).orderEmbOfFin (by rw [Finset.card_insert_of_notMem hx, hS])
      (idx.succAbove q) ∈ S := by
    intro q
    have h1 : (insert x S).orderEmbOfFin (by rw [Finset.card_insert_of_notMem hx, hS])
        (idx.succAbove q) ∈ insert x S := Finset.orderEmbOfFin_mem _ _ _
    rw [Finset.mem_insert] at h1
    rcases h1 with h | h
    · exfalso
      apply Fin.succAbove_ne idx q
      have hEq : ((insert x S).orderEmbOfFin (by rw [Finset.card_insert_of_notMem hx, hS]))
          (idx.succAbove q) = ((insert x S).orderEmbOfFin (by rw [Finset.card_insert_of_notMem hx, hS])) idx := by
        rw [h, hidx]
      exact (Finset.orderEmbOfFin _ _).injective hEq
    · exact h
  have hu := Finset.orderEmbOfFin_unique hS hmem
    (fun a b hab => ((insert x S).orderEmbOfFin _).strictMono (Fin.strictMono_succAbove idx hab))
  rw [← hu]



/-- Index glue for the iterated expansion: skipping the position of `r (last s)` from the
complement enumeration of `insert (r (last s)) (image r)ᶜ` gives the complement enumeration
of `r`. -/
private lemma row_glue {n s : ℕ} (r : Fin (s+1) → Fin n) (hr : StrictMono r)
    (hT : (Finset.univ \ Finset.image r Finset.univ).card = n - (s+1))
    (hx : r (Fin.last s) ∉ Finset.univ \ Finset.image r Finset.univ) :
    ∃ idx : Fin ((n - (s+1)) + 1), ∀ q : Fin (n - (s+1)),
        (insert (r (Fin.last s)) (Finset.univ \ Finset.image r Finset.univ)).orderEmbOfFin
          (by rw [Finset.card_insert_of_notMem hx, hT]) (idx.succAbove q) =
        (Finset.univ \ Finset.image r Finset.univ).orderEmbOfFin hT q := by
  obtain ⟨idx, hidx⟩ := orderEmb_insert_index_exists
    (Finset.univ \ Finset.image r Finset.univ) hT (r (Fin.last s)) hx
  exact ⟨idx, fun q => orderEmb_insert_succAbove _ hT _ hx idx hidx q⟩


set_option maxHeartbeats 1600000 in
/-- Row expansion of a minor of the adjugate along the last row: the `(k+1)`-minor is a
sum of entries times `k`-minors. -/
private lemma det_submatrix_row_expand {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (r c : Fin (N+1) → Fin n) (hr : StrictMono r) (hc : StrictMono c) :
    (A.submatrix r c).det =
      ∑ p : Fin (N+1), (-1 : ℤ) ^ ((p : ℕ) + N) * A (r (Fin.last N)) (c p) *
        (A.submatrix (fun q => r q.castSucc) (fun q => c (p.succAbove q))).det := by
  have h := Matrix.det_succ_row (A.submatrix r c) (Fin.last N)
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro p _
  have hval : ((Fin.last N : Fin (N+1)) : ℕ) = N := rfl
  have h3 : (A.submatrix r c).submatrix (Fin.last N).succAbove p.succAbove =
      A.submatrix (fun q => r q.castSucc) (fun q => c (p.succAbove q)) := by
    ext q s
    simp only [Matrix.submatrix_apply]
    congr 2
    exact Fin.succAbove_last_apply q
  rw [h3]
  rw [show (A.submatrix r c) (Fin.last N) p = A (r (Fin.last N)) (c p) from rfl]
  rw [hval, Nat.add_comm N (p : ℕ)]


private lemma det_adjugate_submatrix_row_expand {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin (k+1) → Fin n) (hi : StrictMono i) (hj : StrictMono j) :
    ((adjugate n A).submatrix i j).det =
      ∑ p : Fin (k+1), (-1 : ℤ) ^ ((p : ℕ) + k) *
        (adjugate n A) (i (Fin.last k)) (j p) *
        ((adjugate n A).submatrix (fun q => i q.castSucc)
          (fun q => j (p.succAbove q))).det := by
  have h := Matrix.det_succ_row ((adjugate n A).submatrix i j) (Fin.last k)
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro p _
  have hval : ((Fin.last k : Fin (k+1)) : ℕ) = k := rfl
  have h3 : ((adjugate n A).submatrix i j).submatrix (Fin.last k).succAbove p.succAbove =
      (adjugate n A).submatrix (fun q => i q.castSucc) (fun q => j (p.succAbove q)) := by
    ext q r
    simp only [Matrix.submatrix_apply]
    congr 2
    exact Fin.succAbove_last_apply q
  rw [h3]
  rw [show ((adjugate n A).submatrix i j) (Fin.last k) p =
      (adjugate n A) (i (Fin.last k)) (j p) from rfl]
  rw [hval, Nat.add_comm k (p : ℕ)]


private lemma det_adjugate_submatrix_eq_zero_of_det_eq_zero {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det = 0) (hk : 1 < k) (i j : Fin k → Fin n) :
    ((adjugate n A).submatrix i j).det = 0 := by
  set Aq : Matrix (Fin n) (Fin n) ℚ := A.map (Int.castRingHom ℚ) with hAq
  have hAqdet : Aq.det = 0 := by
    have hdet : Aq.det = (A.det : ℚ) := by
      change (RingHom.mapMatrix (Int.castRingHom ℚ) A).det = _
      rw [← RingHom.map_det]
      rfl
    rw [hdet, hA]
    simp
  have hrank : Aq.adjugate.rank ≤ 1 := adjugate_rank_le_one_of_det_eq_zero Aq hAqdet
  have hsub : (Aq.adjugate.submatrix i j).rank ≤ 1 := le_trans (rank_submatrix_le' _ _ _) hrank
  have hlt : (Aq.adjugate.submatrix i j).rank < k := lt_of_le_of_lt hsub hk
  have hdetq : (Aq.adjugate.submatrix i j).det = 0 := det_eq_zero_of_rank_lt _ hlt
  have hmap : ((adjugate n A).submatrix i j).map (Int.castRingHom ℚ) = Aq.adjugate.submatrix i j := by
    have hsub : ((adjugate n A).submatrix i j).map (Int.castRingHom ℚ) =
        (A.adjugate.map (Int.castRingHom ℚ)).submatrix i j := by
      simp [adjugate, Matrix.submatrix_map]
    rw [hsub]
    rw [show A.adjugate.map (Int.castRingHom ℚ) = Aq.adjugate from by
      rw [hAq, ← RingHom.mapMatrix_apply]
      exact (Int.castRingHom ℚ).map_adjugate A]
  have hcast : ((((adjugate n A).submatrix i j).det : ℤ) : ℚ) = 0 := by
    have h := RingHom.map_det (Int.castRingHom ℚ) ((adjugate n A).submatrix i j)
    rw [show ((Int.castRingHom ℚ).mapMatrix ((adjugate n A).submatrix i j)) =
        ((adjugate n A).submatrix i j).map (Int.castRingHom ℚ) from rfl] at h
    rw [hmap] at h
    have h' : (Int.castRingHom ℚ) (((adjugate n A).submatrix i j).det) =
        (Aq.adjugate.submatrix i j).det := h
    exact h'.trans hdetq
  exact_mod_cast hcast


private theorem det_adjugate_submatrix_of_det_eq_zero {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hk : 2 ≤ k) (i j : Fin k → Fin n) (hA : A.det = 0) :
    ((adjugate n A).submatrix i j).det = 0 :=
  det_adjugate_submatrix_eq_zero_of_det_eq_zero A hA (by omega) i j

private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) : f = id := by
  funext x
  exact le_antisymm hf.apply_le hf.le_apply

private theorem det_adjugate_submatrix_top (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hk : 0 < n) (i j : Fin n → Fin n) (hi : StrictMono i) (hj : StrictMono j) :
    ((adjugate n A).submatrix i j).det =
      A.det ^ (n - 1) * (-1 : ℤ) ^ (∑ p : Fin n, ((j p : ℕ) + (i p : ℕ))) *
        (A.submatrix
          (fun x : Fin (n - n) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
              Fintype.card_fin]) x)
          (fun y : Fin (n - n) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
              Fintype.card_fin]) y)).det := by
  have hdet : (A.submatrix
        (fun x : Fin (n - n) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
          (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
            Fintype.card_fin]) x)
        (fun y : Fin (n - n) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
          (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
            Fintype.card_fin]) y)).det = 1 :=
    Matrix.det_eq_one_of_card_eq_zero (by simp)
  have hi' : i = id := strictMono_fin_eq_id hi
  have hj' : j = id := strictMono_fin_eq_id hj
  subst hi'
  subst hj'
  rw [Matrix.submatrix_id_id, det_adjugate, hdet, mul_one]
  have hsum : (∑ p : Fin n, (((id : Fin n → Fin n) p : ℕ) + ((id : Fin n → Fin n) p : ℕ))) =
      2 * (∑ p : Fin n, (p : ℕ)) := by
    simp only [id_eq]
    rw [Finset.sum_add_distrib]
    ring
  rw [hsum, pow_mul]
  norm_num

private lemma exists_col_multiple_of_rank_le_one {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℚ) (h : M.rank ≤ 1) :
    ∃ s : Fin n, ∀ j : Fin n, ∃ m : ℚ, ∀ i : Fin n, M i j = m * M i s := by
  have hrn : Module.finrank ℚ (Submodule.span ℚ (Set.range M.col)) ≤ 1 := by
    rwa [← Matrix.rank_eq_finrank_span_cols]
  by_cases hbot : Submodule.span ℚ (Set.range M.col) = ⊥
  · refine ⟨⟨0, hn⟩, fun j => ⟨0, fun i => ?_⟩⟩
    have hj : M.col j ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := by rw [← hbot]; exact Submodule.subset_span ⟨j, rfl⟩
    have h0 : M.col ⟨0, hn⟩ ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := by rw [← hbot]; exact Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
    rw [Submodule.mem_bot] at hj h0
    have hji := congrFun hj i
    have h0i := congrFun h0 i
    simp only [col_apply, Pi.zero_apply] at hji h0i
    rw [hji, h0i]
    simp
  · obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hrn
    obtain ⟨j0, hj0⟩ : ∃ j0, M.col j0 ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hbot
      rw [Submodule.span_eq_bot]
      intro x hx
      obtain ⟨j, rfl⟩ := hx
      exact hc j
    have hcolv : ∀ j, ∃ c : ℚ, M.col j = c • (v : Fin n → ℚ) := by
      intro j
      have hj : M.col j ∈ Submodule.span ℚ (Set.range M.col) := Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := hv ⟨M.col j, hj⟩
      exact ⟨c, by simpa using (congrArg Subtype.val hc).symm⟩
    choose b hb using hcolv
    have hvne : (v : Fin n → ℚ) ≠ 0 := by
      intro hv0
      have h : M.col j0 = 0 := by
        rw [hb j0, hv0, smul_zero]
      exact hj0 h
    obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hj0
      rw [hb j0]
      simp only [hc j0, zero_smul]
    exact ⟨s, fun j => ⟨b j / b s, fun i => by
      have hj := congrFun (hb j) i
      have hsj := congrFun (hb s) i
      simp only [col_apply, Pi.smul_apply, smul_eq_mul] at hj hsj
      rw [hj, hsj]
      field_simp
      ring⟩⟩



theorem adjugate_columns_dependent (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det = 0) :
    ∃ s : Fin n, ∀ j : Fin n, ∃ m : ℚ, ∀ i : Fin n,
      (adjugate n A i j : ℚ) = m * adjugate n A i s := by
  let Aq : Matrix (Fin n) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
  have hAq : Aq.det = 0 := by
    have hdet : Aq.det = (A.det : ℚ) := by
      change (RingHom.mapMatrix (Int.castRingHom ℚ) A).det = _
      rw [← RingHom.map_det]
      rfl
    rw [hdet, hA]
    simp
  have hrank : Aq.adjugate.rank ≤ 1 := by
    have hrange : LinearMap.range Aq.adjugate.mulVecLin ≤ LinearMap.ker Aq.mulVecLin := by
      intro v hv
      obtain ⟨w, rfl⟩ := hv
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
        Matrix.mul_adjugate, hAq, zero_smul]
      simp
    have h2 := Submodule.finrank_mono hrange
    have hsum := LinearMap.finrank_range_add_finrank_ker Aq.mulVecLin
    have hdim : Module.finrank ℚ (Fin n → ℚ) = n := by simp
    have hb : Module.finrank ℚ ↥(LinearMap.range Aq.adjugate.mulVecLin) = Aq.adjugate.rank := rfl
    have ha : Module.finrank ℚ ↥(LinearMap.range Aq.mulVecLin) = Aq.rank := rfl
    rw [hb] at h2
    rw [ha, hdim] at hsum
    by_cases hcase1 : Aq.rank + 2 ≤ n
    · rw [adjugate_eq_zero_of_rank_add_two_le Aq hcase1, Matrix.rank_zero] at h2 ⊢
      exact Nat.zero_le _
    · push_neg at hcase1
      have hlt : Aq.rank < n := rank_lt_of_det_eq_zero Aq hAq
      have hker : Module.finrank ℚ ↥(LinearMap.ker Aq.mulVecLin) = 1 := by omega
      have := h2
      omega
  obtain ⟨s, hs⟩ := exists_col_multiple_of_rank_le_one hn Aq.adjugate hrank
  refine ⟨s, fun j => ?_⟩
  obtain ⟨m, hm⟩ := hs j
  refine ⟨m, fun i => ?_⟩
  have hcast : Aq.adjugate = A.adjugate.map (Int.castRingHom ℚ) := by
    have := RingHom.map_adjugate (Int.castRingHom ℚ) A
    exact this.symm
  have h1 := hm i
  rw [hcast] at h1
  simpa using h1

/-! ## Block multiplication -/

/-- Block multiplication of matrices,
`[A₁₁ A₁₂; A₂₁ A₂₂] · [B₁₁ B₁₂; B₂₁ B₂₂] =
 [A₁₁B₁₁ + A₁₂B₂₁, A₁₁B₁₂ + A₁₂B₂₂; A₂₁B₁₁ + A₂₂B₂₁, A₂₁B₁₂ + A₂₂B₂₂]`. -/
theorem fromBlocks_mul {r₁ r₂ u₁ u₂ c₁ c₂ : ℕ}
    (A₁₁ : Matrix (Fin r₁) (Fin u₁) ℤ) (A₁₂ : Matrix (Fin r₁) (Fin u₂) ℤ)
    (A₂₁ : Matrix (Fin r₂) (Fin u₁) ℤ) (A₂₂ : Matrix (Fin r₂) (Fin u₂) ℤ)
    (B₁₁ : Matrix (Fin u₁) (Fin c₁) ℤ) (B₁₂ : Matrix (Fin u₁) (Fin c₂) ℤ)
    (B₂₁ : Matrix (Fin u₂) (Fin c₁) ℤ) (B₂₂ : Matrix (Fin u₂) (Fin c₂) ℤ) :
    Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      Matrix.fromBlocks (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  exact Matrix.fromBlocks_multiply A₁₁ A₁₂ A₂₁ A₂₂ B₁₁ B₁₂ B₂₁ B₂₂
/-! ## Block matrices and the Schur complement -/

/-- Schur-complement formula for the determinant of a block matrix over a field, with invertible
bottom-right block: `det [A B; C D] = det D * det (A - B * D⁻¹ * C)`. -/
private theorem det_schur {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {R : Type*} [Field R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hD : D.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  haveI : Invertible D := Matrix.invertibleOfIsUnitDet (A := D) (isUnit_iff_ne_zero.mpr hD)
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]

/-- The top-left block of the inverse of `[A B; C D]` over a field (with invertible `D`) is the
inverse of the Schur complement `A - B * D⁻¹ * C`. -/
private theorem inv_fromBlocks_top_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {R : Type*} [Field R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (hD : D.det ≠ 0) (hS : (A - B * D⁻¹ * C).det ≠ 0) :
    (Matrix.fromBlocks A B C D)⁻¹.toBlocks₁₁ = (A - B * D⁻¹ * C)⁻¹ := by
  haveI : Invertible D := Matrix.invertibleOfIsUnitDet (A := D) (isUnit_iff_ne_zero.mpr hD)
  haveI : Invertible (A - B * ⅟ D * C) :=
    Matrix.invertibleOfIsUnitDet (A := A - B * ⅟ D * C) (by
      rw [Matrix.invOf_eq_nonsing_inv]
      exact isUnit_iff_ne_zero.mpr hS)
  haveI : Invertible (Matrix.fromBlocks A B C D) := Matrix.fromBlocks₂₂Invertible A B C D
  rw [show (Matrix.fromBlocks A B C D)⁻¹ = ⅟ (Matrix.fromBlocks A B C D) from
    (Matrix.invOf_eq_nonsing_inv _).symm]
  rw [Matrix.invOf_fromBlocks₂₂_eq, Matrix.toBlocks_fromBlocks₁₁]
  have h : A - B * D⁻¹ * C = A - B * ⅟ D * C := by rw [Matrix.invOf_eq_nonsing_inv]
  rw [h, Matrix.invOf_eq_nonsing_inv]
/-! ## Reindexing and sign bookkeeping -/

/-- Permuting the rows of a square matrix multiplies its determinant by the sign of the
permutation. -/
private lemma det_submatrix_perm_left {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (e : Equiv.Perm (Fin n)) :
    (A.submatrix e id).det = (Equiv.Perm.sign e : R) * A.det :=
  Matrix.det_permute e A

/-- Permuting the columns of a square matrix multiplies its determinant by the sign of the
permutation. -/
private lemma det_submatrix_perm_right {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (e : Equiv.Perm (Fin n)) :
    (A.submatrix id e).det = (Equiv.Perm.sign e : R) * A.det :=
  Matrix.det_permute' e A

/-- Permuting rows and columns by the same permutation leaves the determinant unchanged. -/
private lemma det_submatrix_perm_perm_self {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (e : Equiv.Perm (Fin n)) :
    (A.submatrix e e).det = A.det :=
  Matrix.det_submatrix_equiv_self e A

/-- The sign of a permutation of `Fin n` is `-1` to the number of inversions. -/
private lemma sign_eq_neg_one_pow_inversion_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ σ p.2 < σ p.1)).card := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio σ]
  rw [show (∏ j : Fin n, ∏ i ∈ Finset.Iio j, (if σ i < σ j then (1 : ℤˣ) else -1)) =
      ∏ p ∈ Finset.univ.sigma (fun j : Fin n => Finset.Iio j),
        (if σ p.2 < σ p.1 then (1 : ℤˣ) else -1) from Finset.prod_sigma' _ _ _]
  have hpt : ∀ p ∈ Finset.univ.sigma (fun j : Fin n => Finset.Iio j),
      (if σ p.2 < σ p.1 then (1 : ℤˣ) else -1) =
      (-1 : ℤˣ) ^ (if σ p.1 < σ p.2 then 1 else 0) := by
    intro p hp
    rw [Finset.mem_sigma] at hp
    have hlt : p.2 < p.1 := Finset.mem_Iio.mp hp.2
    have hne : σ p.2 ≠ σ p.1 := σ.injective.ne (Fin.ne_of_lt hlt)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le), pow_zero]
    · rw [if_neg (not_lt.mpr h.le), if_pos h, pow_one]
  rw [Finset.prod_congr rfl hpt, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [show (Finset.univ.sigma (fun j : Fin n => Finset.Iio j)) =
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).map
        (Equiv.sigmaEquivProd (Fin n) (Fin n)).symm.toEmbedding from by
    ext ⟨a, b⟩
    simp [Finset.mem_Iio]]
  rw [Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_symm_apply,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show (∑ x ∈ (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)),
      (if σ x.1 < σ x.2 then 1 else 0)) =
      ∑ x ∈ (Finset.univ : Finset (Fin n × Fin n)),
        (if x.2 < x.1 ∧ σ x.1 < σ x.2 then 1 else 0) from by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ _
    by_cases h : b < a <;> by_cases h' : σ a < σ b <;> simp [h, h']]
  rw [Finset.sum_boole]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨(b, a), ⟨hp.1, hp.2⟩, rfl⟩

private lemma shuffle_sign_aux {k m n : ℕ} (h : k + m = n) (e : Fin k ⊕ Fin m ≃ Fin n)
    (hl : StrictMono (e ∘ Sum.inl)) (hr : StrictMono (e ∘ Sum.inr)) :
    Equiv.Perm.sign ((finSumFinEquiv.trans (finCongr h)).symm.trans e) =
      (-1) ^ (∑ a, (e (.inl a) : ℕ) + ∑ a : Fin k, (a : ℕ)) := by
  have hl' (a b) : e (.inl a) < e (.inl b) ↔ a < b := hl.lt_iff_lt
  have hr' (a b) : e (.inr a) < e (.inr b) ↔ a < b := hr.lt_iff_lt
  have h₁ (a b : Fin k) : Fin.castAdd m a < Fin.castAdd m b ↔ a < b := Iff.rfl
  have h₂ (a : Fin k) (b : Fin m) : Fin.castAdd m a < Fin.natAdd k b := by
    simp only [Fin.lt_def]
    show (a : ℕ) < k + (b : ℕ)
    have := a.isLt
    omega
  have h₃ {α : Type} [Preorder α] (a b : α) : ¬(a < b ∧ b < a) := fun h ↦ lt_asymm h.1 h.2
  have hcount (a : Fin k) : (Finset.univ.filter fun b : Fin m => e (Sum.inr b) < e (Sum.inl a)).card
      + a = (e (.inl a) : ℕ) := by
    rw [← Fin.card_Iio, ← Fin.card_Iio (e _), ← Finset.filter_gt_eq_Iio, ← Finset.filter_gt_eq_Iio]
    simp only [Finset.card_filter, ← e.sum_comp (fun _ ↦ ite _ _ _), Fintype.sum_sum_type, hl']
    ring
  have hsign (τ : Equiv.Perm (Fin n)) :
      Equiv.Perm.sign τ = ∏ y, ∏ x, if x < y ∧ τ y < τ x then (-1 : ℤˣ) else 1 := by
    rw [τ.sign_eq_prod_prod_Iio]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [show Finset.Iio y = Finset.univ.filter (fun x => x < y) from
      (Finset.filter_gt_eq_Iio (a := y)).symm, Finset.prod_filter]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hxy : x < y
    · by_cases hτ : τ x < τ y
      · rw [if_pos hxy, if_pos hτ, if_neg (fun h => not_lt.mpr hτ.le h.2)]
      · have hτ' : τ y < τ x :=
          lt_of_le_of_ne (not_lt.mp hτ) (Ne.symm (τ.injective.ne (ne_of_lt hxy)))
        rw [if_pos hxy, if_neg hτ, if_pos ⟨hxy, hτ'⟩]
    · rw [if_neg hxy, if_neg (fun h => hxy h.1)]
  set E := finSumFinEquiv.trans (finCongr h)
  rw [hsign, ← E.prod_comp]
  simp_rw [← E.prod_comp (fun _ ↦ ite _ _ _)]
  have hprod :
      (∏ x : Fin k ⊕ Fin m, ∏ i : Fin k ⊕ Fin m,
          if E i < E x ∧ (E.symm.trans e) (E x) < (E.symm.trans e) (E i) then (-1 : ℤˣ) else 1) =
        ∏ x : Fin m, ∏ y : Fin k,
          if e (Sum.inr x) < e (Sum.inl y) then (-1 : ℤˣ) else 1 := by
    simp [Fintype.prod_sum_type, E, hl', hr', h₁, h₂, not_lt.mpr (h₂ _ _).le, h₃]
  rw [hprod, Finset.prod_comm, ← Finset.sum_congr rfl fun a _ ↦ hcount a, Finset.sum_add_distrib, add_assoc,
    ← two_mul, pow_add, pow_mul]
  simp [Finset.prod_ite, Finset.prod_pow_eq_pow_sum]


private lemma jacobi_aux {R : Type*} [CommRing R] (n k : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n))
    (hI : I.card = k) (hJ : J.card = k) :
    A.det * ((A.adjugate).submatrix
        ((Finset.univ \ J).orderEmbOfFin (k := n - k) (by rw [card_compl, hJ]))
        ((Finset.univ \ I).orderEmbOfFin (k := n - k) (by rw [card_compl, hI]))).det =
      (-1) ^ (∑ i ∈ I, (i : ℕ) + ∑ j ∈ J, (j : ℕ)) * A.det ^ (n - k) *
        (A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det := by
  set ε : R := (-1) ^ (∑ i ∈ I, (i : ℕ) + ∑ j ∈ J, (j : ℕ)) with hεdef
  have hI' : (Finset.univ \ I).card = n - k := by rw [card_compl, hI]
  have hJ' : (Finset.univ \ J).card = n - k := by rw [card_compl, hJ]
  set P := finSumEquivOfFinset hI hI' with hPdef
  set Q := finSumEquivOfFinset hJ hJ' with hQdef
  set B := A.submatrix P Q with hBdef
  set C := (A.adjugate).submatrix Q P with hCdef
  have hBC : B * C = fromBlocks (A.det • 1) 0 0 (A.det • 1) := by
    ext (i | i) (j | j) <;> simp [B, C, Matrix.mul_adjugate, Matrix.one_apply]
  rw [← fromBlocks_toBlocks B, ← fromBlocks_toBlocks C, fromBlocks_multiply,
    fromBlocks_inj] at hBC
  have hC : C.toBlocks₂₂ =
      (A.adjugate).submatrix ((Finset.univ \ J).orderEmbOfFin (k := n - k) hJ')
        ((Finset.univ \ I).orderEmbOfFin (k := n - k) hI') := by
    ext i j
    simp only [C, toBlocks₂₂, P, Q, finSumEquivOfFinset_inr, Matrix.submatrix_apply]
    rfl
  have hB₁₁ : B.toBlocks₁₁ = A.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) := by
    ext i j
    simp only [B, toBlocks₁₁, P, Q, finSumEquivOfFinset_inl, Matrix.submatrix_apply]
    rfl
  have hBM : B * fromBlocks 1 C.toBlocks₁₂ 0 C.toBlocks₂₂ =
      fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (A.det • 1) := by
    rw [← fromBlocks_toBlocks B, fromBlocks_multiply]
    simp [hBC.2.1, hBC.2.2.2]
  have hdet := congrArg Matrix.det hBM
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin] at hdet
  -- hdet : B.det * C.toBlocks₂₂.det = A.det ^ (n - k) * B.toBlocks₁₁.det
  have hk : k ≤ n := by
    rw [← hI]
    simpa using Finset.card_le_univ I
  have hkn : k + (n - k) = n := Nat.add_sub_of_le hk
  set E := finSumFinEquiv.trans (finCongr hkn)
  have hshuffle (S : Finset (Fin n)) (hS : S.card = k) (hS' : (Finset.univ \ S).card = n - k) :
      Equiv.Perm.sign (E.symm.trans (finSumEquivOfFinset hS hS')) =
        (-1) ^ (∑ i ∈ S, (i : ℕ) + ∑ a : Fin k, (a : ℕ)) := by
    rw [shuffle_sign_aux hkn (finSumEquivOfFinset hS hS')
      (S.orderEmbOfFin hS).strictMono (Sᶜ.orderEmbOfFin hS').strictMono]
    simp only [finSumEquivOfFinset_inl]
    conv_rhs => rw [← S.map_orderEmbOfFin_univ hS, Finset.sum_map, RelEmbedding.coe_toEmbedding]
  have h1 := hshuffle I hI hI'
  have h2 := hshuffle J hJ hJ'
  have hsign : (Equiv.Perm.sign (Q.symm.trans P) : R) = ε := by
    have hPQ : (E.symm.trans Q).symm.trans (E.symm.trans P) = Q.symm.trans P := by
      ext x
      simp
    rw [← hPQ, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm, h1, h2, ← pow_add,
      show (∑ i ∈ I, (i : ℕ) + ∑ a : Fin k, (a : ℕ)) + (∑ i ∈ J, (i : ℕ) + ∑ a : Fin k, (a : ℕ)) =
        (∑ i ∈ I, (i : ℕ) + ∑ j ∈ J, (j : ℕ)) + 2 * ∑ a : Fin k, (a : ℕ) from by ring,
      pow_add, pow_mul]
    simp [ε]
  have hAe : A = B.submatrix P.symm Q.symm := by
    ext i j
    show A i j = A (P (P.symm i)) (Q (Q.symm j))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hAdet : A.det = (Equiv.Perm.sign (Q.symm.trans P) : R) * B.det := by
    rw [hAe]
    have hfac : B.submatrix P.symm Q.symm =
        (B.submatrix P.symm P.symm).submatrix id (Q.symm.trans P) := by
      ext a b
      show B (P.symm a) (Q.symm b) = B (P.symm a) (P.symm ((Q.symm.trans P) b))
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hfac, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  have hε : ε ^ 2 = 1 := by
    rw [hεdef, ← pow_mul]
    norm_num
  have hεmul : ε * ε = 1 := by
    rw [← sq, hε]
  have hBdet : B.det = (Equiv.Perm.sign (Q.symm.trans P) : R) * A.det := by
    rw [hAdet, hsign]
    rw [show ε * (ε * B.det) = (ε * ε) * B.det from by ring, hεmul, one_mul]
  rw [hBdet, hB₁₁, hC, hsign] at hdet
  linear_combination ε * hdet - (A.det * ((A.adjugate).submatrix
    ((Finset.univ \ J).orderEmbOfFin (k := n - k) hJ')
    ((Finset.univ \ I).orderEmbOfFin (k := n - k) hI')).det) * hεmul


theorem det_adjugate_submatrix (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hk : 0 < k) (i j : Fin k → Fin n) (hi : StrictMono i) (hj : StrictMono j) :
    ((adjugate n A).submatrix i j).det =
      A.det ^ (k - 1) * (-1 : ℤ) ^ (∑ p : Fin k, ((j p : ℕ) + (i p : ℕ))) *
        (A.submatrix
          (fun x : Fin (n - k) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
              Fintype.card_fin]) x)
          (fun y : Fin (n - k) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
              Fintype.card_fin]) y)).det := by
  rcases Nat.lt_or_ge k n with hkn | hnk
  · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hk.ne') with h1 | h1
    · subst h1
      exact det_adjugate_submatrix_one n A i j hi hj
    · by_cases hA : A.det = 0
      · rw [det_adjugate_submatrix_of_det_eq_zero A (by omega) i j hA, hA]
        simp [show k - 1 ≠ 0 by omega]
      · -- main case: 1 < k < n and det A ≠ 0
        have hIcard : (Finset.image i Finset.univ).card = k := by
          rw [Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin]
        have hJcard : (Finset.image j Finset.univ).card = k := by
          rw [Finset.card_image_of_injective _ hj.injective, Finset.card_univ, Fintype.card_fin]
        have hI' : (Finset.univ \ Finset.image i Finset.univ).card = n - k := by
          rw [card_compl, hIcard]
        have hJ' : (Finset.univ \ Finset.image j Finset.univ).card = n - k := by
          rw [card_compl, hJcard]
        have hJc : (Finset.univ \ Finset.image j Finset.univ).card = n - k := hJ'
        have hIc : (Finset.univ \ Finset.image i Finset.univ).card = n - k := hI'
        have h := jacobi_aux n (n - k) A (Finset.univ \ Finset.image j Finset.univ)
          (Finset.univ \ Finset.image i Finset.univ) hJc hIc
        -- Transfer the left adjugate minor across the double complement.
        have himg : ∀ (S : Finset (Fin n)) (r : Fin k → Fin n) (hr : StrictMono r)
            (hrS : Finset.image r Finset.univ = S),
            Finset.image (fun x : Fin (n - (n - k)) =>
              r (finCongr (by omega : n - (n - k) = k) x)) Finset.univ = S := by
          intro S r hr hrS
          rw [← hrS]
          ext y
          simp only [Function.comp_apply, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, rfl⟩
            exact ⟨_, rfl⟩
          · rintro ⟨x, rfl⟩
            exact ⟨(finCongr (by omega : n - (n - k) = k)).symm x, by simp⟩
        have hleft : ∀ (S : Finset (Fin n)) (hS : S.card = k)
            (h1 : (Finset.univ \ (Finset.univ \ S)).card = n - (n - k))
            (r : Fin k → Fin n) (hr : StrictMono r) (hrS : Finset.image r Finset.univ = S),
            (Finset.univ \ (Finset.univ \ S)).orderEmbOfFin h1 =
              r ∘ finCongr (by omega : n - (n - k) = k) := by
          intro S hS h1 r hr hrS
          have hfs : ∀ x : Fin (n - (n - k)),
              r (finCongr (by omega : n - (n - k) = k) x) ∈
              Finset.univ \ (Finset.univ \ S) := by
            intro x
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
            have hx : r (finCongr (by omega : n - (n - k) = k) x) ∈ S := by
              have hmem' : r (finCongr (by omega : n - (n - k) = k) x) ∈
                  Finset.image (fun x : Fin (n - (n - k)) =>
                    r (finCongr (by omega : n - (n - k) = k) x)) Finset.univ :=
                Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
              rwa [himg S r hr hrS] at hmem'
            exact (Finset.mem_sdiff.mp hmem).2 hx
          have hmono : StrictMono (fun x : Fin (n - (n - k)) =>
              r (finCongr (by omega : n - (n - k) = k) x)) :=
            hr.comp (fun x y hxy => hxy)
          exact (Finset.orderEmbOfFin_unique h1 hfs hmono).symm
        have hli := hleft (Finset.image i Finset.univ) hIcard
          (by rw [card_compl, hI']) i hi rfl
        have hlj := hleft (Finset.image j Finset.univ) hJcard
          (by rw [card_compl, hJ']) j hj rfl
        have hleftdet : ((A.adjugate).submatrix
            ((Finset.univ \ (Finset.univ \ Finset.image i Finset.univ)).orderEmbOfFin
              (by rw [card_compl, hI']))
            ((Finset.univ \ (Finset.univ \ Finset.image j Finset.univ)).orderEmbOfFin
              (by rw [card_compl, hJ']))).det =
            ((A.adjugate).submatrix i j).det := by
          rw [hli, hlj]
          rw [show (A.adjugate).submatrix (i ∘ finCongr (by omega : n - (n - k) = k))
              (j ∘ finCongr (by omega : n - (n - k) = k)) =
              ((A.adjugate).submatrix i j).submatrix (finCongr (by omega : n - (n - k) = k))
                (finCongr (by omega : n - (n - k) = k)) from rfl]
          rw [Matrix.det_submatrix_equiv_self]
        rw [hleftdet] at h
        rw [show n - (n - k) = k from by omega] at h
        -- The right minor is already the target one.
        have hright : (A.submatrix
            ((Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin (by rw [card_compl, hJcard]))
            ((Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin (by rw [card_compl, hIcard]))).det =
            (A.submatrix
              (fun x : Fin (n - k) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
                (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
                  Fintype.card_fin]) x)
              (fun y : Fin (n - k) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
                (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
                  Fintype.card_fin]) y)).det := by
          congr 3 <;> exact funext fun x => congrFun (orderEmbOfFin_proof_irrel _ _ _) x
        rw [hright] at h
        -- The sign is the target sign.
        have hsign : (-1 : ℤ) ^ (∑ x ∈ Finset.univ \ Finset.image j Finset.univ, (x : ℕ) +
            ∑ x ∈ Finset.univ \ Finset.image i Finset.univ, (x : ℕ)) =
            (-1 : ℤ) ^ (∑ p : Fin k, ((j p : ℕ) + (i p : ℕ))) := by
          apply neg_one_pow_eq_of_even
          have hjsum : (∑ p : Fin k, (j p : ℕ)) = ∑ x ∈ Finset.image j Finset.univ, (x : ℕ) :=
            sum_image_eq_sum j hj
          have hisum : (∑ p : Fin k, (i p : ℕ)) = ∑ x ∈ Finset.image i Finset.univ, (x : ℕ) :=
            sum_image_eq_sum i hi
          have hA := Finset.sum_sdiff (Finset.subset_univ (Finset.image j Finset.univ))
            (f := fun x : Fin n => (x : ℕ))
          have hB := Finset.sum_sdiff (Finset.subset_univ (Finset.image i Finset.univ))
            (f := fun x : Fin n => (x : ℕ))
          rw [← hjsum] at hA
          rw [← hisum] at hB
          have key : (∑ x ∈ Finset.univ \ Finset.image j Finset.univ, (x : ℕ) +
              ∑ x ∈ Finset.univ \ Finset.image i Finset.univ, (x : ℕ) +
              (∑ p : Fin k, (j p : ℕ) + ∑ p : Fin k, (i p : ℕ))) % 2 = 0 := by
            have key2 : (∑ x ∈ Finset.univ \ Finset.image j Finset.univ, (x : ℕ) +
                ∑ p : Fin k, (j p : ℕ) + (∑ x ∈ Finset.univ \ Finset.image i Finset.univ, (x : ℕ) +
                ∑ p : Fin k, (i p : ℕ))) % 2 = 0 := by
              rw [hA, hB]
              have : (∑ x : Fin n, (x : ℕ)) + ∑ x : Fin n, (x : ℕ) =
                  2 * ∑ x : Fin n, (x : ℕ) := by ring
              omega
            omega
          have hsplit : (∑ p : Fin k, ((j p : ℕ) + (i p : ℕ))) =
              (∑ p : Fin k, (j p : ℕ)) + ∑ p : Fin k, (i p : ℕ) := Finset.sum_add_distrib
          rw [hsplit]
          simpa only [add_assoc] using key
        rw [hsign] at h
        -- Finish: divide by A.det.
        have hpow : A.det ^ k = A.det * A.det ^ (k - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        have h' : A.det * ((adjugate n A).submatrix i j).det =
            A.det * ((A.det ^ (k - 1) * (-1 : ℤ) ^ (∑ p : Fin k, ((j p : ℕ) + (i p : ℕ)))) *
              (A.submatrix
                (fun x : Fin (n - k) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
                  (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
                    Fintype.card_fin]) x)
                (fun y : Fin (n - k) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
                  (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
                    Fintype.card_fin]) y)).det) := by
          calc A.det * ((adjugate n A).submatrix i j).det
              = (-1 : ℤ) ^ (∑ p : Fin k, ((j p : ℕ) + (i p : ℕ))) * A.det ^ k *
                  (A.submatrix
                    (fun x : Fin (n - k) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
                      (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
                        Fintype.card_fin]) x)
                    (fun y : Fin (n - k) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
                      (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
                        Fintype.card_fin]) y)).det := h
            _ = A.det * ((A.det ^ (k - 1) * (-1 : ℤ) ^ (∑ p : Fin k, ((j p : ℕ) + (i p : ℕ)))) *
                  (A.submatrix
                    (fun x : Fin (n - k) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
                      (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
                        Fintype.card_fin]) x)
                    (fun y : Fin (n - k) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
                      (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
                        Fintype.card_fin]) y)).det) := by
                ring_nf
                rw [hpow]
        exact mul_left_cancel₀ hA h'
  · have hk_le : k ≤ n := by
      have := Fintype.card_le_of_injective i hi.injective
      simpa using this
    have hkn' : k = n := by omega
    subst hkn'
    exact det_adjugate_submatrix_top k A hk i j hi hj

/-! ## Numbered theorems 9–14 -/

/-- 9. Theorem: for an `n`-square matrix `A` with `n ≥ 2`,
`det (adj A) = (det A)^(n-1)`. -/
theorem det_adjugate_thm (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    (adjugate n A).det = A.det ^ (n - 1) := by
  have := hn
  simpa [adjugate] using det_adjugate_int A

/-- 10. Theorem (Jacobi's minor identity): for an `n`-square matrix `A`, a positive `k`
and increasing indices `i : Fin k → Fin n` and `j : Fin k → Fin n`, the determinant of
the `[i₁,…,iₖ | j₁,…,jₖ]` submatrix of `adj(A)` equals
`det(A)^(k-1) · (-1)^(j₁+…+jₖ+i₁+…+iₖ) · det A[j₁,…,jₖ | i₁,…,iₖ]` (complementary minor). -/
theorem det_adjugate_minor_thm (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hk : 0 < k) (i j : Fin k → Fin n) (hi : StrictMono i) (hj : StrictMono j) :
    ((adjugate n A).submatrix i j).det =
      A.det ^ (k - 1) * (-1 : ℤ) ^ (∑ p : Fin k, ((j p : ℕ) + (i p : ℕ))) *
        (A.submatrix
          (fun x : Fin (n - k) => (Finset.univ \ Finset.image j Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hj.injective, Finset.card_univ,
              Fintype.card_fin]) x)
          (fun y : Fin (n - k) => (Finset.univ \ Finset.image i Finset.univ).orderEmbOfFin
            (by rw [card_compl, Finset.card_image_of_injective _ hi.injective, Finset.card_univ,
              Fintype.card_fin]) y)).det :=
  det_adjugate_submatrix n k A hk i j hi hj

/-- 11. Theorem: for an `n`-square matrix `A` with `det A = 0`, there exists a column `s`
of `adj(A)` such that every column of `adj(A)` is a rational scalar multiple of column `s`
(over `ℚ`, i.e. every entry `[adj A]_{i,j}` equals `m_j [adj A]_{i,s}` for some `m_j : ℚ`). -/
theorem adjugate_columns_dependent_thm (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det = 0) :
    ∃ s : Fin n, ∀ j : Fin n, ∃ m : ℚ, ∀ i : Fin n,
      (adjugate n A i j : ℚ) = m * adjugate n A i s :=
  adjugate_columns_dependent n hn A hA

/-- 12. Theorem: for an `n`-square matrix `A` with `n ≥ 2`,
`adj (adj A) = (det A)^(n-2) • A`. -/
theorem adjugate_adjugate_thm (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    adjugate n (adjugate n A) = A.det ^ (n - 2) • A := by
  simpa [adjugate] using Matrix.adjugate_adjugate A (by rw [Fintype.card_fin]; omega)

/-- 13. Theorem: for `n × n` matrices `A`, `B`, `adj(BA) = adj(A) adj(B)`. -/
theorem adjugate_mul_thm (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    adjugate n (B * A) = adjugate n A * adjugate n B := by
  simpa [adjugate] using (Matrix.adjugate_mul_distrib B A)

/-- 14. Theorem: block multiplication of matrices,
`[A₁₁ A₁₂; A₂₁ A₂₂] · [B₁₁ B₁₂; B₂₁ B₂₂] =
 [A₁₁B₁₁ + A₁₂B₂₁, A₁₁B₁₂ + A₁₂B₂₂; A₂₁B₁₁ + A₂₂B₂₁, A₂₁B₁₂ + A₂₂B₂₂]`. -/
theorem fromBlocks_mul_thm {r₁ r₂ u₁ u₂ c₁ c₂ : ℕ}
    (A₁₁ : Matrix (Fin r₁) (Fin u₁) ℤ) (A₁₂ : Matrix (Fin r₁) (Fin u₂) ℤ)
    (A₂₁ : Matrix (Fin r₂) (Fin u₁) ℤ) (A₂₂ : Matrix (Fin r₂) (Fin u₂) ℤ)
    (B₁₁ : Matrix (Fin u₁) (Fin c₁) ℤ) (B₁₂ : Matrix (Fin u₁) (Fin c₂) ℤ)
    (B₂₁ : Matrix (Fin u₂) (Fin c₁) ℤ) (B₂₂ : Matrix (Fin u₂) (Fin c₂) ℤ) :
    Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      Matrix.fromBlocks (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) :=
  fromBlocks_mul A₁₁ A₁₂ A₂₁ A₂₂ B₁₁ B₁₂ B₂₁ B₂₂

end Det
