import Mathlib

/-!
# Mathematical induction

The principle of mathematical induction together with examples, common
pitfalls, powers with natural and integer exponents, sets and ordered pairs,
binary operations, and the associativity, commutativity and distributivity
laws with their general finite-product consequences.
-/

namespace Det

open FreeMagma

/-! ## Mathematical induction -/

/-- 1. Principle (数学归纳法): if `P n₀` holds and `P n` implies `P (n+1)` for every
`n ≥ n₀`, then `P n` holds for every `n ≥ n₀`. -/
theorem induction_principle (P : ℕ → Prop) (n₀ : ℕ) (h₀ : P n₀)
    (step : ∀ n, n₀ ≤ n → P n → P (n + 1)) : ∀ n, n₀ ≤ n → P n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h₀
  | succ n hn ih => exact step n hn ih

/-- 2. Example: `1 + 3 + ⋯ + (2n-1) = n²`, proved by induction with base `n₀ = 1`. -/
theorem sum_odd_eq_sq (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- 3. Example [缺起始步] (missing base step): the induction step for the false
claim `1 + 3 + ⋯ + (2n-1) = n² + 1` is valid, but the base case fails. -/
theorem odd_sum_flawed :
    (∀ n : ℕ, (∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 + 1) →
      ∑ i ∈ Finset.range (n + 1), (2 * i + 1) = (n + 1) ^ 2 + 1) ∧
    ¬ (∑ i ∈ Finset.range 1, (2 * i + 1) = 1 ^ 2 + 1) := by
  constructor
  · intro n h
    rw [Finset.sum_range_succ, h]
    ring
  · norm_num

/-- 4. Example [缺递推步] (missing induction step): the step "if any `n` numbers
are equal then any `n+1` numbers are equal" is valid only for `n ≥ 2`; it fails
from `1` to `2`, so the claim that all numbers are equal is false. -/
theorem all_eq_flawed :
    (∀ n : ℕ, 2 ≤ n → (∀ (a : Fin n → ℚ) (i j : Fin n), a i = a j) →
      ∀ (a : Fin (n + 1) → ℚ) (i j : Fin (n + 1)), a i = a j) ∧
    ¬ (∀ (a : Fin 2 → ℚ) (i j : Fin 2), a i = a j) := by
  constructor
  · intro n hn hall a i j
    have hsub : ({i, j} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hcard2 : ({i, j} : Finset (Fin (n + 1))).card ≤ 2 := by
      have h : ({i, j} : Finset (Fin (n + 1))) = {i} ∪ {j} := by
        ext x; simp [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, or_comm]
      rw [h]
      calc ({i} ∪ {j} : Finset (Fin (n+1))).card
          ≤ ({i} : Finset (Fin (n+1))).card + ({j} : Finset (Fin (n+1))).card :=
            Finset.card_union_le _ _
        _ = 2 := by simp
    have hpos : 0 < (Finset.univ \ {i, j}).card := by
      rw [Finset.card_sdiff hsub, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hp
    have hpi : p ≠ i := fun h => hp.2 (Or.inl h)
    have hpj : p ≠ j := fun h => hp.2 (Or.inr h)
    obtain ⟨k₁, hk₁⟩ := Fin.exists_succAbove_eq (x := i) (y := p) (Ne.symm hpi)
    obtain ⟨k₂, hk₂⟩ := Fin.exists_succAbove_eq (x := j) (y := p) (Ne.symm hpj)
    have := hall (fun k => a (p.succAbove k)) k₁ k₂
    rwa [hk₁, hk₂] at this
  · intro h
    have := h (fun i : Fin 2 => if i = 0 then (0:ℚ) else 1) 0 1
    norm_num at this

/-- The sequence `a₁ = a₂ = 1`, `aₙ = aₙ₋₁ + 2aₙ₋₂` for `n ≥ 3` (indexed from `0`,
where `a₀ = 0` is a padding value). -/
def aSeq : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 => aSeq (n + 1) + 2 * aSeq n

/-- 5. Example: for the sequence `a₁ = a₂ = 1`, `aₙ = aₙ₋₁ + 2aₙ₋₂`, one has
`aₙ = (2ⁿ - (-1)ⁿ)/3` for `n ≥ 1`; the induction needs two base cases. -/
private theorem aSeq_eq_all (n : ℕ) : aSeq n = ((2 : ℚ) ^ n - (-1) ^ n) / 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [aSeq]
    | 1 => norm_num [aSeq]
    | n + 2 =>
      rw [show aSeq (n + 2) = aSeq (n + 1) + 2 * aSeq n from rfl, ih (n+1) (by omega),
        ih n (by omega)]
      have h1 : (2:ℚ)^(n+2) = 2 * 2^(n+1) := by rw [pow_succ]; ring
      have h2 : (-1:ℚ)^(n+2) = (-1) * (-1)^(n+1) := by rw [pow_succ]; ring
      rw [h1, h2]
      ring

theorem aSeq_eq (n : ℕ) (hn : 1 ≤ n) :
    aSeq n = ((2 : ℚ) ^ n - (-1) ^ n) / 3 := aSeq_eq_all n

/-- `b` is a factor of `a`. -/
def IsFactor (b a : ℕ) : Prop := ∃ c, a = b * c

/-- `a` is reducible: `a > 1` and it has a nontrivial factor. -/
def Reducible (a : ℕ) : Prop := 1 < a ∧ ∃ b, IsFactor b a ∧ b ≠ 1 ∧ b ≠ a

/-- `a` is irreducible: `a > 1` and it is not reducible. -/
def Irreducible (a : ℕ) : Prop := 1 < a ∧ ¬ Reducible a

/-- 6. Example: every integer `n > 1` is a product of irreducibles (proved by strong
induction on `n`). -/
theorem exists_prod_irreducible (n : ℕ) (hn : 1 < n) :
    ∃ (k : ℕ) (p : Fin k → ℕ), (∀ i, Irreducible (p i)) ∧ n = ∏ i, p i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : Reducible n
    · obtain ⟨_, b, ⟨c, hbc⟩, hb1, hbn⟩ := h
      have hb2 : 2 ≤ b := by
        rcases Nat.lt_or_ge b 2 with hb | hb
        · interval_cases b
          · simp at hbc; omega
          · exact absurd rfl hb1
        · exact hb
      have hc2 : 2 ≤ c := by
        rcases Nat.lt_or_ge c 2 with hc | hc
        · interval_cases c
          · simp at hbc; omega
          · rw [mul_one] at hbc; exact absurd hbc.symm hbn
        · exact hc
      have hbn' : b < n := by nlinarith [hb2, hc2]
      have hcn' : c < n := by nlinarith [hb2, hc2]
      obtain ⟨k1, p1, hp1, hprod1⟩ := ih b hbn' (by omega)
      obtain ⟨k2, p2, hp2, hprod2⟩ := ih c hcn' (by omega)
      refine ⟨k1 + k2, Fin.append p1 p2, ?_, ?_⟩
      · intro i
        refine Fin.addCases (m := k1) (n := k2) (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact hp1 _
        · rw [Fin.append_right]; exact hp2 _
      · rw [Fin.prod_univ_add]
        have hleft : (∏ i : Fin k1, Fin.append p1 p2 (Fin.castAdd k2 i)) = ∏ i, p1 i := by
          apply Finset.prod_congr rfl
          intro i _
          rw [Fin.append_left]
        have hright : (∏ i : Fin k2, Fin.append p1 p2 (Fin.natAdd k1 i)) = ∏ i, p2 i := by
          apply Finset.prod_congr rfl
          intro i _
          rw [Fin.append_right]
        rw [hleft, hright, ← hprod1, ← hprod2, hbc]
    · refine ⟨1, fun _ => n, ?_, ?_⟩
      · intro i
        exact ⟨hn, h⟩
      · simp

/-! ## Integer powers of numbers -/

/-- 7. Definition: the `m`-th power of `x`: `x⁰ = 1` and `x^(m+1) = x^m · x`. -/
def npow (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | m + 1 => npow x m * x

/-- 8. Example: `1ᵐ = 1` for every nonnegative `m`, by induction on `m`. -/
theorem one_npow (m : ℕ) : npow 1 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [npow, ih]

/-- Helper: `npow x m` agrees with the standard power `x ^ m`. -/
theorem npow_eq_pow (x : ℚ) (m : ℕ) : npow x m = x ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [npow, ih, pow_succ]

/-- 9. Example: if `x y = y x`, then `yᵐ x = x yᵐ`, by induction on `m`. -/
theorem npow_mul_comm (x y : ℚ) (h : x * y = y * x) (m : ℕ) :
    npow y m * x = x * npow y m := by
  rw [npow_eq_pow]
  exact (Commute.symm h).pow_left m |>.eq

/-- 10. Theorem: for nonnegative `m`, `ℓ`: `x^(ℓ+m) = x^ℓ x^m`,
`(x^ℓ)^m = x^(ℓ m)`, and `(xy)^m = x^m y^m` when `xy = yx`. -/
theorem npow_add (x : ℚ) (m ℓ : ℕ) : npow x (ℓ + m) = npow x ℓ * npow x m := by
  rw [npow_eq_pow, npow_eq_pow, npow_eq_pow, pow_add]

theorem npow_properties (x y : ℚ) (m ℓ : ℕ) :
    npow x (ℓ + m) = npow x ℓ * npow x m ∧
    npow (npow x ℓ) m = npow x (ℓ * m) ∧
    (x * y = y * x → npow (x * y) m = npow x m * npow y m) := by
  refine ⟨npow_add x m ℓ, ?_, ?_⟩
  · rw [npow_eq_pow, npow_eq_pow, npow_eq_pow, pow_mul]
  · intro h
    rw [npow_eq_pow, npow_eq_pow, npow_eq_pow, mul_pow]

/-- 11. Theorem: if `u x = 1 = x v`, then `u = v` (uniqueness of the inverse). -/
theorem rec_unique (x u v : ℚ) (hu : u * x = 1) (hv : x * v = 1) : u = v := by
  calc u = u * (x * v) := by rw [hv, mul_one]
    _ = (u * x) * v := by rw [mul_assoc]
    _ = v := by rw [hu, one_mul]

/-- The reciprocal `recRat x = x⁻¹`. -/
def recRat (x : ℚ) : ℚ := x⁻¹

/-- 12. Definition: for `x` with a reciprocal and an integer `m`: if `m ≥ 0`,
`x^m` is the usual power; if `m < 0`, `x^m = (recRat x)^(-m)`. -/
def ipow (x : ℚ) (m : ℤ) : ℚ :=
  if m < 0 then npow (recRat x) (-m).toNat else npow x m.toNat

private theorem ipow_eq_zpow (x : ℚ) (m : ℤ) : ipow x m = x ^ m := by
  unfold ipow
  split_ifs with hm
  · rw [npow_eq_pow, recRat]
    have hm' : m = -(((-m).toNat : ℕ) : ℤ) := by omega
    rw [hm', zpow_neg, zpow_natCast, inv_pow, inv_inj]
    congr 1
    omega
  · rw [npow_eq_pow]
    have hm' : ((m.toNat : ℕ) : ℤ) = m := by omega
    rw [← zpow_natCast x m.toNat, hm']

/-- 13. Example: for `x = ±1` and negative `m`, `recRat x = x`, so `x^m = x^(-m)`;
in particular `1ⁿ = 1` for every integer `n`. -/
theorem ipow_pm_one :
    (∀ x : ℚ, (x = 1 ∨ x = -1) → recRat x = x ∧
      ∀ m : ℤ, m < 0 → ipow x m = ipow x (-m)) ∧
    ∀ n : ℤ, ipow 1 n = 1 := by
  constructor
  · intro x hx
    rcases hx with rfl | rfl
    · refine ⟨by norm_num [recRat], ?_⟩
      intro m hm
      simp only [ipow, hm, if_true, if_false, not_lt_of_ge (by omega : (0:ℤ) ≤ -m), recRat]
      norm_num
    · refine ⟨by norm_num [recRat], ?_⟩
      intro m hm
      simp only [ipow, hm, if_true, if_false, not_lt_of_ge (by omega : (0:ℤ) ≤ -m), recRat]
      norm_num
  · intro n
    unfold ipow
    split_ifs with hn
    · rw [show recRat 1 = 1 by norm_num [recRat]]
      exact one_npow _
    · exact one_npow _

/-- 14. Theorem: for `x`, `y` with reciprocals and nonnegative `m`:
`recRat (recRat x) = x`; `recRat (x^m) = (recRat x)^m`; `recRat (xy) = recRat y · recRat x`;
`recRat y · z = z · recRat y` when `zy = yz`; and `recRat x · recRat y = recRat y · recRat x`
when `xy = yx`. -/
theorem rec_properties (x y z : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (m : ℕ) :
    recRat (recRat x) = x ∧
    recRat (npow x m) = npow (recRat x) m ∧
    recRat (x * y) = recRat y * recRat x ∧
    (z * y = y * z → recRat y * z = z * recRat y) ∧
    (x * y = y * x → recRat x * recRat y = recRat y * recRat x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [recRat, hx]
  · rw [npow_eq_pow, npow_eq_pow, recRat, recRat]
    exact (inv_pow x m).symm
  · simp [recRat, mul_inv_rev]
  · intro h
    calc y⁻¹ * z = y⁻¹ * (z * y) * y⁻¹ := by field_simp
      _ = y⁻¹ * (y * z) * y⁻¹ := by rw [h]
      _ = z * y⁻¹ := by field_simp
  · intro h
    simp only [recRat]
    exact mul_comm _ _

/-- 15. Theorem: for `x`, `y` with reciprocals and integers `m`, `ℓ`:
`x^(ℓ+m) = x^ℓ x^m`, `(x^ℓ)^m = x^(ℓ m)`, and `(xy)^m = x^m y^m` when `xy = yx`. -/
theorem ipow_properties (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (m ℓ : ℤ) :
    ipow x (ℓ + m) = ipow x ℓ * ipow x m ∧
    ipow (ipow x ℓ) m = ipow x (ℓ * m) ∧
    (x * y = y * x → ipow (x * y) m = ipow x m * ipow y m) := by
  have hy' : y ≠ 0 := hy
  refine ⟨?_, ?_, ?_⟩
  · rw [ipow_eq_zpow, ipow_eq_zpow, ipow_eq_zpow]
    exact zpow_add₀ hx ℓ m
  · rw [ipow_eq_zpow, ipow_eq_zpow, ipow_eq_zpow]
    exact (zpow_mul x ℓ m).symm
  · intro h
    rw [ipow_eq_zpow, ipow_eq_zpow, ipow_eq_zpow]
    exact Commute.mul_zpow h m

/-! ## Sets and binary operations -/

/-- 16. Definition: set-builder notation `{x | p x}` (a set is a collection of
objects, its elements; the empty set has none, and `a ∈ A` means `a` is an
element of `A`). -/
def setBuilder {α : Type} (p : α → Prop) : Set α := {x | p x}

/-- Membership in set-builder notation. -/
theorem mem_setBuilder {α : Type} (p : α → Prop) (x : α) :
    x ∈ setBuilder p ↔ p x :=
  Iff.rfl

/-- 17. Definition: the ordered pair `(a, b)`; two ordered pairs are equal iff
their first and second entries agree. -/
def orderedPair {α β : Type} (a : α) (b : β) : α × β := (a, b)

theorem orderedPair_eq_iff {α β : Type} (a c : α) (b d : β) :
    orderedPair a b = orderedPair c d ↔ a = c ∧ b = d :=
  Prod.ext_iff

/-- 18. Example: `ℕ = {0, 1, 2, …}` and `ℤ = {x | x ∈ ℕ or -x ∈ ℕ}`; `-1 ∈ ℤ`
but `-1 ∉ ℕ`. -/
theorem int_nat_example :
    Set.range (fun n : ℕ => (n : ℤ)) = {x : ℤ | 0 ≤ x} ∧
    (-1 : ℤ) ∉ Set.range (fun n : ℕ => (n : ℤ)) ∧
    (∀ x : ℤ, x ∈ (Set.univ : Set ℤ) ↔
      x ∈ Set.range (fun n : ℕ => (n : ℤ)) ∨
        -x ∈ Set.range (fun n : ℕ => (n : ℤ))) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_range, Set.mem_setOf_eq]
    exact ⟨fun ⟨n, hn⟩ => hn ▸ Int.natCast_nonneg n,
      fun hx => ⟨x.toNat, by simp [Int.toNat_of_nonneg hx]⟩⟩
  · simp
  · intro x
    simp only [Set.mem_univ, true_iff, Set.mem_range]
    rcases le_or_lt 0 x with hx | hx
    · left; exact ⟨x.toNat, by simp [Int.toNat_of_nonneg hx]⟩
    · right
      have h : 0 ≤ -x := by omega
      exact ⟨(-x).toNat, by simp [Int.toNat_of_nonneg h]⟩

/-- 19. Definition: the Cartesian product `S × T = {(s, t) | s ∈ S, t ∈ T}` of two
nonempty sets. -/
def cartesianProduct {α β : Type} (S : Set α) (T : Set β) : Set (α × β) := S ×ˢ T

/-- 20. Example: for `A = {1,2,3}`, `B = {4,5}`, the products `A × B` and `B × A`
both have `6` elements but different elements. -/
theorem finset_product_example :
    (({1, 2, 3} : Finset ℕ) ×ˢ ({4, 5} : Finset ℕ)) =
        ({(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)} : Finset (ℕ × ℕ)) ∧
    (({4, 5} : Finset ℕ) ×ˢ ({1, 2, 3} : Finset ℕ)) =
        ({(4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3)} : Finset (ℕ × ℕ)) ∧
    (({1, 2, 3} : Finset ℕ) ×ˢ ({4, 5} : Finset ℕ)).card = 6 ∧
    (({4, 5} : Finset ℕ) ×ˢ ({1, 2, 3} : Finset ℕ)).card = 6 := by
  decide

/-- 21. Definition: a binary operation `∘` on a nonempty set `S` assigns exactly one
`r ∈ S` to each ordered pair `(a, b)`, written `a ∘ b = r`. -/
def BinaryOp (S : Type) : Type := S → S → S

/-- 22. Example: addition and multiplication are binary operations on `ℕ` and `ℤ`,
but subtraction is not one on `ℕ` while it is one on `ℤ`. -/
theorem subtraction_example :
    (¬ ∃ sub : ℕ → ℕ → ℕ, ∀ a b, sub a b + b = a) ∧
    (∃ sub : ℤ → ℤ → ℤ, ∀ a b, sub a b + b = a) := by
  constructor
  · rintro ⟨sub, h⟩
    have := h 0 1
    omega
  · exact ⟨fun a b => a - b, fun a b => by ring⟩

/-- 23. Example: `(11 - 5) - 2 ≠ 11 - (5 - 2)`, so subtraction is not associative. -/
theorem sub_not_assoc : (11 : ℕ) - 5 - 2 ≠ 11 - (5 - 2) := by
  norm_num

/-- 24. Definition: `∘` is associative if `(a ∘ b) ∘ c = a ∘ (b ∘ c)` for all
`a`, `b`, `c`. -/
def Associative {S : Type} (op : S → S → S) : Prop :=
  ∀ a b c, op (op a b) c = op a (op b c)

/-- The leaves (in order) of a fully bracketed product. -/
def leaves {α : Type} : FreeMagma α → List α
  | FreeMagma.of a => [a]
  | x * y => leaves x ++ leaves y

/-- Evaluate a fully bracketed product of `n` elements `a 0, …, a (n-1)`. -/
def evalMagma {S : Type} [Mul S] {n : ℕ} (a : Fin n → S) (t : FreeMagma (Fin n)) : S :=
  FreeMagma.liftAux (fun i => a i) t

private theorem leaves_ne_nil {α : Type} (t : FreeMagma α) : leaves t ≠ [] := by
  induction t with
  | ih1 a => simp [leaves]
  | ih2 x y ihx ihy => simp [leaves, ihx]

/-- Splitting a bracketed product according to a splitting of its leaves. -/
private theorem evalMagma_decomp {S : Type} [Semigroup S] {n : ℕ} (a : Fin n → S)
    (t : FreeMagma (Fin n)) {L1 L2 : List (Fin n)} (h1 : L1 ≠ []) (h2 : L2 ≠ [])
    (h : leaves t = L1 ++ L2) :
    ∃ u v : FreeMagma (Fin n), leaves u = L1 ∧ leaves v = L2 ∧
      evalMagma a t = evalMagma a u * evalMagma a v := by
  induction t generalizing L1 L2 with
  | ih1 i =>
    have hlen := congrArg List.length h
    simp only [leaves, List.length_cons, List.length_nil, List.length_append] at hlen
    have h1p : 0 < L1.length := List.length_pos_iff.mpr h1
    have h2p : 0 < L2.length := List.length_pos_iff.mpr h2
    omega
  | ih2 x y ihx ihy =>
    simp only [leaves] at h
    by_cases hx : L1 <+: leaves x
    · by_cases heq : L1 = leaves x
      · subst heq
        have hL2 : L2 = leaves y := by
          have hh : leaves x ++ L2 = leaves x ++ leaves y := by rw [← h]
          exact List.append_cancel_left hh
        subst hL2
        exact ⟨x, y, rfl, rfl, rfl⟩
      · obtain ⟨M, hM⟩ := hx
        have hMne : M ≠ [] := by
          intro hM'
          apply heq
          rw [hM'] at hM
          rw [List.append_nil] at hM
          exact hM
        have hL2 : L2 = M ++ leaves y := by
          have hh : L1 ++ L2 = L1 ++ (M ++ leaves y) := by
            rw [← h, ← List.append_assoc, hM]
          exact List.append_cancel_left hh
        obtain ⟨u, v, hu, hv, hev⟩ := ihx h1 hMne hM.symm
        refine ⟨u, v * y, hu, ?_, ?_⟩
        · show leaves v ++ leaves y = _
          rw [hv, hL2]
        · show evalMagma a x * evalMagma a y = _
          rw [hev]
          rw [show evalMagma a (v * y) = evalMagma a v * evalMagma a y from rfl]
          rw [mul_assoc]
    · have hpx : leaves x <+: L1 := by
        have hpfx : leaves x <+: L1 ++ L2 := by
          rw [← h]
          exact List.prefix_append _ _
        rcases List.prefix_or_prefix_of_prefix hpfx
          (show L1 <+: L1 ++ L2 from List.prefix_append L1 L2) with h' | h'
        · exact h'
        · exact absurd h' hx
      obtain ⟨M', hM'⟩ := hpx
      have hM'ne : M' ≠ [] := by
        intro hM''
        apply hx
        rw [hM''] at hM'
        rw [List.append_nil] at hM'
        exact hM' ▸ List.prefix_refl _
      have hLy : M' ++ L2 = leaves y := by
        have hh : leaves x ++ (M' ++ L2) = leaves x ++ leaves y := by
          calc leaves x ++ (M' ++ L2) = (leaves x ++ M') ++ L2 := (List.append_assoc ..).symm
            _ = L1 ++ L2 := by rw [hM']
            _ = leaves x ++ leaves y := h.symm
        exact List.append_cancel_left hh
      obtain ⟨w, z, hw, hz, hev⟩ := ihy hM'ne h2 hLy.symm
      refine ⟨x * w, z, ?_, hz, ?_⟩
      · show leaves x ++ leaves w = _
        rw [hw, hM']
      · show evalMagma a x * evalMagma a y = _
        rw [hev]
        rw [show evalMagma a (x * w) = evalMagma a x * evalMagma a w from rfl]
        rw [← mul_assoc]

/-- 25. Theorem: if `∘` on a nonempty set is associative, then any bracketing of
`a₁ ∘ ⋯ ∘ aₙ` (keeping the order) gives the same result. -/
theorem evalMagma_eq_of_leaves_eq {S : Type} [Semigroup S] {n : ℕ} (hn : 1 ≤ n) (a : Fin n → S)
    {t₁ t₂ : FreeMagma (Fin n)} (h : leaves t₁ = leaves t₂) :
    evalMagma a t₁ = evalMagma a t₂ := by
  revert t₂
  induction t₁ with
  | ih1 i =>
    intro t₂ h
    have h2 : leaves t₂ = [i] := h.symm
    induction t₂ with
    | ih1 j => simp [leaves] at h2; subst h2; rfl
    | ih2 u v ihu ihv =>
      have hu := leaves_ne_nil u
      have hv := leaves_ne_nil v
      simp only [leaves] at h2
      rcases List.append_eq_singleton_iff.mp h2 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact absurd h1 hu
      · exact absurd h2' hv
  | ih2 u v ihu ihv =>
    intro t₂ h
    have h' : leaves t₂ = leaves u ++ leaves v := by rw [← h]; rfl
    obtain ⟨A, B, hA, hB, hev⟩ := evalMagma_decomp a t₂ (leaves_ne_nil u) (leaves_ne_nil v) h'
    have hpu : evalMagma a u = evalMagma a A := ihu hA.symm
    have hpv : evalMagma a v = evalMagma a B := ihv hB.symm
    show evalMagma a u * evalMagma a v = _
    rw [hpu, hpv, hev]

/-- 26. Definition: the left-associated product: `[a₁, …, aₙ]` is `a₁` for `n = 1`,
`a₁ ∘ a₂` for `n = 2`, and `[a₁, …, aₙ₋₁] ∘ aₙ` for `n ≥ 3`. -/
def leftProd {S : Type} [Mul S] : List S → Option S
  | [] => none
  | [a] => some a
  | a :: b :: l => leftProd ((a * b) :: l)

/-- 27. Example: `7 - 3 ≠ 3 - 7`, so subtraction is not commutative. -/
theorem sub_not_comm : (7 : ℤ) - 3 ≠ 3 - 7 := by
  norm_num

/-- 28. Definition: `∘` is commutative if `a ∘ b = b ∘ a` for all `a`, `b`. -/
def Commutative {S : Type} (op : S → S → S) : Prop :=
  ∀ a b, op a b = op b a

/-- 29. Theorem: if `∘` is associative and commutative, then any bracketing and
any reordering of `a₁, …, aₙ` gives the same result. -/
theorem evalMagma_eq_of_perm {S : Type} [CommSemigroup S] {n : ℕ} (hn : 1 ≤ n) (a : Fin n → S)
    {t₁ t₂ : FreeMagma (Fin n)} (h : (leaves t₁).Perm (leaves t₂)) :
    evalMagma a t₁ = evalMagma a t₂ := by
  have key : ∀ t : FreeMagma (Fin n),
      ((leaves t).map (fun i => (a i : WithOne S))).prod
        = ((evalMagma a t : S) : WithOne S) := by
    intro t
    induction t with
    | ih1 i => rfl
    | ih2 u v ihu ihv =>
      show _ = ((evalMagma a u * evalMagma a v : S) : WithOne S)
      rw [WithOne.coe_mul, ← ihu, ← ihv]
      rw [show (leaves (u * v)).map (fun i => (a i : WithOne S))
          = (leaves u).map (fun i => (a i : WithOne S)) ++
            (leaves v).map (fun i => (a i : WithOne S)) from List.map_append ..]
      exact List.prod_append
  have h1 : ((List.map (fun i => (a i : WithOne S)) (leaves t₁)).prod)
      = ((evalMagma a t₁ : S) : WithOne S) := key t₁
  have h2 : ((List.map (fun i => (a i : WithOne S)) (leaves t₂)).prod)
      = ((evalMagma a t₂ : S) : WithOne S) := key t₂
  have hp : ((List.map (fun i => (a i : WithOne S)) (leaves t₁)).prod)
      = ((List.map (fun i => (a i : WithOne S)) (leaves t₂)).prod) :=
    List.Perm.prod_eq (h.map (fun i => (a i : WithOne S)))
  rw [h1, h2] at hp
  exact WithOne.coe_inj.mp hp

/-- The operation `a ∘ b = ab - (a + b)` on `ℤ`. -/
def opZ (a b : ℤ) : ℤ := a * b - (a + b)

/-- 30. Example: `a ∘ b = ab - (a+b)` on `ℤ` is commutative but not associative:
`(1 ∘ 0) ∘ 0 = 1` while `1 ∘ (0 ∘ 0) = -1`. -/
theorem opZ_example :
    (∀ a b : ℤ, opZ a b = opZ b a) ∧
    ¬ Associative opZ ∧
    opZ (opZ 1 0) 0 = 1 ∧ opZ 1 (opZ 0 0) = -1 ∧
    opZ (opZ 2 3) (opZ 5 7) = -1 ∧ opZ (opZ 2 5) (opZ 3 7) = 19 := by
  refine ⟨fun a b => by simp [opZ, mul_comm, add_comm], ?_, by decide, by decide, by decide,
    by decide⟩
  intro h
  have := h 1 0 0
  norm_num [opZ] at this

/-- 31. Definition: `∘` distributes on the left over `⊕` if
`a ∘ (b ⊕ c) = (a ∘ b) ⊕ (a ∘ c)`; on the right if
`(a ⊕ b) ∘ c = (a ∘ c) ⊕ (b ∘ c)`; and distributes over `⊕` if both hold. -/
def LeftDistributive {S : Type} (op add : S → S → S) : Prop :=
  ∀ a b c, op a (add b c) = add (op a b) (op a c)

def RightDistributive {S : Type} (op add : S → S → S) : Prop :=
  ∀ a b c, add (op a c) (op b c) = op (add a b) c

def Distributive {S : Type} (op add : S → S → S) : Prop :=
  LeftDistributive op add ∧ RightDistributive op add

/-- 32. Theorem: if `⊕` is associative and `∘` distributes on the left over `⊕`,
then `b ∘ (a₁ ⊕ ⋯ ⊕ aₙ) = (b ∘ a₁) ⊕ ⋯ ⊕ (b ∘ aₙ)`. -/
theorem left_distrib_fold {S : Type} (op add : S → S → S)
    (hassoc : Associative add) (hdist : LeftDistributive op add) (b a : S) (l : List S) :
    op b (l.foldl add a) = (l.map (op b)).foldl add (op b a) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    exact congrArg (fun t => List.foldl add t (List.map (op b) l)) (hdist b a x)

/-- 33. Theorem: if `⊕` is associative and `∘` distributes on the right over `⊕`,
then `(a₁ ⊕ ⋯ ⊕ aₙ) ∘ b = (a₁ ∘ b) ⊕ ⋯ ⊕ (aₙ ∘ b)`. -/
theorem right_distrib_fold {S : Type} (op add : S → S → S)
    (hassoc : Associative add) (hdist : RightDistributive op add) (b a : S) (l : List S) :
    op (l.foldl add a) b = (l.map (fun x => op x b)).foldl add (op a b) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    exact congrArg (fun t => List.foldl add t (List.map (fun x => op x b) l)) (hdist a x b).symm

/-- 34. Theorem: if `⊕` is associative and `∘` distributes over `⊕` on both sides,
then both generalized distributive identities hold simultaneously. -/
theorem distrib_fold {S : Type} (op add : S → S → S)
    (hassoc : Associative add) (hdist : Distributive op add) (b a : S) (l : List S) :
    op b (l.foldl add a) = (l.map (op b)).foldl add (op b a) ∧
    op (l.foldl add a) b = (l.map (fun x => op x b)).foldl add (op a b) := by
  exact ⟨left_distrib_fold op add hassoc hdist.1 b a l,
    right_distrib_fold op add hassoc hdist.2 b a l⟩

end Det
