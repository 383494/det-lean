import DetLean.Prelude
import Mathlib.Tactic

/-!
# Inversions, signs and permutations

Skeleton of the basic theory of the inversion count `τ`, the sign `s` of a list of
integers, and the sign of a permutation of `Fin n`.
-/

namespace Det

/-! ## Number of inversions and sign of a list -/

private lemma getElem!_of_lt (c : List ℤ) {i : ℕ} (h : i < c.length) : c[i]! = c[i]'h := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

private lemma getElem!_append_left (c d : List ℤ) {i : ℕ} (h : i < c.length) :
    (c ++ d)[i]! = c[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

private lemma last_get (c : List ℤ) (x : ℤ) : (c ++ [x])[Fin.last c.length]! = x := by
  show (c ++ [x])[c.length]! = x
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
  simp

private lemma prod_finRange {M : Type} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).prod = ∏ a, f a := by
  rw [Fin.prod_univ_def]


private lemma prod_map_filter {α M : Type} [DecidableEq α] [CommMonoid M] (l : List α)
    (hl : l.Nodup) (p : α → Bool) (f : α → M) :
    ((l.filter p).map f).prod = ∏ a ∈ l.toFinset, if p a then f a else 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl'⟩ := hl
    have ha' : a ∉ l.toFinset := by simpa using ha
    by_cases h : p a
    · rw [List.filter_cons_of_pos h, List.map_cons, List.prod_cons, ih hl',
        List.toFinset_cons, Finset.prod_insert ha', if_pos h]
    · rw [List.filter_cons_of_neg h, ih hl', List.toFinset_cons, Finset.prod_insert ha', if_neg h]
      exact (one_mul _).symm

private lemma prod_finRange_pair_toFinset (n : ℕ) :
    ((List.finRange n : List (Fin n)) ×ˢ List.finRange n).toFinset = Finset.univ := by
  ext a
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  rw [List.mem_product]
  exact ⟨List.mem_finRange _, List.mem_finRange _⟩

private lemma length_filter_eq_sum {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (p : α → Bool) :
    (l.filter p).length = ∑ a ∈ l.toFinset, if p a then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha, hl'⟩ := hl
    have ha' : a ∉ l.toFinset := by simpa using ha
    by_cases h : p a
    · rw [List.filter_cons_of_pos h, List.length_cons, ih hl', List.toFinset_cons,
        Finset.sum_insert ha', if_pos h]
      omega
    · rw [List.filter_cons_of_neg h, ih hl', List.toFinset_cons, Finset.sum_insert ha', if_neg h]
      exact (Nat.zero_add _).symm

/-- The inversion count written as a sum over pairs of positions. -/
private lemma τ_eq_sum_pair (c : List ℤ) :
    τ c = ∑ p : Fin c.length × Fin c.length,
      if p.1 < p.2 ∧ c[p.1.1]! > c[p.2.1]! then 1 else 0 := by
  simp only [τ]
  rw [show (List.filter (fun p => decide ((decide (p.1 < p.2) && decide (c[p.1]! > c[p.2]!)) = true))
        ((List.finRange c.length).product (List.finRange c.length)))
      = (List.filter (fun p : Fin c.length × Fin c.length =>
          decide ((decide (p.1 < p.2) && decide (c[p.1.1]! > c[p.2.1]!)) = true))
        ((List.finRange c.length) ×ˢ (List.finRange c.length))) from rfl]
  rw [length_filter_eq_sum _ ((List.nodup_finRange _).product (List.nodup_finRange _))]
  rw [prod_finRange_pair_toFinset]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.1 < p.2 ∧ c[p.1.1]! > c[p.2.1]! <;> simp [h]

private lemma sum_filter_length (c : List ℤ) (x : ℤ) :
    (∑ i : Fin c.length, (if x < c[i.1]! then (1:ℕ) else 0))
      = (c.filter (fun y => x < y)).length := by
  have hc : (∑ i : Fin c.length, (if x < c[i.1]! then (1:ℕ) else 0))
      = (List.countP (fun y => decide (x < y)) c) := by
    induction c with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem!_cons_zero, Fin.val_succ, List.getElem!_cons_succ]
      rw [ih, List.countP_cons]
      by_cases h : x < a <;> simp [h]
      omega
  rw [hc, List.countP_eq_length_filter]

/-- Appending `x` at the end adds one inversion per earlier entry greater than `x`. -/
lemma τ_append_singleton (c : List ℤ) (x : ℤ) :
    τ (c ++ [x]) = τ c + (c.filter (fun y => x < y)).length := by
  rw [τ_eq_sum_pair]
  rw [show τ c = ∑ p : Fin c.length × Fin c.length,
      if p.1 < p.2 ∧ c[p.1.1]! > c[p.2.1]! then 1 else 0 from τ_eq_sum_pair c]
  rw [show (c ++ [x]).length = c.length + 1 from by simp]
  rw [Fintype.sum_prod_type]
  rw [show (∑ i : Fin (c.length + 1), ∑ y : Fin (c.length + 1),
        (if i < y ∧ (c ++ [x])[(i.1 : ℕ)]! > (c ++ [x])[(y.1 : ℕ)]! then (1:ℕ) else 0))
      = (∑ i : Fin (c.length + 1), ∑ y : Fin c.length,
          (if i < y.castSucc ∧ (c ++ [x])[(i.1 : ℕ)]! > (c ++ [x])[(y.castSucc.1 : ℕ)]! then (1:ℕ) else 0))
        + (∑ i : Fin (c.length + 1),
          (if i < Fin.last c.length ∧ (c ++ [x])[(i.1 : ℕ)]! > x then (1:ℕ) else 0)) from by
    rw [show (∑ i : Fin (c.length + 1), ∑ y : Fin (c.length + 1),
          (if i < y ∧ (c ++ [x])[(i.1 : ℕ)]! > (c ++ [x])[(y.1 : ℕ)]! then (1:ℕ) else 0))
        = ∑ i : Fin (c.length + 1), ((∑ y : Fin c.length,
            (if i < y.castSucc ∧ (c ++ [x])[(i.1 : ℕ)]! > (c ++ [x])[(y.castSucc.1 : ℕ)]! then (1:ℕ) else 0))
          + (if i < Fin.last c.length ∧ (c ++ [x])[(i.1 : ℕ)]! > x then (1:ℕ) else 0)) from by
      apply Finset.sum_congr rfl
      intro i _
      have hh := Fin.sum_univ_castSucc (f := fun y : Fin (c.length + 1) =>
        (if i < y ∧ (c ++ [x])[(i.1 : ℕ)]! > (c ++ [x])[(y.1 : ℕ)]! then (1:ℕ) else 0))
      have hlast : (c ++ [x])[(Fin.last c.length : Fin (c.length + 1)).1]! = x := by
        show (c ++ [x])[c.length]! = x
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
        simp
      rw [hh]
      exact congrArg (fun t => (∑ y : Fin c.length,
          (if i < y.castSucc ∧ (c ++ [x])[(i.1 : ℕ)]! > (c ++ [x])[(y.castSucc.1 : ℕ)]! then (1:ℕ) else 0))
          + (if i < Fin.last c.length ∧ (c ++ [x])[(i.1 : ℕ)]! > t then (1:ℕ) else 0)) hlast]
    rw [Finset.sum_add_distrib]]
  rw [show (∑ i : Fin (c.length + 1), ∑ y : Fin c.length,
        (if i < y.castSucc ∧ (c ++ [x])[(i.1 : ℕ)]! > (c ++ [x])[(y.castSucc.1 : ℕ)]! then (1:ℕ) else 0))
      = ∑ i : Fin c.length, ∑ y : Fin c.length, (if i < y ∧ c[(i.1 : ℕ)]! > c[(y.1 : ℕ)]! then (1:ℕ) else 0) from by
    rw [Fin.sum_univ_castSucc]
    rw [show (∑ y : Fin c.length,
          (if (Fin.last c.length) < y.castSucc ∧ (c ++ [x])[((Fin.last c.length).1 : ℕ)]!
              > (c ++ [x])[(y.castSucc.1 : ℕ)]! then (1:ℕ) else 0)) = 0 from by
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro hh
      exact absurd hh.1 (not_lt.mpr (Fin.le_last _))]
    rw [Nat.add_zero]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro y _
    rw [show (c ++ [x])[(i.castSucc.1 : ℕ)]! = c[(i.1 : ℕ)]! from getElem!_append_left c [x] i.2]
    rw [show (c ++ [x])[(y.castSucc.1 : ℕ)]! = c[(y.1 : ℕ)]! from getElem!_append_left c [x] y.2]
    rfl]
  rw [show (∑ i : Fin (c.length + 1),
        (if i < Fin.last c.length ∧ (c ++ [x])[(i.1 : ℕ)]! > x then (1:ℕ) else 0))
      = (c.filter (fun y => x < y)).length from by
    rw [Fin.sum_univ_castSucc]
    rw [show (if (Fin.last c.length) < Fin.last c.length
          ∧ (c ++ [x])[(Fin.last c.length : Fin (c.length + 1)).1]! > x then (1:ℕ) else 0) = 0 from by
      rw [if_neg]
      intro hh
      exact absurd hh.1 (lt_irrefl _)]
    rw [Nat.add_zero]
    have hcount : (∑ i : Fin c.length,
          (if i.castSucc < Fin.last c.length ∧ (c ++ [x])[(i.castSucc.1 : ℕ)]! > x
            then (1:ℕ) else 0))
        = ∑ i : Fin c.length, (if x < c[i.1]! then (1:ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show (c ++ [x])[(i.castSucc.1 : ℕ)]! = c[i.1]! from getElem!_append_left c [x] i.2]
      have hlt : i.castSucc < Fin.last c.length := Fin.castSucc_lt_last i
      by_cases h : x < c[i.1]!
      · rw [if_pos ⟨hlt, by omega⟩, if_pos h]
      · rw [if_neg (fun hh => h (by omega)), if_neg h]
    rw [hcount]
    exact sum_filter_length c x]
  congr 1
  exact (Fintype.sum_prod_type' (fun i j : Fin c.length =>
    if i < j ∧ c[↑i]! > c[↑j]! then (1:ℕ) else 0)).symm


private lemma sgn_eq_sign (x : ℤ) : sgn x = Int.sign x := by
  simp only [sgn]
  split_ifs with h1 h2
  · exact (Int.sign_eq_one_of_pos h1).symm
  · exact (Int.sign_eq_zero_iff_zero.mpr h2).symm
  · exact (Int.sign_eq_neg_one_of_neg (by omega)).symm

/-- The sign of a list written as a product over pairs of positions. -/
private lemma s_eq_prod_pair (c : List ℤ) :
    s c = ∏ p : Fin c.length × Fin c.length,
      if p.1 < p.2 then sgn (c[p.2.1]! - c[p.1.1]!) else 1 := by
  simp only [s]
  rw [show (List.finRange c.length).product (List.finRange c.length)
      = (List.finRange c.length) ×ˢ (List.finRange c.length) from rfl]
  rw [prod_map_filter _ ((List.nodup_finRange _).product (List.nodup_finRange _)) _ _]
  rw [prod_finRange_pair_toFinset]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p.1 < p.2 <;> simp [h]

private lemma value_split (c : List ℤ) (x : ℤ) (p1 : Fin (c.length + 1)) :
    (c ++ [x])[p1.1]! = if p1 < Fin.last c.length then c[p1.1]! else x := by
  by_cases h : p1 < Fin.last c.length
  · rw [if_pos h]
    exact getElem!_append_left c [x] h
  · rw [if_neg h]
    have hp : p1 = Fin.last c.length := Fin.eq_last_of_not_lt h
    rw [hp]
    exact last_get c x

private lemma term_s (c : List ℤ) (x : ℤ) (p : Fin (c.length + 1) × Fin (c.length + 1)) :
    (if p.1 < p.2 then sgn ((c ++ [x])[p.2.1]! - (c ++ [x])[p.1.1]!) else (1:ℤ))
      = (if p.1 < p.2 ∧ p.2 < Fin.last c.length then sgn (c[p.2.1]! - c[p.1.1]!)
        else if p.2 = Fin.last c.length ∧ p.1 < p.2 then sgn (x - c[p.1.1]!) else 1) := by
  rw [value_split c x p.2, value_split c x p.1]
  by_cases h2 : p.2 < Fin.last c.length <;> by_cases h : p.1 < p.2
  · have hp1 : p.1 < Fin.last c.length := lt_trans h h2
    simp [h, h2, hp1]
  · simp [h, h2]
  · have hpe : p.2 = Fin.last c.length := Fin.eq_last_of_not_lt h2
    have hp1 : p.1 < Fin.last c.length := by rw [← hpe]; exact h
    simp [h, h2, hpe, hp1]
  · simp [h, h2]

private lemma prod_Iio_succ {M : Type} [CommMonoid M] (n : ℕ)
    (f : Fin (n+1) → Fin (n+1) → M) (g : Fin n → Fin n → M) (a : Fin n → M)
    (h1 : ∀ i j : Fin n, f i.castSucc j.castSucc = g i j)
    (h2 : ∀ i : Fin n, f i.castSucc (Fin.last n) = a i) :
    (∏ i : Fin (n+1), ∏ j : Fin (n+1), if i < j then f i j else 1)
      = (∏ i : Fin n, ∏ j : Fin n, if i < j then g i j else 1) * (∏ i : Fin n, a i) := by
  rw [show (∏ i : Fin (n+1), ∏ j : Fin (n+1), if i < j then f i j else (1:M))
      = (∏ i : Fin n, ∏ j : Fin (n+1), if i.castSucc < j then f i.castSucc j else 1)
        * (∏ j : Fin (n+1), if (Fin.last n) < j then f (Fin.last n) j else 1) from
      Fin.prod_univ_castSucc _]
  rw [show (∏ j : Fin (n+1), if (Fin.last n) < j then f (Fin.last n) j else (1:M)) = 1 from by
    apply Finset.prod_eq_one
    intro j _
    rw [if_neg]
    exact not_lt.mpr (Fin.le_last j)]
  rw [mul_one]
  rw [show (∏ i : Fin n, ∏ j : Fin (n+1), if i.castSucc < j then f i.castSucc j else (1:M))
      = ∏ i : Fin n, ((∏ j : Fin n, if i.castSucc < j.castSucc then f i.castSucc j.castSucc else 1)
          * (if i.castSucc < Fin.last n then f i.castSucc (Fin.last n) else 1)) from by
    apply Finset.prod_congr rfl
    intro i _
    exact Fin.prod_univ_castSucc _]
  rw [Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : i < j
    · rw [if_pos (Fin.castSucc_lt_castSucc_iff.mpr h), if_pos h, h1]
    · rw [if_neg (fun hh => h (Fin.castSucc_lt_castSucc_iff.mp hh)), if_neg h]
  · apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (Fin.castSucc_lt_last i), h2]

/-- The sign of `c ++ [x]` factors through the signs of `x - y` for `y ∈ c`. -/
lemma s_append_singleton (c : List ℤ) (x : ℤ) :
    s (c ++ [x]) = s c * (c.map fun y => sgn (x - y)).prod := by
  have hL : s (c ++ [x]) = ∏ p : Fin (c.length + 1) × Fin (c.length + 1),
      (if p.1 < p.2 then sgn ((c ++ [x])[p.2.1]! - (c ++ [x])[p.1.1]!) else (1:ℤ)) := by
    rw [s_eq_prod_pair, List.length_append, List.length_singleton]
  have hR : s c = ∏ p : Fin c.length × Fin c.length,
      (if p.1 < p.2 then sgn (c[p.2.1]! - c[p.1.1]!) else 1) := s_eq_prod_pair c
  have hmap : (c.map fun y => sgn (x - y)).prod
      = ∏ y : Fin c.length, sgn (x - c[y.1]!) := by
    conv_lhs => rw [← List.finRange_map_getElem (l := c)]
    rw [List.map_map, prod_finRange]
    apply Finset.prod_congr rfl
    intro y _
    rw [Function.comp_apply]
    congr 2
    exact (getElem!_of_lt c y.2).symm
  rw [hL, hR, hmap]
  rw [Finset.prod_congr rfl (fun p _ => term_s c x p)]
  rw [Fintype.prod_prod_type]
  have H : (∏ i : Fin (c.length + 1), ∏ j : Fin (c.length + 1),
        if i < j then (if i < j ∧ j < Fin.last c.length then sgn (c[j.1]! - c[i.1]!)
          else if j = Fin.last c.length ∧ i < j then sgn (x - c[i.1]!) else 1) else 1)
        = (∏ i : Fin c.length, ∏ j : Fin c.length,
            if i < j then (if i < j then sgn (c[j.1]! - c[i.1]!) else 1) else (1:ℤ))
          * (∏ i : Fin c.length, sgn (x - c[i.1]!)) :=
    prod_Iio_succ c.length
      (fun i j => if i < j ∧ j < Fin.last c.length then sgn (c[j.1]! - c[i.1]!)
        else if j = Fin.last c.length ∧ i < j then sgn (x - c[i.1]!) else 1)
      (fun i j => if i < j then sgn (c[j.1]! - c[i.1]!) else 1)
      (fun i => sgn (x - c[i.1]!))
      (fun i j => by by_cases h : i < j <;> simp [h, Fin.castSucc_lt_castSucc_iff])
      (fun i => by simp [Fin.castSucc_lt_last i])
  have HR : (∏ i : Fin c.length, ∏ j : Fin c.length,
        if i < j then (if i < j then sgn (c[j.1]! - c[i.1]!) else 1) else (1:ℤ))
      = ∏ i : Fin c.length, ∏ j : Fin c.length,
        if i < j then sgn (c[j.1]! - c[i.1]!) else 1 := by
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : i < j <;> simp [h]
  have Hgoal : (∏ i : Fin (c.length + 1), ∏ j : Fin (c.length + 1),
        (if i < j ∧ j < Fin.last c.length then sgn (c[j.1]! - c[i.1]!)
          else if j = Fin.last c.length ∧ i < j then sgn (x - c[i.1]!) else (1:ℤ)))
      = ∏ i : Fin (c.length + 1), ∏ j : Fin (c.length + 1),
        if i < j then (if i < j ∧ j < Fin.last c.length then sgn (c[j.1]! - c[i.1]!)
          else if j = Fin.last c.length ∧ i < j then sgn (x - c[i.1]!) else 1) else 1 := by
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : i < j
    · rw [if_pos h]
    · rw [if_neg h]
      rw [if_neg (fun hh => h hh.1)]
      rw [if_neg (fun hh => h hh.2)]
  rw [Hgoal, H, HR]
  congr 1
  exact (Fintype.prod_prod_type' (fun i j : Fin c.length =>
    if i < j then sgn (c[j.1]! - c[i.1]!) else 1)).symm

set_option linter.unusedVariables false in
/-- A nodup list can be written with a prescribed element last, up to permutation. -/
lemma τ_erase_duplicate (c : List ℤ) (x : ℤ) (h : c.Nodup) (hx : x ∈ c) :
    ∃ d : List ℤ, List.Perm c (d ++ [x]) ∧ d.length + 1 = c.length := by
  refine ⟨c.erase x, ?_, ?_⟩
  · have hp := List.perm_cons_erase hx
    have h2 : List.Perm (x :: c.erase x) (c.erase x ++ [x]) :=
      (List.perm_append_comm (l₁ := [x]) (l₂ := c.erase x))
    exact hp.trans h2
  · rw [List.length_erase_of_mem hx]
    have : 0 < c.length := List.length_pos_of_mem hx
    omega

/-- The sign is multiplicative. -/
lemma sgn_prod {x y : ℤ} : sgn (x * y) = sgn x * sgn y := by
  rw [sgn_eq_sign, sgn_eq_sign, sgn_eq_sign, Int.sign_mul]

/-- Positive integers have sign `1`. -/
lemma sgn_eq_one_of_pos {x : ℤ} (h : 0 < x) : sgn x = 1 := by
  rw [sgn_eq_sign, Int.sign_eq_one_of_pos h]

/-- Negative integers have sign `-1`. -/
lemma sgn_eq_neg_one_of_neg {x : ℤ} (h : x < 0) : sgn x = -1 := by
  rw [sgn_eq_sign, Int.sign_eq_neg_one_of_neg h]

/-- Zero has sign `0`. -/
lemma sgn_eq_zero_of_eq_zero {x : ℤ} (h : x = 0) : sgn x = 0 := by
  rw [sgn_eq_sign, h]
  rfl

/-- The sign is multiplicative over powers. -/
lemma sgn_pow (x : ℤ) (k : ℕ) : sgn (x ^ k) = sgn x ^ k := by
  rw [sgn_eq_sign, sgn_eq_sign]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Int.sign_mul, ih]

private lemma nodup_getElem_ne (c : List ℤ) (h : c.Nodup) {i j : Fin c.length} (hij : i ≠ j) :
    c[i.1]! ≠ c[j.1]! := by
  rw [getElem!_of_lt c i.2, getElem!_of_lt c j.2]
  intro he
  exact hij (Fin.ext (h.getElem_inj_iff.mp he))

private lemma sgn_sub_nodup (c : List ℤ) (h : c.Nodup) (i j : Fin c.length) (hij : i < j) :
    sgn (c[j.1]! - c[i.1]!) = if c[i.1]! < c[j.1]! then 1 else -1 := by
  have hne : c[i.1]! ≠ c[j.1]! := nodup_getElem_ne c h (ne_of_lt hij)
  rw [sgn_eq_sign]
  rcases lt_or_gt_of_ne hne with hh | hh
  · rw [if_pos hh]
    exact Int.sign_eq_one_of_pos (sub_pos.mpr hh)
  · rw [if_neg (not_lt.mpr (le_of_lt hh))]
    exact Int.sign_eq_neg_one_of_neg (sub_neg.mpr hh)

/-- A nodup list with no inversions is increasing, so has sign `1`. -/
lemma s_eq_one_of_nodup_of_τ_eq_zero (c : List ℤ) (h : c.Nodup) (hτ : τ c = 0) :
    s c = 1 := by
  rw [s_eq_prod_pair]
  apply Finset.prod_eq_one
  rintro ⟨i, j⟩ _
  by_cases hij : i < j
  · rw [if_pos hij, sgn_sub_nodup c h i j hij]
    have hle : ¬ c[i.1]! > c[j.1]! := by
      intro hgt
      have h1 : (∑ p : Fin c.length × Fin c.length,
          if p.1 < p.2 ∧ c[p.1.1]! > c[p.2.1]! then (1:ℕ) else 0) = 0 := by
        rw [← τ_eq_sum_pair]
        exact hτ
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => Nat.zero_le _)).mp h1 (i, j)
        (Finset.mem_univ _)
      rw [if_pos ⟨hij, hgt⟩] at h2
      exact Nat.one_ne_zero h2
    rw [if_pos (lt_of_le_of_ne (le_of_not_gt hle) (nodup_getElem_ne c h (ne_of_lt hij)))]
  · rw [if_neg hij]

/-! ## Permutations of `Fin n` -/

/-- The sign of a permutation, as an integer. -/
def permSign (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℤ := (σ.sign : ℤ)

/-- A transposition has sign `-1`. -/
theorem permSign_swap {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    permSign n (Equiv.swap i j) = -1 := by
  unfold permSign
  rw [Equiv.Perm.sign_swap h]
  norm_num

/-- The sign is a multiplicative homomorphism on permutations. -/
theorem permSign_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permSign n (σ * τ) = permSign n σ * permSign n τ := by
  unfold permSign
  rw [Equiv.Perm.sign_mul]
  push_cast
  ring

/-- The sign is the product of `-1` over the inversions of the permutation. -/
theorem permSign_eq_prod (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permSign n σ = ∏ j : Fin n, ∏ i ∈ Finset.Iio j, (if σ i < σ j then (1 : ℤ) else -1) := by
  unfold permSign
  rw [σ.sign_eq_prod_prod_Iio]
  push_cast
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> rfl

private lemma ofFn_getElem! {n : ℕ} (f : Fin n → ℤ) (i : Fin n) :
    (List.ofFn f)[i.1]! = f i := by
  rw [getElem!_of_lt _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]

private lemma sign_pair_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} (h : i ≠ j) :
    (if σ i < σ j then (1 : ℤ) else -1) = sgn ((σ j : ℤ) - (σ i : ℤ)) := by
  have hne : σ i ≠ σ j := fun hc => h (σ.injective hc)
  have hv : (σ i : ℕ) ≠ (σ j : ℕ) := fun hc => hne (Fin.ext hc)
  rw [sgn_eq_sign]
  rcases lt_or_gt_of_ne hv with h' | h'
  · rw [if_pos (by rw [Fin.lt_def]; exact h')]
    exact (Int.sign_eq_one_of_pos (by omega)).symm
  · rw [if_neg (by rw [Fin.lt_def]; omega)]
    exact (Int.sign_eq_neg_one_of_neg (by omega)).symm

/-- The sign of a permutation agrees with the sign of its list of values. -/
theorem permSign_eq_s (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permSign n σ = s (List.ofFn fun i => (σ i : ℤ)) := by
  rw [permSign_eq_prod]
  have hL : (∏ j : Fin n, ∏ i ∈ Finset.Iio j, (if σ i < σ j then (1 : ℤ) else -1))
      = ∏ j : Fin n, ∏ i : Fin n,
          if i < j then (if σ i < σ j then (1 : ℤ) else -1) else 1 := by
    apply Finset.prod_congr rfl
    intro j _
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp
  have hR : s (List.ofFn fun i => (σ i : ℤ))
      = ∏ j : Fin n, ∏ i : Fin n,
          if i < j then sgn ((σ j : ℤ) - (σ i : ℤ)) else 1 := by
    rw [s_eq_prod_pair, List.length_ofFn]
    rw [Fintype.prod_prod_type_right]
    apply Finset.prod_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i < j
    · rw [if_pos h, if_pos h]
      rw [ofFn_getElem!, ofFn_getElem!]
    · rw [if_neg h, if_neg h]
  rw [hL, hR]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i < j
  · rw [if_pos h, if_pos h]
    exact sign_pair_eq σ (ne_of_lt h)
  · rw [if_neg h, if_neg h]

end Det
