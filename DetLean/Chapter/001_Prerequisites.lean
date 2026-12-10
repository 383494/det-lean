import DetLean.Prelude
import DetLean.Permutation
import Mathlib.Tactic

/-!
# Prerequisites

Notation for locating the position of an item in a list after deletions, the
notion of a permutation, the sign of an integer and of a list of integers, and
the relation between the sign of a permutation and its inversion count.
-/

namespace Det

/-! ## Chained relations -/

/-- `a = b = c` abbreviates `a = b` and `b = c`; similarly for `<`, `≤` and mixed chains. -/
def EqChain {α : Type} (R : α → α → Prop) (xs : List α) : Prop :=
  ∀ p ∈ xs.zip xs.tail, R p.1 p.2

/-! ## Locating missing items -/

/-- The list obtained from `l` by deleting the entries at the `1`-based positions `is`,
keeping the order of the remaining entries. -/
def deleteAt (l : List ℤ) (is : List ℕ) : List ℤ :=
  (l.zip (List.range l.length)).filterMap fun p =>
    if (p.2 + 1) ∈ is then none else some p.1

/-- The `1`-based position of `x` in `l` (`l.length + 1` if `x` does not occur). -/
def position (x : ℤ) (l : List ℤ) : ℕ := l.idxOf x + 1

/-- 1.1 (Example): from `1, …, 10` delete the entries `2, 6, 8`; the position of a
remaining entry `x` is `x - (ρ x 2 + ρ x 6 + ρ x 8)`, matching the piecewise description. -/
theorem position_example (x : ℤ) (hx : x ∈ [1, 3, 4, 5, 7, 9, 10]) :
    (([1, 3, 4, 5, 7, 9, 10] : List ℤ).idxOf x + 1 : ℤ)
      = x - ((ρ x 2 : ℤ) + (ρ x 6 : ℤ) + (ρ x 8 : ℤ)) := by
  rcases List.mem_cons.1 hx with rfl | hx
  · norm_num [ρ]
  rcases List.mem_cons.1 hx with rfl | hx
  · norm_num [ρ]
  rcases List.mem_cons.1 hx with rfl | hx
  · norm_num [ρ]
  rcases List.mem_cons.1 hx with rfl | hx
  · norm_num [ρ]
  rcases List.mem_cons.1 hx with rfl | hx
  · norm_num [ρ]
  rcases List.mem_cons.1 hx with rfl | hx
  · norm_num [ρ]
  rcases List.mem_cons.1 hx with rfl | hx
  · norm_num [ρ]
  simp at hx

/-- 1.2 (Definition, ρ-notation): `ρ i j = 0` if `i < j`, and `1` otherwise. -/
theorem ρ_add_ρ_comm (i j : ℤ) : ρ i j + ρ j i = if i = j then 2 else 1 := by
  by_cases hij : i < j
  · have hji : ¬ j < i := by omega
    have hne : i ≠ j := by omega
    simp [ρ, hij, hji, hne]
  · rcases (by omega : j ≤ i).eq_or_lt with heq | hlt
    · subst heq; simp [ρ]
    · have hne : ¬ i = j := by omega
      simp [ρ, hlt, hij, hne]

private lemma map_range_zip_range {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.map f (List.range n)).zip (List.range n) = (List.range n).map (fun i => (f i, i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.zip_append (by simp), ih, List.map_append]
    rfl

private lemma filterMap_ite_none_some {α β : Type} (l : List α) (p : α → Prop) [DecidablePred p]
    (f : α → β) :
    l.filterMap (fun a => if p a then none else some (f a))
      = (l.filter (fun a => decide (¬ p a))).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases hp : p a
    · simp [hp, ih]
    · simp [hp, ih]

private lemma deleteAt_eq (n : ℕ) (is : List ℕ) :
    deleteAt (List.map (fun k : ℕ => (k : ℤ)) (List.range' 1 n)) is
      = List.map (fun k : ℕ => (k : ℤ)) ((List.range' 1 n).filter (fun k => decide (k ∉ is))) := by
  have hzip : (List.map (fun k : ℕ => (k : ℤ)) (List.range' 1 n)).zip (List.range n)
      = (List.range n).map (fun i => (((1 + i : ℕ) : ℤ), i)) := by
    rw [List.range'_eq_map_range, List.map_map]
    have h : (List.map (fun x => ((1 + x : ℕ) : ℤ)) (List.range n)).zip (List.range n)
        = (List.range n).map (fun i => (((1 + i : ℕ) : ℤ), i)) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.zip_append (by simp), ih, List.map_append]
        rfl
    simpa only [Function.comp_apply] using h
  have hlhs : deleteAt (List.map (fun k : ℕ => (k : ℤ)) (List.range' 1 n)) is
      = List.map (fun x : ℕ => ((1 + x : ℕ) : ℤ))
          ((List.range n).filter (fun x => decide ((1 + x) ∉ is))) := by
    unfold deleteAt
    rw [show (List.range (List.map (fun k : ℕ => (k : ℤ)) (List.range' 1 n)).length)
        = List.range n from by rw [List.length_map, List.length_range']]
    rw [hzip, List.filterMap_map]
    rw [show List.filterMap ((fun p : ℤ × ℕ => if p.2 + 1 ∈ is then none else some p.1) ∘
          fun i => (((1 + i : ℕ) : ℤ), i)) (List.range n)
        = List.filterMap (fun x => if (1 + x : ℕ) ∉ is then some (((1 + x : ℕ) : ℤ)) else none)
          (List.range n) from by
      apply List.filterMap_congr
      intro x _
      show (if x + 1 ∈ is then none else some ((1 + x : ℕ) : ℤ))
        = (if (1 + x : ℕ) ∉ is then some ((1 + x : ℕ) : ℤ) else none)
      rw [show x + 1 = 1 + x from Nat.add_comm _ _]
      by_cases h : (1 + x : ℕ) ∈ is <;> simp [h]]
    rw [show List.filterMap (fun x => if 1 + x ∉ is then some ((1 + x : ℕ) : ℤ) else none) (List.range n)
        = List.filterMap (fun x => if 1 + x ∈ is then none else some ((1 + x : ℕ) : ℤ)) (List.range n) from by
      apply List.filterMap_congr
      intro x _
      by_cases h : (1 + x : ℕ) ∈ is <;> simp [h]]
    rw [filterMap_ite_none_some]
  have hrhs : List.map (fun k : ℕ => (k : ℤ)) ((List.range' 1 n).filter (fun k => decide (k ∉ is)))
      = List.map (fun x : ℕ => ((1 + x : ℕ) : ℤ))
          ((List.range n).filter (fun x => decide ((1 + x) ∉ is))) := by
    rw [List.range'_eq_map_range, List.filter_map, List.map_map]
    rfl
  rw [hlhs, hrhs]

private lemma idxOf_map_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {l : List α} (hl : l.Nodup) {k : α} (hk : k ∈ l) :
    (List.map f l).idxOf (f k) = l.idxOf k := by
  have hlt : l.idxOf k < l.length := List.idxOf_lt_length_iff.2 hk
  have h1 : l[l.idxOf k] = k := List.getElem_idxOf hlt
  have hnd : (List.map f l).Nodup := hl.map hf
  have hlt' : l.idxOf k < (List.map f l).length := by simpa using hlt
  have h2 : (List.map f l)[l.idxOf k] = f k := by
    rw [List.getElem_map, h1]
  rw [← h2, List.idxOf_getElem hnd _ hlt']

private lemma idxOf_eq_length_filter_lt {l : List ℕ} (hs : l.Sorted (· < ·)) {k : ℕ} (hk : k ∈ l) :
    l.idxOf k = (l.filter (fun j => decide (j < k))).length := by
  induction l with
  | nil => simp at hk
  | cons a t ih =>
    have ht : t.Sorted (· < ·) := hs.tail
    rcases List.mem_cons.1 hk with rfl | hk
    · have hnil : (List.filter (fun j => decide (j < k)) t) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        simp only [decide_eq_true_eq, not_lt]
        exact le_of_lt ((List.sorted_cons.1 hs).1 j hj)
      rw [List.filter_cons_of_neg (by simp)]
      simp [hnil]
    · have ha_lt : a < k := (List.sorted_cons.1 hs).1 k hk
      rw [List.filter_cons_of_pos (by simp [ha_lt])]
      rw [List.idxOf_cons_ne _ (by omega), ih ht hk]
      simp

private lemma filter_mem_perm {n : ℕ} (is : List ℕ) (hnd : is.Nodup)
    (hpos : ∀ i ∈ is, 1 ≤ i ∧ i ≤ n) :
    List.Perm ((List.range' 1 n).filter (fun k => decide (k ∈ is))) is := by
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a ∈ is
  · have ha' : a ∈ List.range' 1 n := by
      obtain ⟨h1, h2⟩ := hpos a ha
      rw [List.mem_range']
      exact ⟨a - 1, by omega, by omega⟩
    have hnd_r : (List.range' 1 n).Nodup := List.nodup_range' 1
    rw [List.count_filter (by simp [ha]), List.count_eq_one_of_mem hnd_r ha',
      List.count_eq_one_of_mem hnd ha]
  · have h1 : List.count a ((List.range' 1 n).filter (fun k => decide (k ∈ is))) = 0 := by
      rw [List.count_eq_zero_of_not_mem]
      intro hc
      have h2 := (List.mem_filter.1 hc).2
      simp at h2
      exact ha h2
    rw [h1, List.count_eq_zero_of_not_mem ha]

private lemma length_filter_add (L : List ℕ) (is : List ℕ) :
    (L.filter (fun j => decide (j ∉ is))).length + (L.filter (fun j => decide (j ∈ is))).length
      = L.length := by
  have h := List.length_eq_length_filter_add (l := L) (fun j => decide (j ∈ is))
  rw [h]
  have h2 : (fun x => !decide (x ∈ is)) = fun j => decide (j ∉ is) := by
    funext j
    by_cases hj : j ∈ is <;> simp [hj]
  rw [h2]
  omega

private lemma filter_lt_range' {m n : ℕ} (hm : m ∈ List.range' 1 n) :
    (List.range' 1 n).filter (fun j => decide (j < m)) = List.range' 1 (m - 1) := by
  rw [List.mem_range'] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  rw [show 1 + 1 * i = 1 + i by ring]
  have hsplit : List.range' 1 n = List.range' 1 i ++ List.range' (1 + i) (n - i) := by
    have hEq := List.range'_append (s := 1) (m := i) (n := n - i) (step := 1)
    rw [show 1 + 1 * i = 1 + i by ring] at hEq
    have h2 : i + (n - i) = n := Nat.add_sub_cancel' (Nat.le_of_lt hi)
    rw [h2] at hEq
    exact hEq.symm
  rw [hsplit, List.filter_append]
  have h1 : (List.range' 1 i).filter (fun j => decide (j < 1 + i)) = List.range' 1 i := by
    rw [List.filter_eq_self]
    intro j hj
    simp only [decide_eq_true_eq]
    have := (List.mem_range'.1 hj)
    obtain ⟨t, ht, rfl⟩ := this
    omega
  have h2 : (List.range' (1 + i) (n - i)).filter (fun j => decide (j < 1 + i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj
    simp only [decide_eq_true_eq, not_lt]
    have := (List.mem_range'.1 hj)
    obtain ⟨t, ht, rfl⟩ := this
    omega
  rw [h1, h2, List.append_nil]
  congr 1
  omega

/-- Summing `1`/`0` indicators counts the entries satisfying the predicate. -/
private lemma sum_map_ite_one {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map (fun a => if p a then (1 : ℕ) else 0)).sum = (l.filter (fun a => decide (p a))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hp : p a
    · simp [hp, ih, Nat.add_comm]
    · simp [hp, ih]

private lemma sum_rho_is (k : ℕ) (is : List ℕ) (hk : k ∉ is) :
    (is.map fun i : ℕ => ρ (k : ℤ) (i : ℤ)).sum = (is.filter (fun i => decide (i < k))).length := by
  have hterm : ∀ i ∈ is, ρ (k : ℤ) (i : ℤ) = if i < k then 1 else 0 := by
    intro i hi
    unfold ρ
    by_cases h : i < k
    · have h' : ¬ (k : ℤ) < (i : ℤ) := by
        intro hc
        have : k < i := by exact_mod_cast hc
        omega
      rw [if_neg h', if_pos h]
    · have hne : i ≠ k := fun heq => hk (heq ▸ hi)
      have h' : (k : ℤ) < (i : ℤ) := by
        have : k < i := by omega
        exact_mod_cast this
      rw [if_pos h', if_neg h]
  have hmap : List.map (fun i : ℕ => ρ (k : ℤ) (i : ℤ)) is
      = List.map (fun i : ℕ => if i < k then 1 else 0) is := List.map_congr_left hterm
  rw [hmap]
  exact sum_map_ite_one _ _

private lemma filter_not_mem_length {n k : ℕ} (is : List ℕ) (hnd : is.Nodup)
    (hpos : ∀ i ∈ is, 1 ≤ i ∧ i ≤ n) (hk : k ∈ List.range' 1 n) :
    (((List.range' 1 n).filter (fun j => decide (j ∉ is))).filter (fun j => decide (j < k))).length
      = k - 1 - (is.filter (fun i => decide (i < k))).length := by
  rw [List.filter_comm]
  have hfl : List.filter (fun j => decide (j < k)) (List.range' 1 n) = List.range' 1 (k - 1) :=
    filter_lt_range' hk
  rw [hfl]
  have hl := length_filter_add (List.range' 1 (k - 1)) is
  rw [List.length_range'] at hl
  have hle : (List.filter (fun j => decide (j ∈ is)) (List.range' 1 (k - 1))).length
      = (is.filter (fun i => decide (i < k))).length := by
    have hp1 : List.Perm ((List.range' 1 n).filter (fun j => decide (j ∈ is))) is :=
      filter_mem_perm is hnd hpos
    have hp2 : List.Perm (((List.range' 1 n).filter (fun j => decide (j ∈ is))).filter
        (fun j => decide (j < k))) (is.filter (fun j => decide (j < k))) := hp1.filter _
    have heq : ((List.range' 1 n).filter (fun j => decide (j ∈ is))).filter (fun j => decide (j < k))
        = ((List.range' 1 n).filter (fun j => decide (j < k))).filter (fun j => decide (j ∈ is)) := by
      rw [List.filter_filter, List.filter_filter]
      apply List.filter_congr
      intro j _
      by_cases h1 : j ∈ is <;> by_cases h2 : j < k <;> simp [h1, h2, and_comm]
    rw [heq, hfl] at hp2
    exact hp2.length_eq
  omega

/-- 1.3 (Theorem, 缺项定位 / locating missing items): if `is` lists distinct positions
`≤ n` of `1, …, n` and `x` survives their deletion, its position in the shortened list
is `x - (ρ x i₁ + ⋯ + ρ x i_k)`. -/
theorem position_deleteAt (n : ℕ) (hn : 1 ≤ n) (is : List ℕ) (x : ℤ)
    (hpos : ∀ i ∈ is, 1 ≤ i ∧ i ≤ n) (hnd : is.Nodup)
    (hmem : x ∈ deleteAt (List.map (fun k : ℕ => (k : ℤ)) (List.range' 1 n)) is) :
    (position x (deleteAt (List.map (fun k : ℕ => (k : ℤ)) (List.range' 1 n)) is) : ℤ)
      = x - ((is.map fun i => ρ x (i : ℤ)).sum : ℤ) := by
  rw [deleteAt_eq] at hmem ⊢
  obtain ⟨k, hkfilt, rfl⟩ := List.mem_map.1 hmem
  rw [List.mem_filter] at hkfilt
  obtain ⟨hk_range, hk_notin'⟩ := hkfilt
  have hk_notin : k ∉ is := by simpa using hk_notin'
  clear hk_notin'
  rw [position]
  have hnodup : ((List.range' 1 n).filter (fun k => decide (k ∉ is))).Nodup := (List.nodup_range' 1).filter _
  have hkfilt' : k ∈ (List.range' 1 n).filter (fun k => decide (k ∉ is)) := by
    rw [List.mem_filter]
    exact ⟨hk_range, by simp [hk_notin]⟩
  have hidx : (List.map (fun k : ℕ => (k : ℤ)) ((List.range' 1 n).filter (fun k => decide (k ∉ is)))).idxOf (k : ℤ)
      = ((List.range' 1 n).filter (fun k => decide (k ∉ is))).idxOf k :=
    idxOf_map_of_injective (f := fun k : ℕ => (k : ℤ)) (by intro a b h; exact Nat.cast_injective h) hnodup hkfilt'
  have hidx2 : ((List.range' 1 n).filter (fun k => decide (k ∉ is))).idxOf k
      = (((List.range' 1 n).filter (fun k => decide (k ∉ is))).filter (fun j => decide (j < k))).length := by
    have hsorted : ((List.range' 1 n).filter (fun k => decide (k ∉ is))).Sorted (· < ·) :=
      (List.sorted_lt_range' 1 n (by norm_num)).filter _
    exact idxOf_eq_length_filter_lt hsorted hkfilt'
  have hflen : (((List.range' 1 n).filter (fun j => decide (j ∉ is))).filter (fun j => decide (j < k))).length
      = k - 1 - (List.filter (fun i => decide (i < k)) is).length :=
    filter_not_mem_length is hnd hpos hk_range
  have hsum : (is.map fun i : ℕ => ρ (k : ℤ) (i : ℤ)).sum
      = (is.filter (fun i => decide (i < k))).length := sum_rho_is k is hk_notin
  have hk1 : 1 ≤ k := by
    rw [List.mem_range'] at hk_range
    obtain ⟨t, ht, rfl⟩ := hk_range
    omega
  have hsum'' : (List.map (fun i : ℤ => ρ (↑k) i) (do let a ← is; pure (↑a : ℤ))).sum
      = (List.filter (fun i => decide (i < k)) is).length := by
    have hbind : (do let a ← is; pure (↑a : ℤ)) = List.map (fun a : ℕ => (↑a : ℤ)) is := by
      rw [List.bind_eq_flatMap]
      exact List.flatMap_pure_eq_map (fun a : ℕ => (↑a : ℤ)) is
    rw [hbind, List.map_map]
    exact hsum
  have hflen2 : (((List.range' 1 n).filter (fun j => decide (j ∉ is))).filter (fun j => decide (j < k))).length
      = k - 1 - (List.filter (fun i => decide (i < k)) is).length :=
    filter_not_mem_length is hnd hpos hk_range
  have hle2 : (List.filter (fun i => decide (i < k)) is).length ≤ k - 1 := by
    have hl := length_filter_add (List.range' 1 (k - 1)) is
    rw [List.length_range'] at hl
    have hle : (List.filter (fun j => decide (j ∈ is)) (List.range' 1 (k - 1))).length
        = (List.filter (fun i => decide (i < k)) is).length := by
      have hp1 : List.Perm ((List.range' 1 n).filter (fun j => decide (j ∈ is))) is :=
        filter_mem_perm is hnd hpos
      have hp2 : List.Perm (((List.range' 1 n).filter (fun j => decide (j ∈ is))).filter
          (fun j => decide (j < k))) (is.filter (fun j => decide (j < k))) := hp1.filter _
      have heq : ((List.range' 1 n).filter (fun j => decide (j ∈ is))).filter (fun j => decide (j < k))
          = ((List.range' 1 n).filter (fun j => decide (j < k))).filter (fun j => decide (j ∈ is)) := by
        rw [List.filter_filter, List.filter_filter]
        apply List.filter_congr
        intro j _
        by_cases h1 : j ∈ is <;> by_cases h2 : j < k <;> simp [h1, h2, and_comm]
      rw [heq, filter_lt_range' hk_range] at hp2
      exact hp2.length_eq
    rw [hle] at hl
    omega
  have hmain : (List.idxOf ((fun k : ℕ => (k : ℤ)) k) (List.map (fun k : ℕ => (k : ℤ)) (List.filter (fun k => decide (k ∉ is)) (List.range' 1 n))) + 1
        : ℤ) = (k : ℤ) - ((List.map (fun i : ℤ => ρ (↑k) i) (do let a ← is; pure (↑a : ℤ))).sum) := by
    rw [hidx, hidx2]
    have hsumN : ((List.map (fun i : ℤ => ρ (↑k) i) (do let a ← is; pure (↑a : ℤ))).sum : ℕ)
        = (List.filter (fun i => decide (i < k)) is).length := by
      rw [hsum'']
    rw [hsumN, hflen2]
    have hkpos : 1 ≤ k := hk1
    have hcast : ((k - 1 - (List.filter (fun i => decide (i < k)) is).length : ℕ) : ℤ)
        = (k : ℤ) - 1 - ((List.filter (fun i => decide (i < k)) is).length : ℤ) := by
      rw [Nat.cast_sub (by omega : (List.filter (fun i => decide (i < k)) is).length ≤ k - 1)]
      rw [Nat.cast_sub hkpos]
      push_cast
      ring
    rw [hcast]
    ring
  exact hmain

/-! ## Permutations -/

/-- 2.1 (Definition, 排列 / permutation): for distinct letters `a₁, …, aₙ`, any
ordered list of them is a permutation of `a₁, …, aₙ`. -/
def IsPermutation (a c : List ℤ) : Prop := c.Perm a

/-- The number of permutations of `n` distinct letters is `n · (n - 1) · ⋯ · 2 · 1`. -/
theorem length_permutations (a : List ℤ) (h : a.Nodup) :
    a.permutations.length = a.length.factorial := by
  exact List.length_permutations a

/-- 2.2 (Theorem): for a permutation `i₁, …, iₙ` of `1, …, n`,
`iₙ - (ρ iₙ i₁ + ⋯ + ρ iₙ i_{n-1}) = 1`, equivalently the sum of the `ρ`'s is `iₙ - 1`. -/
private lemma range'_eq_append {m n : ℕ} (hm : m ≤ n) :
    List.range' 1 n = List.range' 1 m ++ List.range' (1 + m) (n - m) := by
  conv_lhs => rw [show n = m + (n - m) from (Nat.add_sub_cancel' hm).symm]
  rw [← List.range'_append (s := 1) (m := m) (n := n - m) (step := 1)]
  rw [show 1 + 1 * m = 1 + m by ring]

private lemma sum_range'_indicator (n m : ℕ) (hm : m ≤ n) :
    ((List.range' 1 n).map (fun k => if k ≤ m then (1 : ℕ) else 0)).sum = m := by
  rw [sum_map_ite_one]
  rw [range'_eq_append hm, List.filter_append]
  have h1 : (List.range' 1 m).filter (fun k => decide (k ≤ m)) = List.range' 1 m := by
    rw [List.filter_eq_self]
    intro k hk
    simp only [decide_eq_true_eq]
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.1 hk
    omega
  have h2 : (List.range' (1 + m) (n - m)).filter (fun k => decide (k ≤ m)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    simp only [decide_eq_true_eq, not_le]
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.1 hk
    omega
  rw [h1, h2, List.append_nil, List.length_range']

private lemma sum_map_natCast (l : List ℕ) :
    (l.map (fun a : ℕ => (a : ℤ))).sum = ((l.sum : ℕ) : ℤ) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, ih]
    push_cast
    ring

private lemma rho_cast_eq_indicator {x k : ℕ} :
    (ρ (x : ℤ) (k : ℤ) : ℤ) = ((if k ≤ x then 1 else 0 : ℕ) : ℤ) := by
  unfold ρ
  by_cases h : x < k
  · have h' : (x : ℤ) < (k : ℤ) := by exact_mod_cast h
    rw [if_pos h', if_neg (by omega)]
  · have h' : ¬ (x : ℤ) < (k : ℤ) := by
      intro hc
      have : x < k := by exact_mod_cast hc
      omega
    rw [if_neg h', if_pos (by omega)]

theorem position_last_of_permutation (n : ℕ) (i : List ℤ)
    (h : IsPermutation (List.map (fun k : ℕ => (k : ℤ)) (List.range' 1 n)) i)
    (hne : i ≠ []) :
    ((List.dropLast i).map fun k => (ρ (List.getLast i hne) k : ℤ)).sum
      = List.getLast i hne - 1 := by
  set L := List.map (fun k : ℕ => (k : ℤ)) (List.range' 1 n) with hL
  set x := List.getLast i hne with hx
  have hp : i.Perm L := h
  have hxmem : x ∈ i := List.getLast_mem hne
  have hxL : x ∈ L := hp.subset hxmem
  have hndL : L.Nodup := by
    rw [hL]
    exact List.Nodup.map (fun a b hab => Nat.cast_injective hab) (List.nodup_range' 1)
  obtain ⟨k, hk, hkx⟩ := List.mem_map.1 hxL
  have hkrange := hk
  rw [List.mem_range'] at hkrange
  obtain ⟨t, ht, hkt⟩ := hkrange
  have hxeq : x = ((1 + t : ℕ) : ℤ) := by
    rw [← hkx, hkt]
    push_cast
    ring
  have htle : 1 + t ≤ n := by omega
  have hperm : (List.dropLast i).Perm (L.erase x) := by
    have h0 : i = List.dropLast i ++ [x] := (List.dropLast_append_getLast hne).symm
    have h1 : i.Perm (x :: List.dropLast i) := by
      conv_lhs => rw [h0]
      exact List.perm_append_singleton x (List.dropLast i)
    have h2 : i.Perm (x :: i.erase x) := List.perm_cons_erase hxmem
    have h3 : (i.erase x).Perm (List.dropLast i) := List.Perm.cons_inv (h2.symm.trans h1)
    exact h3.symm.trans (hp.erase x)
  have hsumL : (L.map (fun k => (ρ x k : ℤ))).sum = x := by
    have hmap : (L.map (fun k => (ρ x k : ℤ)))
        = (List.range' 1 n).map (fun k : ℕ => ((if k ≤ 1 + t then 1 else 0 : ℕ) : ℤ)) := by
      rw [hL, hxeq, List.map_map]
      apply List.map_congr_left
      intro k hk'
      exact rho_cast_eq_indicator
    have hmm : (List.range' 1 n).map (fun k : ℕ => ((if k ≤ 1 + t then 1 else 0 : ℕ) : ℤ))
        = List.map (fun a : ℕ => (a : ℤ)) (List.map (fun k : ℕ => if k ≤ 1 + t then 1 else 0)
            (List.range' 1 n)) := by
      rw [List.map_map]
      rfl
    rw [hmap, hmm, sum_map_natCast, sum_range'_indicator n (1 + t) htle]
    exact hxeq.symm
  have hsum_erase : ((L.erase x).map (fun k => (ρ x k : ℤ))).sum = x - 1 := by
    have hcons : L.Perm (x :: L.erase x) := List.perm_cons_erase hxL
    have hsum2 : (L.map (fun k => (ρ x k : ℤ))).sum
        = (ρ x x : ℤ) + ((L.erase x).map (fun k => (ρ x k : ℤ))).sum := by
      have h5 := (hcons.map (fun k => (ρ x k : ℤ))).sum_eq
      rw [List.map_cons, List.sum_cons] at h5
      exact h5
    have hρxx : (ρ x x : ℤ) = 1 := by
      unfold ρ
      rw [if_neg (lt_irrefl x)]
      norm_num
    rw [hρxx, hsumL] at hsum2
    omega
  exact ((hperm.map (fun k => (ρ x k : ℤ))).sum_eq).trans hsum_erase

/-! ## Integer powers of `-1` -/

/-- `(-1)` raised to an integer power. -/
def negOnePow (n : ℤ) : ℤ := ((Int.negOnePow n : ℤˣ) : ℤ)

/-- Powers of `-1` add: `(-1)^(i+j) = (-1)^i · (-1)^j`. -/
theorem negOnePow_add (i j : ℤ) : negOnePow (i + j) = negOnePow i * negOnePow j := by
  unfold negOnePow
  rw [Int.negOnePow_add]
  push_cast
  ring

/-- `(-1)^i = (-1)^(-i)`. -/
theorem negOnePow_neg (i : ℤ) : negOnePow (-i) = negOnePow i := by
  unfold negOnePow
  rw [Int.negOnePow_neg]

/-- `(-1)^(2j) = 1`. -/
theorem negOnePow_two_mul (j : ℤ) : negOnePow (2 * j) = 1 := by
  unfold negOnePow
  rw [Int.negOnePow_two_mul]
  norm_num

/-- `(-1)^m = 1` exactly for even `m`, and `(-1)^m = -1` exactly for odd `m`. -/
theorem negOnePow_eq_one_iff (m : ℤ) : negOnePow m = 1 ↔ Even m := by
  unfold negOnePow
  rw [← Int.negOnePow_eq_one_iff]
  constructor
  · intro h
    exact Units.ext (Int.cast_injective (by exact_mod_cast h))
  · intro h
    rw [h]
    norm_num

/-- Since `n(n-1)` is even, `(-1)^n = (-1)^(n²)`. -/
theorem negOnePow_eq_negOnePow_sq (n : ℤ) : negOnePow n = negOnePow (n * n) := by
  unfold negOnePow
  rw [Int.negOnePow_mul_self]

/-! ## Inversion number and sign -/

/-- The natural arrangement of distinct integers `a` is the increasing rearrangement `b`. -/
def NaturalArrangement (a b : List ℤ) : Prop := a.Perm b ∧ List.Pairwise (· < ·) b

/-- The natural arrangement of distinct integers exists and is unique. -/
theorem naturalArrangement_exists_unique (a : List ℤ) (h : a.Nodup) :
    ∃ b : List ℤ, NaturalArrangement a b ∧ ∀ b', NaturalArrangement a b' → b' = b := by
  have hsort : List.Sorted (· ≤ ·) (a.mergeSort (· ≤ ·)) := List.sorted_mergeSort' (· ≤ ·) a
  have hperm : a.Perm (a.mergeSort (· ≤ ·)) := (List.mergeSort_perm a _).symm
  have hnd : (a.mergeSort (· ≤ ·)).Nodup := (List.nodup_mergeSort).2 h
  have hpw : List.Pairwise (· < ·) (a.mergeSort (· ≤ ·)) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := hsort.rel_get_of_lt (show (⟨i, hi⟩ : Fin _) < ⟨j, hj⟩ from hij)
    rcases hle.eq_or_lt with heq | hlt
    · exfalso
      have hne := (hnd.get_inj_iff).1 heq
      exact (Nat.ne_of_lt hij) (congrArg Fin.val hne)
    · exact hlt
  refine ⟨a.mergeSort (· ≤ ·), ⟨hperm, hpw⟩, fun b' hb' => ?_⟩
  have hb'le : List.Sorted (· ≤ ·) b' := hb'.2.imp le_of_lt
  exact List.eq_of_perm_of_sorted (hb'.1.symm.trans hperm) hb'le hsort

/-- An inversion of the permutation `c` is a pair `i < j` with `cᵢ > cⱼ`. -/
def IsInversion (c : List ℤ) (i j : Fin c.length) : Prop := i < j ∧ c[j] < c[i]

/-- `(cᵢ, cⱼ)` with `i < j` is an inversion exactly when `ρ cᵢ cⱼ = 1`. -/
theorem isInversion_iff_ρ_eq_one (c : List ℤ) (h : c.Nodup) (i j : Fin c.length) (hij : i < j) :
    IsInversion c i j ↔ ρ c[i] c[j] = 1 := by
  unfold IsInversion ρ
  constructor
  · rintro ⟨-, hlt⟩
    have hnot : ¬ c[i] < c[j] := by omega
    rw [if_neg hnot]
  · intro hr
    refine ⟨hij, ?_⟩
    by_contra hcon
    have hle : c[i] ≤ c[j] := by omega
    have hne : c[i] ≠ c[j] := by
      intro heq
      have := (h.getElem_inj_iff (i := (i:ℕ)) (j := (j:ℕ))).1 heq
      omega
    have : c[i] < c[j] := lt_of_le_of_ne hle hne
    rw [if_pos this] at hr
    exact Nat.zero_ne_one hr

/-- The inversion number is the number of inversions, written with `ρ` as
`∑_{1 ≤ i < j ≤ n} ρ cᵢ cⱼ`. -/
theorem τ_eq_sum_ρ (c : List ℤ) (h : c.Nodup) :
    τ c = List.sum (List.map (fun p : Fin c.length × Fin c.length => ρ c[p.1] c[p.2])
      (List.filter (fun p : Fin c.length × Fin c.length => decide (p.1 < p.2))
        ((List.finRange c.length).product (List.finRange c.length)))) := by
  have hρ : ∀ p : Fin c.length × Fin c.length, p.1 < p.2 →
      ρ c[p.1] c[p.2] = if c[p.1]! > c[p.2]! then 1 else 0 := by
    intro p hlt
    have hg1 : c[p.1]! = c[p.1] := List.getElem!_of_getElem? (List.getElem?_eq_getElem p.1.isLt)
    have hg2 : c[p.2]! = c[p.2] := List.getElem!_of_getElem? (List.getElem?_eq_getElem p.2.isLt)
    have hne : c[p.1] ≠ c[p.2] := by
      intro heq
      have := (h.getElem_inj_iff (i := p.1.val) (j := p.2.val)).1 heq
      omega
    unfold ρ
    by_cases hc : c[p.2] < c[p.1]
    · rw [if_neg (by omega : ¬ c[p.1] < c[p.2]), hg1, hg2, if_pos hc]
    · rw [if_pos (by omega : c[p.1] < c[p.2]), hg1, hg2, if_neg hc]
  have hτ : τ c = ((List.finRange c.length).product (List.finRange c.length)
      |>.filter (fun p => decide (p.1 < p.2 && c[p.1]! > c[p.2]!))).length := rfl
  rw [hτ]
  have hmap : (List.filter (fun p : Fin c.length × Fin c.length => decide (p.1 < p.2))
        ((List.finRange c.length).product (List.finRange c.length))).map
        (fun p => ρ c[p.1] c[p.2])
      = (List.filter (fun p : Fin c.length × Fin c.length => decide (p.1 < p.2))
        ((List.finRange c.length).product (List.finRange c.length))).map
        (fun p => if c[p.1]! > c[p.2]! then (1 : ℕ) else 0) := by
    apply List.map_congr_left
    intro p hp
    rw [List.mem_filter] at hp
    exact hρ p (by simpa using hp.2)
  rw [hmap, sum_map_ite_one]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  generalize decide (p.1 < p.2) = A
  generalize decide (c[p.1]! > c[p.2]!) = B
  cases A <;> cases B <;> rfl

/-- `sgn z = 0` exactly at `z = 0`. -/
private lemma sgn_eq_zero_iff (z : ℤ) : sgn z = 0 ↔ z = 0 := by
  unfold sgn
  split_ifs with h1 h2
  · exact ⟨fun h => absurd h (by norm_num), fun h => absurd h (by omega)⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by norm_num), fun h => absurd h (by omega)⟩

/-- Bounds-checked access reads the same value as the `!` variant on a valid index. -/
private lemma getElem!_eq_getElem {l : List ℤ} {i : ℕ} (h : i < l.length) : l[i]! = l[i] :=
  List.getElem!_of_getElem? (List.getElem?_eq_getElem h)

/-- 4.1 (Definition, 符号记号 / sign notation): `sgn x = 1` for `x > 0`, `0` for
`x = 0`, `-1` for `x < 0`. -/
theorem sgn_sub_eq_neg_one_pow_ρ (u v : ℤ) (h : u ≠ v) :
    sgn (v - u) = (-1 : ℤ) ^ ρ u v := by
  unfold ρ sgn
  rcases lt_or_gt_of_ne h with huv | hvu
  · rw [if_pos huv, if_pos (by omega : 0 < v - u)]
    norm_num
  · rw [if_neg (by omega : ¬ u < v), if_neg (by omega : ¬ 0 < v - u), if_neg (by omega : ¬ v - u = 0)]
    norm_num

/-- 4.2 (Definition, 整数文字列的符号 / sign of an integer list):
`s c = ∏_{1 ≤ i < j ≤ n} sgn (cⱼ - cᵢ)`. -/
theorem s_eq_zero_iff (c : List ℤ) : s c = 0 ↔ ¬ c.Nodup := by
  unfold s
  rw [List.prod_eq_zero_iff, List.mem_map]
  constructor
  · rintro ⟨p, hp, hps⟩
    rw [List.mem_filter] at hp
    simp only [Bool.decide_eq_true, decide_eq_true_eq] at hp
    have hz : c[p.2.val] = c[p.1.val] := by
      have hps' := hps
      rw [show c[p.2]! = c[p.2.val]! from rfl, show c[p.1]! = c[p.1.val]! from rfl] at hps'
      rw [getElem!_eq_getElem (l := c) p.2.isLt, getElem!_eq_getElem (l := c) p.1.isLt] at hps'
      have := (sgn_eq_zero_iff _).1 hps'
      omega
    intro hnd
    have := (hnd.getElem_inj_iff (i := p.2.val) (j := p.1.val)).1 hz
    omega
  · intro hnd
    rw [List.nodup_iff_getElem?_ne_getElem?] at hnd
    push_neg at hnd
    obtain ⟨i, j, hij, hj, heq⟩ := hnd
    have hi : i < c.length := lt_trans hij hj
    refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, by simpa using hij⟩
      have : ((⟨i, hi⟩, ⟨j, hj⟩) : Fin c.length × Fin c.length)
          ∈ (List.finRange c.length) ×ˢ (List.finRange c.length) :=
        (@List.mem_product (Fin c.length) (Fin c.length) _ _ _ _).2
          ⟨List.mem_finRange _, List.mem_finRange _⟩
      simpa using this
    · have h1 : c[j]! = c[j] := getElem!_eq_getElem hj
      have h2 : c[i]! = c[i] := getElem!_eq_getElem hi
      have hc : c[i] = c[j] := by
        have hi' : c[i]? = some c[i] := List.getElem?_eq_getElem hi
        have hj' : c[j]? = some c[j] := List.getElem?_eq_getElem hj
        rw [hi', hj'] at heq
        exact Option.some.inj heq
      show sgn (c[j]! - c[i]!) = 0
      rw [h1, h2, hc]
      have h0 : sgn (0 : ℤ) = 0 := by unfold sgn; norm_num
      have hzz : c[j] - c[j] = 0 := by ring
      rw [hzz]
      exact h0
/-- A product of powers of `-1` is `-1` raised to the sum of the exponents. -/
private lemma prod_map_pow_neg_one {α : Type} (l : List α) (f : α → ℕ) :
    (l.map (fun a => (-1 : ℤ) ^ f a)).prod = (-1 : ℤ) ^ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add]

/-- Rewriting `τ` as the sum of the `1`/`0` indicators of the inversions. -/
private lemma tau_eq (c : List ℤ) :
    τ c = (((List.finRange c.length).product (List.finRange c.length)).map
        (fun p => if p.1 < p.2 ∧ c[p.1]! > c[p.2]! then (1 : ℕ) else 0)).sum := by
  rw [show τ c = ((List.finRange c.length).product (List.finRange c.length)
      |>.filter (fun p => decide (p.1 < p.2 && c[p.1]! > c[p.2]!))).length from rfl]
  rw [← sum_map_ite_one]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases h1 : p.1 < p.2 <;> by_cases h2 : c[p.1]! > c[p.2]! <;> simp [h1, h2]

/-- For `i < j`, `ρ cᵢ cⱼ` is the indicator of the inversion `cᵢ > cⱼ`. -/
private lemma rho_eq_indicator (c : List ℤ) (h : c.Nodup) (p : Fin c.length × Fin c.length)
    (hp : p.1 < p.2) : ρ c[p.1] c[p.2] = if c[p.1]! > c[p.2]! then 1 else 0 := by
  have hg1 : c[p.1]! = c[p.1] := List.getElem!_of_getElem? (List.getElem?_eq_getElem p.1.isLt)
  have hg2 : c[p.2]! = c[p.2] := List.getElem!_of_getElem? (List.getElem?_eq_getElem p.2.isLt)
  have hne : c[p.1] ≠ c[p.2] := by
    intro heq
    have := (h.getElem_inj_iff (i := p.1.val) (j := p.2.val)).1 heq
    omega
  unfold ρ
  by_cases hc : c[p.2] < c[p.1]
  · rw [if_neg (by omega : ¬ c[p.1] < c[p.2]), hg1, hg2, if_pos hc]
  · rw [if_pos (by omega : c[p.1] < c[p.2]), hg1, hg2, if_neg hc]

/-- 4.3 (Theorem): for `c` a permutation of distinct integers, `s c = (-1)^(τ c)`,
where `τ` is the inversion number. -/
theorem s_eq_neg_one_pow_τ (c : List ℤ) (h : c.Nodup) : s c = (-1 : ℤ) ^ τ c := by
  set L : List (Fin c.length × Fin c.length) :=
    (List.finRange c.length).product (List.finRange c.length) with hLdef
  have hs : s c = (L.map (fun a => if a.1 < a.2 then sgn (c[a.2]! - c[a.1]!) else (1 : ℤ))).prod := by
    unfold s
    rw [hLdef, List.prod_map_ite]
    simp
  rw [hs]
  have hstep2 : (L.map (fun a => if a.1 < a.2 then sgn (c[a.2]! - c[a.1]!) else (1 : ℤ))).prod
      = (L.map (fun a => (-1 : ℤ) ^ (if a.1 < a.2 ∧ c[a.1]! > c[a.2]! then 1 else 0))).prod := by
    congr 1
    apply List.map_congr_left
    intro p _
    by_cases hp : p.1 < p.2
    · rw [if_pos hp]
      have hne : c[p.1] ≠ c[p.2] := by
        intro heq
        have := (h.getElem_inj_iff (i := p.1.val) (j := p.2.val)).1 heq
        omega
      have hg1 : c[p.1]! = c[p.1] := List.getElem!_of_getElem? (List.getElem?_eq_getElem p.1.isLt)
      have hg2 : c[p.2]! = c[p.2] := List.getElem!_of_getElem? (List.getElem?_eq_getElem p.2.isLt)
      have hdiff : c[p.2]! - c[p.1]! = c[p.2] - c[p.1] := by rw [hg1, hg2]
      rw [hdiff, sgn_sub_eq_neg_one_pow_ρ _ _ hne]
      rw [rho_eq_indicator c h p hp]
      by_cases hi : c[p.1]! > c[p.2]!
      · rw [if_pos hi, if_pos ⟨hp, hi⟩]
      · rw [if_neg hi, if_neg (by tauto)]
    · rw [if_neg hp, if_neg (by tauto : ¬ (p.1 < p.2 ∧ _))]
      simp
  rw [hstep2, prod_map_pow_neg_one, tau_eq]

end Det
