import Mathlib.Tactic

/-!
# Notation from the book's prerequisites

`ρ`, inversion count `τ`, the sign `sgn` of an integer and the sign `s` of a list of
integers, as used in the book's prerequisites chapter.
-/

namespace Det

/-- The book's `ρ` notation: `ρ i j = 0` if `i < j`, and `1` otherwise. -/
def ρ (i j : ℤ) : ℕ := if i < j then 0 else 1

/-- Reversal count of a list of integers: the number of pairs `i < j` with `cᵢ > cⱼ`. -/
def τ (c : List ℤ) : ℕ :=
  ((List.finRange c.length).product (List.finRange c.length))
    |>.filter (fun p => decide (p.1 < p.2 && c[p.1]! > c[p.2]!))
    |>.length

/-- The sign of an integer. -/
def sgn (x : ℤ) : ℤ := if x > 0 then 1 else if x = 0 then 0 else -1

/-- The sign of a list of integers. -/
def s (c : List ℤ) : ℤ :=
  ((List.finRange c.length).product (List.finRange c.length))
    |>.filter (fun p => decide (p.1 < p.2))
    |>.map (fun p => sgn (c[p.2]! - c[p.1]!))
    |>.prod

end Det
