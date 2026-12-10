import Mathlib
example {m : ℕ} (y : Fin m) (h : y ≠ 0) : ((y.pred h : Fin (m-1)) : ℕ) = (y : ℕ) - 1 := by
  simp only [Fin.coe_pred]
