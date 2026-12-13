import DetLean.Afterstories.«064_Miscellaneous»
import Mathlib

open Matrix

namespace Test

variable (R : Type) [CommRing R] (D : Derivation ℤ R R)

example (a b : R) : D (a * b) = D a * b + a * D b := by
  rw [D.leibniz]
  simp [smul_eq_mul]
  ring

example : ((Polynomial.derivative' (R := ℤ)) (Polynomial.X ^ 2)) = 2 * Polynomial.X := by
  simp

example (M : Matrix (Fin 2) (Fin 2) R) : M.map (⇑D) = fun i j => D (M i j) := rfl

example (A : Matrix (Fin 2) (Fin 2) R) : (Aᵀ = -A) → A 0 1 + A 1 0 = 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simpa using this

end Test
