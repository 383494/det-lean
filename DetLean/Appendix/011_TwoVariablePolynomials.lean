import Mathlib

/-!
# Two-variable polynomials of degree two

Complex numbers, quadratic polynomials in one variable, determinants of
`3 × 3` matrices, discriminants of two-variable quadratic forms, and
systems of two quadratic equations.
-/

namespace Det

noncomputable section

/-! ## Complex numbers -/

/-- 1. Theorem: no rational number has square equal to `2`. -/
theorem no_rat_sq_eq_two (x : ℚ) : x ^ 2 ≠ 2 := by
  intro hx
  have hxr : (x : ℝ) ^ 2 = 2 := by exact_mod_cast hx
  have hsq : |(x : ℝ)| = Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs, hxr]
  have hq : ∃ q : ℚ, (q : ℝ) = Real.sqrt 2 := by
    rcases le_or_lt 0 (x : ℝ) with h | h
    · exact ⟨x, by rwa [abs_of_nonneg h] at hsq⟩
    · exact ⟨-x, by have h2 := hsq; rw [abs_of_neg h] at h2; rw [Rat.cast_neg]; linarith⟩
  exact irrational_sqrt_two hq

/-- 2. Definition: a complex number is an expression `a + i b` with `a`, `b` real,
with equality iff real and imaginary parts both agree, shorthand notations, and
componentwise formulas for addition and multiplication. -/
def cplxExt (a b : ℝ) : ℂ := ⟨a, b⟩

theorem cplxExt_eq_iff {a b c d : ℝ} :
    cplxExt a b = cplxExt c d ↔ a = c ∧ b = d := by
  simp [cplxExt, Complex.ext_iff]

theorem cplxExt_add {a b c d : ℝ} :
    cplxExt a b + cplxExt c d = cplxExt (a + c) (b + d) := by
  refine Complex.ext ?_ ?_ <;> simp [cplxExt]

theorem cplxExt_mul {a b c d : ℝ} :
    cplxExt a b * cplxExt c d = cplxExt (a * c - b * d) (a * d + b * c) := by
  refine Complex.ext ?_ ?_ <;> simp [cplxExt]

/-- 3. Example: `(2 + 5i) + (3 + 7i) = 5 + 12i` and `(2 + 5i)(3 + 7i) = -29 + 29i`. -/
example :
    cplxExt 2 5 + cplxExt 3 7 = cplxExt 5 12 ∧
      cplxExt 2 5 * cplxExt 3 7 = cplxExt (-29) 29 := by
  constructor
  · rw [cplxExt_add]; norm_num
  · rw [cplxExt_mul]; norm_num

/-- 4. Example: for real `a`, `c`, `a + i·0 = c + i·0 ↔ a = c`,
`(a + i·0) + (c + i·0) = (a + c) + i·0`, and `(a + i·0)(c + i·0) = a·c + i·0`. -/
example (a c : ℝ) :
    (cplxExt a 0 = cplxExt c 0 ↔ a = c) ∧
      cplxExt a 0 + cplxExt c 0 = cplxExt (a + c) 0 ∧
      cplxExt a 0 * cplxExt c 0 = cplxExt (a * c) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cplxExt_eq_iff]
  · rw [cplxExt_add]; norm_num
  · rw [cplxExt_mul]; norm_num

/-- 5. Example: `i · i = (0 + i)(0 + i) = -1`. -/
example : cplxExt 0 1 * cplxExt 0 1 = cplxExt (-1) 0 := by
  rw [cplxExt_mul]; norm_num

/-- 6. Theorem: complex addition and multiplication satisfy closure,
associativity, commutativity, the identities `0` and `1`, additive inverses,
multiplicative inverses of nonzero numbers, and distributivity. -/
theorem complex_field_properties (x y z : ℂ) :
    (x + y) + z = x + (y + z) ∧
    x + y = y + x ∧
    0 + x = x ∧ x + 0 = x ∧
    (-x) + x = 0 ∧ x + (-x) = 0 ∧
    (x * y) * z = x * (y * z) ∧
    x * y = y * x ∧
    1 * x = x ∧ x * 1 = x ∧
    (x ≠ 0 → x⁻¹ * x = 1 ∧ x * x⁻¹ = 1) ∧
    x * (y + z) = x * y + x * z ∧
    (x + y) * z = x * z + y * z := by
  refine ⟨by ring, by ring, zero_add x, add_zero x, neg_add_cancel x, add_neg_cancel x,
    mul_assoc x y z, mul_comm x y, one_mul x, mul_one x, ?_, mul_add x y z, add_mul x y z⟩
  intro hx
  exact ⟨inv_mul_cancel₀ hx, mul_inv_cancel₀ hx⟩

/-- 7. Definition: the opposite `-y = -c + i(-d)` and, for `y ≠ 0`, the reciprocal
`rec(y) = c/(c²+d²) + i(-d/(c²+d²))` of `y = c + i d`. -/
def opp (y : ℂ) : ℂ := -y

def rec (y : ℂ) : ℂ := y⁻¹

theorem opp_apply {c d : ℝ} : opp (cplxExt c d) = cplxExt (-c) (-d) := by
  refine Complex.ext ?_ ?_ <;> simp [opp, cplxExt]

theorem rec_apply {c d : ℝ} (h : cplxExt c d ≠ 0) :
    rec (cplxExt c d) =
      cplxExt (c / (c ^ 2 + d ^ 2)) (-d / (c ^ 2 + d ^ 2)) := by
  have _ := h
  refine Complex.ext ?_ ?_ <;>
    simp [rec, cplxExt, Complex.inv_re, Complex.inv_im, Complex.normSq_apply] <;> ring_nf

/-- 8. Definition: the difference `x - y = x + (-y)` and, for `y ≠ 0`, the
quotient `x / y = x · rec(y)`. -/
def diff (x y : ℂ) : ℂ := x + opp y

def quot (x y : ℂ) : ℂ := x * rec y

/-- 9. Example: `(2 + 5i) - (3 + 7i) = -1 - 2i` and
`(2 + 5i)/(3 + 7i) = 41/58 + i/58`. -/
example :
    diff (cplxExt 2 5) (cplxExt 3 7) = cplxExt (-1) (-2) ∧
      quot (cplxExt 2 5) (cplxExt 3 7) = cplxExt (41 / 58) (1 / 58) := by
  constructor
  · rw [diff, opp_apply, cplxExt_add]; norm_num
  · rw [quot, rec_apply (by
        intro hh
        have h' := cplxExt_eq_iff.mp (show cplxExt 3 7 = cplxExt 0 0 from hh)
        norm_num at h'), cplxExt_mul]
    norm_num

/-- 10. Definition: the `m`-th power `x^m = 1` for `m = 0` and `x^{m-1} x` for `m ≥ 1`. -/
def cpow (x : ℂ) (m : ℕ) : ℂ := x ^ m

theorem cpow_zero (x : ℂ) : cpow x 0 = 1 := by
  simp [cpow]

theorem cpow_succ (x : ℂ) (m : ℕ) : cpow x (m + 1) = cpow x m * x := by
  simp [cpow, pow_succ]

/-- 11. Definition: for `x ≠ 0` and an integer `m`, `x^m` is the usual power when
`m ≥ 0`, and `x^m = (rec x)^(-m)` when `m < 0`. -/
def cpowInt (x : ℂ) (m : ℤ) : ℂ := x ^ m

theorem cpowInt_of_nonneg {x : ℂ} {m : ℤ} (h : 0 ≤ m) :
    cpowInt x m = cpow x m.toNat := by
  simp only [cpowInt, cpow]
  rw [← Int.toNat_of_nonneg h, zpow_natCast, Int.toNat_natCast]

theorem cpowInt_of_neg {x : ℂ} {m : ℤ} (h : m < 0) :
    cpowInt x m = cpow (rec x) (-m).toNat := by
  simp only [cpowInt, cpow, rec]
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -m), inv_zpow, zpow_neg]
  simp

/-- 12. Theorem: cancellation laws for complex addition and multiplication. -/
theorem complex_cancel (x y z : ℂ) :
    (x + y = x + z → y = z) ∧
    (y + x = z + x → y = z) ∧
    (x ≠ 0 → x * y = x * z → y = z) ∧
    (x ≠ 0 → y * x = z * x → y = z) := by
  exact ⟨add_left_cancel, add_right_cancel, fun hx => mul_left_cancel₀ hx,
    fun hx => mul_right_cancel₀ hx⟩

/-- 13. Theorem: `0x = 0 = x0` for every complex `x`. -/
theorem complex_zero_mul (x : ℂ) : 0 * x = 0 ∧ x * 0 = 0 := by
  exact ⟨zero_mul x, mul_zero x⟩

/-- 14. Theorem: `(-x)(-y) = xy` for complex `x`, `y`. -/
theorem complex_neg_mul_neg (x y : ℂ) : (-x) * (-y) = x * y := by
  rw [neg_mul_neg]

/-- 15. Theorem: no order relation on the complex numbers can be compatible
with their multiplication. -/
theorem no_compatible_order :
    ¬ ∃ (lt : ℂ → ℂ → Prop),
      IsStrictOrder ℂ lt ∧ IsTrichotomous ℂ lt ∧
      (∀ a b c : ℂ, lt a b → lt (a + c) (b + c)) ∧
      (∀ a b : ℂ, lt 0 a → lt 0 b → lt 0 (a * b)) := by
  rintro ⟨lt, ho, htri, hadd, hmul⟩
  have htrans := ho.trans
  have hirr := ho.irrefl
  have key : ∀ a b : ℂ, a ≠ b → (lt a b ∨ lt b a) := by
    intro a b hne
    have := htri.trichotomous a b
    tauto
  have hPadd : ∀ a b : ℂ, lt 0 a → lt 0 b → lt 0 (a + b) := by
    intro a b ha hb
    have h1 : lt b (a + b) := by
      have := hadd 0 a b ha
      simpa using this
    exact htrans 0 b (a + b) hb h1
  have hnotm1 : ¬ lt 0 (-1) := by
    intro hm1
    have h1 : lt 0 1 := by
      have := hmul (-1) (-1) hm1 hm1
      simpa using this
    exact hirr 0 (by simpa using hPadd 1 (-1) h1 hm1)
  rcases key 0 Complex.I (fun h => Complex.I_ne_zero h.symm) with h | h
  · have := hmul Complex.I Complex.I h h
    rw [Complex.I_mul_I] at this
    exact hnotm1 this
  · have hI : lt 0 (-Complex.I) := by
      have := hadd Complex.I 0 (-Complex.I) h
      simpa using this
    have := hmul (-Complex.I) (-Complex.I) hI hI
    rw [neg_mul_neg, Complex.I_mul_I] at this
    exact hnotm1 this

/-- 16. Theorem: every complex number has a complex square root. -/
theorem complex_exists_sq_root (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  exact IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)

/-- 17. Example: square roots of `5 + 12i` are `±(3 + 2i)`. -/
example :
    (∃ a b : ℝ,
      cplxExt a b ^ 2 = cplxExt 5 12 ∧
        a ^ 2 - b ^ 2 = 5 ∧ 2 * a * b = 12 ∧
        (a ^ 2 + b ^ 2) ^ 2 = 13 ^ 2) ∧
      cplxExt 3 2 ^ 2 = cplxExt 5 12 ∧
      cplxExt (-3) (-2) ^ 2 = cplxExt 5 12 := by
  have h1 : cplxExt 3 2 ^ 2 = cplxExt 5 12 := by rw [pow_two, cplxExt_mul]; norm_num
  have h2 : cplxExt (-3) (-2) ^ 2 = cplxExt 5 12 := by rw [pow_two, cplxExt_mul]; norm_num
  exact ⟨⟨3, 2, h1, by norm_num, by norm_num, by norm_num⟩, h1, h2⟩

/-- Exhaustiveness for the `5 + 12i` example: every root `w = a + i b` (`a, b` real)
of `w^2 = 5 + 12i` has `(a, b) = (3, 2)` or `(a, b) = (-3, -2)`. -/
theorem sqrt_five_add_twelve_i_roots_exhaustive (a b : ℝ)
    (h : cplxExt a b ^ 2 = cplxExt 5 12) :
    (a = 3 ∧ b = 2) ∨ (a = -3 ∧ b = -2) := by
  rw [pow_two, cplxExt_mul] at h
  obtain ⟨hre, him⟩ := cplxExt_eq_iff.mp h
  have h1 : a ^ 2 - b ^ 2 = 5 := by nlinarith [hre]
  have h2 : a * b = 6 := by linarith [him]
  have hsq : (a ^ 2 + b ^ 2) ^ 2 = 13 ^ 2 := by
    calc (a ^ 2 + b ^ 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 + 4 * (a * b) ^ 2 := by ring
      _ = 5 ^ 2 + 4 * 6 ^ 2 := by rw [h1, h2]
      _ = 13 ^ 2 := by norm_num
  have hs : a ^ 2 + b ^ 2 = 13 := by
    have hnn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    nlinarith [hsq, hnn]
  have ha2 : a ^ 2 = 9 := by linarith [h1, hs]
  have hb2 : b ^ 2 = 4 := by linarith [h1, hs]
  have ha : a = 3 ∨ a = -3 := by
    have hfac : (a - 3) * (a + 3) = 0 := by nlinarith [ha2]
    rcases mul_eq_zero.mp hfac with h' | h'
    · left; linarith
    · right; linarith
  have hb : b = 2 ∨ b = -2 := by
    have hfac : (b - 2) * (b + 2) = 0 := by nlinarith [hb2]
    rcases mul_eq_zero.mp hfac with h' | h'
    · left; linarith
    · right; linarith
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · norm_num at h2
  · norm_num at h2
  · right; exact ⟨rfl, rfl⟩

/-- 18. Theorem: a quadratic equation with nonzero leading coefficient has a
complex solution. -/
theorem complex_quadratic_root (a0 a1 a2 : ℂ) (h : a0 ≠ 0) :
    ∃ z : ℂ, a0 * z ^ 2 + a1 * z + a2 = 0 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (a1 ^ 2 - 4 * a0 * a2) (n := 2) (by norm_num)
  have hw' : w * w = a1 ^ 2 - 4 * a0 * a2 := by rw [← sq]; exact hw
  obtain ⟨z, hz⟩ := exists_quadratic_eq_zero (a := a0) (b := a1) (c := a2) h
    ⟨w, by rw [discrim]; exact hw'.symm⟩
  exact ⟨z, by rw [← hz]; ring⟩

open Polynomial in
private theorem factors_degree (n : ℕ) (a : ℕ → ℂ) (h : a 0 ≠ 0) :
    (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ (n - i)).natDegree = n := by
  have hcoeff : (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ (n - i)).coeff n = a 0 := by
    rw [Polynomial.finset_sum_coeff]
    rw [Finset.sum_eq_single (0 : ℕ)]
    · rw [coeff_C_mul, coeff_X_pow]; simp
    · intro i hi hne
      rw [coeff_C_mul, coeff_X_pow]
      have hi' : i < n + 1 := Finset.mem_range.mp hi
      have hni : n - i ≠ n := by omega
      have hni' : n ≠ n - i := Ne.symm hni
      rw [if_neg hni', mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega : 0 < n + 1)) h0
  have hle : (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ (n - i)).natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
    exact le_trans (natDegree_C_mul_X_pow_le _ _) (by
      have hi' : i < n + 1 := Finset.mem_range.mp hi
      omega)
  have hge : n ≤ (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ (n - i)).natDegree :=
    le_natDegree_of_ne_zero (by rw [hcoeff]; exact h)
  omega

open Polynomial in
private theorem factors_helper (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℂ) (_h : a 0 ≠ 0)
    (p : ℂ[X]) (hp : p = ∑ i ∈ Finset.range (n + 1), C (a i) * X ^ (n - i))
    (hpd : p.natDegree = n) :
    ∃ x : Fin n → ℂ,
      ∀ z : ℂ, (∑ i ∈ Finset.range (n + 1), a i * z ^ (n - i)) =
        a 0 * ∏ i : Fin n, (z - x i) := by
  classical
  have hp0 : p ≠ 0 := by
    intro h0
    have h2 : p.natDegree = 0 := by rw [h0, natDegree_zero]
    rw [h2] at hpd
    exact absurd hpd.symm (by omega)
  have hsplit : p.Splits (RingHom.id ℂ) := IsAlgClosed.splits p
  have hcard : Multiset.card p.roots = n := by
    rw [← hpd]
    simpa using (Polynomial.natDegree_eq_card_roots hsplit).symm
  have hrootsl : p.roots.toList.length = n := by
    rw [← hcard, Multiset.length_toList]
  let x : Fin n → ℂ := fun i => p.roots.toList.get (i.cast hrootsl.symm)
  refine ⟨x, ?_⟩
  have hlc : p.leadingCoeff = a 0 := by
    have hcoeff : p.coeff n = a 0 := by
      rw [hp, Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single (0 : ℕ)]
      · rw [coeff_C_mul, coeff_X_pow]; simp
      · intro i hi hne
        rw [coeff_C_mul, coeff_X_pow]
        have hi' : i < n + 1 := Finset.mem_range.mp hi
        have hni : n - i ≠ n := by omega
        have hni' : n ≠ n - i := Ne.symm hni
        rw [if_neg hni', mul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr (by omega : 0 < n + 1)) h0
    rw [leadingCoeff, hpd, hcoeff]
  have hprod : p = C (a 0) * (p.roots.map fun a => X - C a).prod := by
    nth_rw 1 [eq_prod_roots_of_splits_id hsplit]
    rw [hlc]
  have heval : ∀ z, p.eval z = ∑ i ∈ Finset.range (n + 1), a i * z ^ (n - i) := by
    intro z
    rw [hp]
    simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
  intro z
  have hxlist : (p.roots.map fun a => z - a) = (List.ofFn x).map (fun a => z - a) := by
    have hcoe : (p.roots.toList : Multiset ℂ) = p.roots := Multiset.coe_toList _
    have : p.roots = (List.ofFn x : Multiset ℂ) := by
      conv_lhs => rw [← hcoe]
      congr 1
      apply List.ext_get
      · simp [hrootsl]
      · intro i h1 h2
        simp only [List.get_ofFn, x, Fin.cast_mk]
    rw [this, Multiset.map_coe]
  have hprod2 : (p.roots.map fun a => X - C a).prod.eval z =
      ∏ i : Fin n, (z - x i) := by
    rw [eval_multiset_prod, Multiset.map_map]
    have hcomp : ((eval z) ∘ fun a => X - C a) = (fun a => z - a) := by
      funext a; simp
    rw [hcomp, hxlist, Multiset.prod_coe]
    have : (List.map (fun a => z - a) (List.ofFn x)) = List.ofFn (fun i => z - x i) := by ext i; simp
    rw [this, List.prod_ofFn]
  rw [← heval z, hprod, eval_mul, eval_C, hprod2]

/-- 19. Theorem: a polynomial of degree `n` (`1 ≤ n ≤ 2`) with complex coefficients
factors into linear factors over `ℂ`. -/
theorem complex_factors_of_degree_le_two (n : ℕ) (hn : 1 ≤ n) (_hn2 : n ≤ 2)
    (a : ℕ → ℂ) (h : a 0 ≠ 0) :
    ∃ x : Fin n → ℂ,
      ∀ z : ℂ, (∑ i ∈ Finset.range (n + 1), a i * z ^ (n - i)) =
        a 0 * ∏ i : Fin n, (z - x i) := by
  exact factors_helper n hn a h _ rfl (factors_degree n a h)

/-! ## Preliminaries -/

/-- 20. Definition: the determinant of a `3 × 3` matrix `(aᵢⱼ)`. -/
def det3 (a : Fin 3 → Fin 3 → ℂ) : ℂ :=
  a 0 0 * a 1 1 * a 2 2 + a 0 1 * a 1 2 * a 2 0 + a 0 2 * a 1 0 * a 2 1 -
  a 0 0 * a 1 2 * a 2 1 - a 0 1 * a 1 0 * a 2 2 - a 0 2 * a 1 1 * a 2 0

/-- 21. Example: the circulant determinant equals `a³ + b³ + c³ - 3abc`. -/
example (a b c : ℂ) :
    det3 (fun i j => !![a, b, c; c, a, b; b, c, a] i j) =
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c := by
  simp [det3]
  ring

/-- 22. Theorem: `ax² + 2bx = ((ax+b)² - b²)/a` for `a ≠ 0`, in particular
`x² + 2bx = (x+b)² - b²`. -/
theorem complete_square (a b x : ℂ) (h : a ≠ 0) :
    a * x ^ 2 + 2 * b * x = ((a * x + b) ^ 2 - b ^ 2) / a := by
  field_simp
  ring

/-- 23. Theorem: `a³ ± b³ = (a ± b)(a² ∓ ab + b²)`. -/
theorem cube_plus_minus (a b : ℂ) :
    a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) ∧
    a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by
  constructor <;> ring

/-- 24. Theorem: for `ω = (-1 + i√3)/2`, `ω² + ω = -1` and `ω³ = 1`. -/
theorem omega_sq_add_omega :
    let ω : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
    ω ^ 2 + ω = -1 ∧ ω ^ 3 = 1 := by
  intro ω
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
  constructor
  · simp only [ω]; field_simp; ring_nf; rw [h3, hI]; ring
  · simp only [ω]; field_simp; ring_nf
    rw [show (Real.sqrt 3 : ℂ) ^ 3 = 3 * Real.sqrt 3 by rw [pow_succ, h3], h3, hI, hI3]; ring

/-- 25. Theorem: `a³ ± 3a²b + 3ab² ± b³ = (a ± b)³`. -/
theorem cube_binomial (a b : ℂ) :
    a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 = (a + b) ^ 3 ∧
    a ^ 3 - 3 * a ^ 2 * b + 3 * a * b ^ 2 - b ^ 3 = (a - b) ^ 3 := by
  constructor <;> ring

/-- 26. Theorem: `a³ + b³ + c³ - 3abc = (a+b+c)(a²+b²+c²-ab-bc-ca)
= (a+b+c)(a+ωb+ω²c)(a+ω²b+ωc)`. -/
theorem cube_sum_three (a b c : ℂ) :
    let ω : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
    a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
        (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) ∧
    a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
        (a + b + c) * (a + ω * b + ω ^ 2 * c) * (a + ω ^ 2 * b + ω * c) := by
  intro ω
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hω : ω ^ 2 + ω + 1 = 0 := by
    simp only [ω]; field_simp; ring_nf; rw [h3, hI]; ring
  have hprod : (a + ω * b + ω ^ 2 * c) * (a + ω ^ 2 * b + ω * c) =
      a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a := by
    linear_combination
      (a * b + a * c + b ^ 2 * ω - b ^ 2 + b * c * ω ^ 2 - b * c * ω + b * c + c ^ 2 * ω - c ^ 2) * hω
  constructor
  · ring
  · calc a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c
        = (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := by ring
      _ = (a + b + c) * ((a + ω * b + ω ^ 2 * c) * (a + ω ^ 2 * b + ω * c)) := by rw [hprod]
      _ = (a + b + c) * (a + ω * b + ω ^ 2 * c) * (a + ω ^ 2 * b + ω * c) := by ring

/-- 27. Theorem: `x³ - 3bcx - (b³ + c³) = (x-(b+c))(x-(ωb+ω²c))(x-(ω²b+ωc))`. -/
theorem cubic_depressed_factor (x b c : ℂ) :
    let ω : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
    x ^ 3 - 3 * b * c * x - (b ^ 3 + c ^ 3) =
      (x - (b + c)) * (x - (ω * b + ω ^ 2 * c)) * (x - (ω ^ 2 * b + ω * c)) := by
  intro ω
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hω : ω ^ 2 + ω + 1 = 0 := by
    simp only [ω]; field_simp; ring_nf; rw [h3, hI]; ring
  have hprod : (x - (ω * b + ω ^ 2 * c)) * (x - (ω ^ 2 * b + ω * c)) =
      x ^ 2 + x * (b + c) + b ^ 2 + c ^ 2 - b * c := by
    linear_combination
      (b ^ 2 * ω - b ^ 2 + b * c * ω ^ 2 - b * c * ω + b * c - b * x + c ^ 2 * ω - c ^ 2 - c * x) * hω
  calc x ^ 3 - 3 * b * c * x - (b ^ 3 + c ^ 3)
      = (x - (b + c)) * (x ^ 2 + x * (b + c) + b ^ 2 + c ^ 2 - b * c) := by ring
    _ = (x - (b + c)) * ((x - (ω * b + ω ^ 2 * c)) * (x - (ω ^ 2 * b + ω * c))) := by rw [hprod]
    _ = (x - (b + c)) * (x - (ω * b + ω ^ 2 * c)) * (x - (ω ^ 2 * b + ω * c)) := by ring

/-- 28. Theorem: every complex number has a complex cube root. -/
theorem complex_exists_cube_root (z : ℂ) : ∃ w : ℂ, w ^ 3 = z := by
  exact IsAlgClosed.exists_pow_nat_eq z (n := 3) (by norm_num)

/-- 29. Theorem: a polynomial of degree `n ≤ 3` with complex coefficients
factors into linear factors. -/
theorem complex_factors_of_degree_le_three (n : ℕ) (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (a : ℕ → ℂ) (h : a 0 ≠ 0) :
    ∃ x : Fin n → ℂ,
      ∀ z : ℂ, (∑ i ∈ Finset.range (n + 1), a i * z ^ (n - i)) =
        a 0 * ∏ i : Fin n, (z - x i) := by
  exact factors_helper n hn a h _ rfl (factors_degree n a h)

/-! ## Two-variable quadratic forms -/

/-- The quadratic form `A x² + 2B xy + C y² + 2D x + 2E y + F`. -/
def quadForm (A B C D E F : ℂ) (x y : ℂ) : ℂ :=
  A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F

private theorem quadForm_coeffs (A B C D E F : ℂ)
    (h : ∀ z w : ℂ, quadForm A B C D E F z w = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 := by
  have hF := h 0 0
  have hx := h 1 0
  have hxm := h (-1) 0
  have hy := h 0 1
  have hym := h 0 (-1)
  have hx2 := h 1 1
  have hxy := h 1 (-1)
  simp only [quadForm, mul_one, mul_zero, zero_mul, add_zero, zero_add,
    one_pow, zero_pow (by norm_num : (2:ℕ) ≠ 0), neg_one_sq, mul_neg, mul_one] at hF hx hxm hy hym hx2 hxy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1/2) * hx + (1/2) * hxm - hF
  · linear_combination (1/4) * hx2 - (1/4) * hxy - (1/4) * hy + (1/4) * hym
  · linear_combination (1/2) * hy + (1/2) * hym - hF
  · linear_combination (1/4) * hx - (1/4) * hxm
  · linear_combination (1/4) * hy - (1/4) * hym
  · linear_combination hF

private lemma key_factor {A B C D E F p q s : ℂ} (hp : p ^ 2 = B ^ 2 - A * C)
    (hq : q ^ 2 = D ^ 2 - A * F) (hpq : p * q = B * D - A * E) (hs : s ^ 2 = A)
    (hA : A ≠ 0) (x y : ℂ) :
    A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x + 2 * E * y + F =
      (s * x + ((B * y + D) / s)) ^ 2 - ((p * y + q) / s) ^ 2 := by
  have hsne : s ≠ 0 := by intro h; rw [h, zero_pow (by norm_num)] at hs; exact hA hs.symm
  have hbrace : (B * y + D) ^ 2 - (p * y + q) ^ 2 = A * (C * y ^ 2 + 2 * E * y + F) := by
    linear_combination (-(y ^ 2)) * hp - hq - (2 * y) * hpq
  have hexpand : (s * x + ((B * y + D) / s)) ^ 2 - ((p * y + q) / s) ^ 2 =
      s ^ 2 * x ^ 2 + 2 * x * (B * y + D) + ((B * y + D) ^ 2 - (p * y + q) ^ 2) / s ^ 2 := by
    field_simp
    ring
  rw [hexpand, hs, hbrace]
  field_simp
  ring

/-- 30. Theorem: the form vanishes identically iff all six coefficients vanish. -/
theorem quadForm_eq_zero_iff (A B C D E F : ℂ) :
    (∀ z w : ℂ, quadForm A B C D E F z w = 0) ↔
      A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 := by
  constructor
  · exact quadForm_coeffs A B C D E F
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ z w
    simp [quadForm]

/-- 31. Theorem: two such forms are equal as functions iff all corresponding
coefficients coincide. -/
theorem quadForm_funext_iff (A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ E₁ E₂ F₁ F₂ : ℂ) :
    (∀ z w : ℂ, quadForm A₁ B₁ C₁ D₁ E₁ F₁ z w = quadForm A₂ B₂ C₂ D₂ E₂ F₂ z w) ↔
      A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ ∧ E₁ = E₂ ∧ F₁ = F₂ := by
  constructor
  · intro h
    have hz : ∀ z w : ℂ,
        quadForm (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) (E₁ - E₂) (F₁ - F₂) z w = 0 := by
      intro z w
      have := h z w
      simp only [quadForm] at this ⊢
      linear_combination this
    obtain ⟨hA, hB, hC, hD, hE, hF⟩ := quadForm_coeffs _ _ _ _ _ _ hz
    exact ⟨sub_eq_zero.mp hA, sub_eq_zero.mp hB, sub_eq_zero.mp hC, sub_eq_zero.mp hD,
      sub_eq_zero.mp hE, sub_eq_zero.mp hF⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ z w
    rfl

/-- 32. Definition: the discriminantQuad of `Ax² + 2Bxy + Cy² + 2Dx + 2Ey + F` is
`det [A B D; B C E; D E F] = ACF + 2BED - (AE² + CD² + FB²)`. -/
def discriminantQuad (A B C D E F : ℂ) : ℂ :=
  det3 (fun i j => !![A, B, D; B, C, E; D, E, F] i j)

theorem discriminant_expand (A B C D E F : ℂ) :
    discriminantQuad A B C D E F =
      A * C * F + 2 * B * E * D - (A * E ^ 2 + C * D ^ 2 + F * B ^ 2) := by
  simp [discriminantQuad, det3]
  ring

/-- 33. Theorem: a product of two linear forms has discriminantQuad `0`. -/
theorem discriminant_of_product (a1 a2 a3 a4 a5 a6 : ℂ) :
    discriminantQuad (a1 * a4) ((a1 * a5 + a2 * a4) / 2) (a2 * a5)
      ((a1 * a6 + a3 * a4) / 2) ((a2 * a6 + a3 * a5) / 2) (a3 * a6) = 0 := by
  simp [discriminantQuad, det3]
  ring

/-- 34. Theorem: if the discriminantQuad is `0`, the form is a product of two
linear forms. -/
theorem exists_product_of_discriminant_eq_zero (A B C D E F : ℂ)
    (h : discriminantQuad A B C D E F = 0) :
    ∃ a1 a2 a3 a4 a5 a6 : ℂ,
      ∀ x y : ℂ, quadForm A B C D E F x y =
        (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6) := by
  rw [discriminant_expand] at h
  by_cases hA : A = 0
  · subst hA
    by_cases hC : C = 0
    · subst hC
      by_cases hB : B = 0
      · subst hB
        refine ⟨0, 0, 1, 2 * D, 2 * E, F, ?_⟩
        intro x y; simp only [quadForm]; ring
      · have hBF : B * F = 2 * D * E := by
          have h' : B * (2 * E * D - F * B) = 0 := by linear_combination h
          rcases mul_eq_zero.mp h' with h'' | h''
          · exact absurd h'' hB
          · linear_combination -h''
        refine ⟨1, 0, E / B, 0, 2 * B, 2 * D, ?_⟩
        intro x y
        simp only [quadForm]
        field_simp
        ring_nf
        rw [show B * F = 2 * D * E from hBF]
        ring
    · obtain ⟨r, hr, hbr⟩ : ∃ r : ℂ, r ^ 2 = E ^ 2 - C * F ∧ B * r = B * E - C * D := by
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (E ^ 2 - C * F) (n := 2) (by norm_num)
        have hsq : (B * r) ^ 2 = (B * E - C * D) ^ 2 := by
          rw [mul_pow, hr]
          linear_combination C * h
        have hfac : (B * r - (B * E - C * D)) * (B * r + (B * E - C * D)) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hfac with h' | h'
        · exact ⟨r, hr, by linear_combination h'⟩
        · exact ⟨-r, by rw [neg_sq, hr], by linear_combination -h'⟩
      have hbr' : B * r - B * E + C * D = 0 := by linear_combination hbr
      refine ⟨0, C, E - r, 2 * B / C, 1, (E + r) / C, ?_⟩
      intro x y
      have hmain : C * quadForm 0 B C D E F x y =
          (2 * B * x + C * y + (E + r)) * (C * y + (E - r)) := by
        simp only [quadForm]
        linear_combination (2 * x) * hbr' + hr
      refine mul_left_cancel₀ hC ?_
      rw [hmain]
      field_simp
      ring
  · have hkey : (B * D - A * E) ^ 2 = (B ^ 2 - A * C) * (D ^ 2 - A * F) := by
      linear_combination (-A) * h
    obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq (B ^ 2 - A * C) (n := 2) (by norm_num)
    obtain ⟨q0, hq0⟩ := IsAlgClosed.exists_pow_nat_eq (D ^ 2 - A * F) (n := 2) (by norm_num)
    have hp' : p ^ 2 = B ^ 2 - A * C := hp
    have hq0' : q0 ^ 2 = D ^ 2 - A * F := hq0
    obtain ⟨q, hq, hpq⟩ : ∃ q, q ^ 2 = D ^ 2 - A * F ∧ p * q = B * D - A * E := by
      have hsq : (p * q0) ^ 2 = (B * D - A * E) ^ 2 := by rw [mul_pow, hp', hq0', hkey]
      have hfac : (p * q0 - (B * D - A * E)) * (p * q0 + (B * D - A * E)) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hfac with h' | h'
      · exact ⟨q0, hq0', by linear_combination h'⟩
      · exact ⟨-q0, by rw [neg_sq, hq0'], by linear_combination -h'⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq A (n := 2) (by norm_num)
    refine ⟨s, (B + p) / s, (D + q) / s, s, (B - p) / s, (D - q) / s, ?_⟩
    intro x y
    have hprod : (s * x + (B + p) / s * y + (D + q) / s) * (s * x + (B - p) / s * y + (D - q) / s) =
        (s * x + ((B * y + D) / s)) ^ 2 - ((p * y + q) / s) ^ 2 := by
      field_simp
      ring
    rw [hprod, ← key_factor hp' hq hpq hs hA]
    simp only [quadForm]

/-- 35. Theorem: the discriminantQuad is `0` iff the form is a product of two
polynomials in two variables of degree `≤ 1`. -/
theorem discriminant_eq_zero_iff_exists_product (A B C D E F : ℂ) :
    discriminantQuad A B C D E F = 0 ↔
      ∃ a1 a2 a3 a4 a5 a6 : ℂ,
        ∀ x y : ℂ, quadForm A B C D E F x y =
          (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6) := by
  constructor
  · exact exists_product_of_discriminant_eq_zero A B C D E F
  · rintro ⟨a1, a2, a3, a4, a5, a6, h⟩
    have hfun : ∀ z w : ℂ, quadForm A B C D E F z w =
        quadForm (a1*a4) ((a1*a5+a2*a4)/2) (a2*a5) ((a1*a6+a3*a4)/2) ((a2*a6+a3*a5)/2) (a3*a6) z w := by
      intro z w
      rw [h z w]
      simp only [quadForm]
      ring
    have hcoeff := (quadForm_funext_iff A (a1*a4) B ((a1*a5+a2*a4)/2) C (a2*a5) D ((a1*a6+a3*a4)/2)
      E ((a2*a6+a3*a5)/2) F (a3*a6)).mp hfun
    obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hcoeff
    have hd := discriminant_of_product a1 a2 a3 a4 a5 a6
    rw [← hA, ← hB, ← hC, ← hD, ← hE, ← hF] at hd
    exact hd

/-- 36. Example: for `b(x,y) = 2x² + 2xy + y² + 2x + 2y + 2` the discriminantQuad
is `1`, so `b` is not a product of two `≤ 1`-degree factors. -/
example :
    discriminantQuad 2 1 1 1 1 2 = 1 ∧
      ¬ ∃ a1 a2 a3 a4 a5 a6 : ℂ,
        ∀ x y : ℂ, quadForm 2 1 1 1 1 2 x y =
          (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6) := by
  constructor
  · simp [discriminantQuad, det3]; norm_num
  · rintro ⟨a1,a2,a3,a4,a5,a6,h⟩
    have hfun : ∀ z w : ℂ, quadForm 2 1 1 1 1 2 z w =
        quadForm (a1*a4) ((a1*a5+a2*a4)/2) (a2*a5) ((a1*a6+a3*a4)/2) ((a2*a6+a3*a5)/2) (a3*a6) z w := by
      intro z w
      rw [h z w]
      simp only [quadForm]
      ring
    have hcoeff := (quadForm_funext_iff 2 (a1*a4) 1 ((a1*a5+a2*a4)/2) 1 (a2*a5) 1 ((a1*a6+a3*a4)/2)
      1 ((a2*a6+a3*a5)/2) 2 (a3*a6)).mp hfun
    obtain ⟨hA,hB,hC,hD,hE,hF⟩ := hcoeff
    have hd := discriminant_of_product a1 a2 a3 a4 a5 a6
    rw [← hA, ← hB, ← hC, ← hD, ← hE, ← hF] at hd
    simp [discriminantQuad, det3] at hd
    norm_num at hd

/-- 37. Example: for `f(x,y) = x² + y²` the discriminantQuad is `0`, so it factors
into two `≤ 1`-degree factors, but the coefficients cannot all be real. -/
example :
    discriminantQuad 1 0 1 0 0 0 = 0 ∧
      (∃ a1 a2 a3 a4 a5 a6 : ℂ,
        ∀ x y : ℂ, quadForm 1 0 1 0 0 0 x y =
          (a1 * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) ∧
      ¬ ∃ a1 a2 a3 a4 a5 a6 : ℝ,
        ∀ x y : ℝ, (x : ℂ) ^ 2 + (y : ℂ) ^ 2 =
          (((a1 : ℂ) * x + a2 * y + a3) * (a4 * x + a5 * y + a6)) := by
  refine ⟨?_, ⟨1, Complex.I, 0, 1, -Complex.I, 0, ?_⟩, ?_⟩
  · simp [discriminantQuad, det3]
  · intro x y; simp only [quadForm]; ring_nf; rw [Complex.I_sq]; ring
  · rintro ⟨a1,a2,a3,a4,a5,a6,h⟩
    -- evaluate at integer points and cast to real equations
    have key : ∀ x : ℝ, (x:ℂ)^2 = ((a1:ℂ)*x + a3)*((a4:ℂ)*x + a6) := by
      intro x; have := h x 0; simpa using this
    -- get equation at 3 points, convert to real, solve
    have e0 := key 0
    have e1 := key 1
    have em1 := key (-1)
    have e2 := key 2
    push_cast at e0 e1 em1 e2
    simp only [mul_zero, add_zero, mul_one, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_add] at e0 e1 em1 e2
    -- e0: 0 = a3*a6; e1: 1 = (a1+a3)*(a4+a6); em1: 1 = (-a1+a3)*(-a4+a6); e2: 4 = (2a1+a3)*(2a4+a6)
    have h0 : a3 * a6 = 0 := by
      have hh : ((a3:ℂ) * a6) = 0 := by linear_combination e0.symm
      exact_mod_cast hh
    have hA : a1 * a4 = 1 := by
      have hsum : (a1+a3)*(a4+a6) + (-a1+a3)*(-a4+a6) = 2 := by
        have h1 : ((a1:ℂ)+a3)*(a4+a6) = 1 := by linear_combination e1.symm
        have hm : ((-a1:ℂ)+a3)*(-a4+a6) = 1 := by linear_combination em1.symm
        exact_mod_cast (by linear_combination h1 + hm : ((a1:ℂ)+a3)*(a4+a6) + ((-a1:ℂ)+a3)*(-a4+a6) = 2)
      have hexp : (a1+a3)*(a4+a6) + (-a1+a3)*(-a4+a6) = 2*(a1*a4 + a3*a6) := by ring
      rw [hexp] at hsum
      rw [h0] at hsum
      linear_combination hsum/2
    have hX : a1*a6 + a3*a4 = 0 := by
      have hdiff : (a1+a3)*(a4+a6) - (-a1+a3)*(-a4+a6) = 0 := by
        have h1 : ((a1:ℂ)+a3)*(a4+a6) = 1 := by linear_combination e1.symm
        have hm : ((-a1:ℂ)+a3)*(-a4+a6) = 1 := by linear_combination em1.symm
        exact_mod_cast (by linear_combination h1 - hm : ((a1:ℂ)+a3)*(a4+a6) - ((-a1:ℂ)+a3)*(-a4+a6) = 0)
      have hexp : (a1+a3)*(a4+a6) - (-a1+a3)*(-a4+a6) = 2*(a1*a6 + a3*a4) := by ring
      rw [hexp] at hdiff
      linear_combination hdiff/2
    -- similar in y
    have keyy : ∀ y : ℝ, (y:ℂ)^2 = ((a2:ℂ)*y + a3)*((a5:ℂ)*y + a6) := by
      intro y; have := h 0 y; simpa using this
    have f0 := keyy 0
    have f1 := keyy 1
    have fm1 := keyy (-1)
    push_cast at f0 f1 fm1
    simp only [mul_zero, add_zero, mul_one, zero_pow (by norm_num : (2:ℕ) ≠ 0), zero_add] at f0 f1 fm1
    have g0 : a3 * a6 = 0 := by
      have hh : ((a3:ℂ) * a6) = 0 := by linear_combination f0.symm
      exact_mod_cast hh
    have hC : a2 * a5 = 1 := by
      have hsum : (a2+a3)*(a5+a6) + (-a2+a3)*(-a5+a6) = 2 := by
        have h1 : ((a2:ℂ)+a3)*(a5+a6) = 1 := by linear_combination f1.symm
        have hm : ((-a2:ℂ)+a3)*(-a5+a6) = 1 := by linear_combination fm1.symm
        exact_mod_cast (by linear_combination h1 + hm : ((a2:ℂ)+a3)*(a5+a6) + ((-a2:ℂ)+a3)*(-a5+a6) = 2)
      have hexp : (a2+a3)*(a5+a6) + (-a2+a3)*(-a5+a6) = 2*(a2*a5 + a3*a6) := by ring
      rw [hexp] at hsum
      rw [g0] at hsum
      linear_combination hsum/2
    have hY : a2*a6 + a3*a5 = 0 := by
      have hdiff : (a2+a3)*(a5+a6) - (-a2+a3)*(-a5+a6) = 0 := by
        have h1 : ((a2:ℂ)+a3)*(a5+a6) = 1 := by linear_combination f1.symm
        have hm : ((-a2:ℂ)+a3)*(-a5+a6) = 1 := by linear_combination fm1.symm
        exact_mod_cast (by linear_combination h1 - hm : ((a2:ℂ)+a3)*(a5+a6) - ((-a2:ℂ)+a3)*(-a5+a6) = 0)
      have hexp : (a2+a3)*(a5+a6) - (-a2+a3)*(-a5+a6) = 2*(a2*a6 + a3*a5) := by ring
      rw [hexp] at hdiff
      linear_combination hdiff/2
    -- now evaluate h 1 1: 2 = (a1+a2+a3)(a4+a5+a6). Expand and use all relations.
    have h11 := h 1 1
    push_cast at h11
    norm_num at h11
    -- also cross term: from key at x and keyy at y, coefficient of xy must vanish:
    -- use h 1 1 and h 1 0, h 0 1
    have h10 := h 1 0
    have h01 := h 0 1
    push_cast at h10 h01
    norm_num at h10 h01
    -- strategy: expand (a1+a2+a3)(a4+a5+a6) = a1a4 + a2a5 + a3a6 + (a1a5+a2a4) + (a1a6+a3a4) + (a2a6+a3a5)
    -- = 1 + 1 + 0 + (a1a5+a2a4) + 0 + 0 = 2 + (a1a5+a2a4)
    -- h11 says = 2 → a1a5+a2a4 = 0
    -- Then use (a1a5+a2a4)^2 = a1a4 * a2a5 = 1 (since (a1a5)(a2a4) = (a1a4)(a2a5)). Contradiction: 0 = 1.
    have hcross : a1*a5 + a2*a4 = 0 := by
      have hexp : (a1+a2+a3)*(a4+a5+a6) =
          a1*a4 + a2*a5 + a3*a6 + (a1*a5+a2*a4) + (a1*a6+a3*a4) + (a2*a6+a3*a5) := by ring
      have h11' : ((a1+a2+a3)*(a4+a5+a6) : ℂ) = 2 := by exact_mod_cast h11.symm
      rw [show ((a1+a2+a3)*(a4+a5+a6) : ℂ) = (a1:ℂ)*a4 + a2*a5 + a3*a6 + ((a1:ℂ)*a5+a2*a4) + ((a1:ℂ)*a6+a3*a4) + (a2*a6+a3*a5) by ring] at h11'
      rw [show (a1:ℂ)*a4 = 1 by exact_mod_cast hA, show (a2:ℂ)*a5 = 1 by exact_mod_cast hC,
        show (a3:ℂ)*a6 = 0 by exact_mod_cast h0, show (a1:ℂ)*a6+a3*a4 = 0 by exact_mod_cast hX,
        show (a2:ℂ)*a6+a3*a5 = 0 by exact_mod_cast hY] at h11'
      have : ((a1:ℂ)*a5+a2*a4) = 0 := by linear_combination h11'
      exact_mod_cast this
    -- Use h at (1,1): cross term a1*a5 + a2*a4 must be 0; then (a1*a5)(a2*a4) = (a1a4)(a2a5) = 1 forces it nonzero.
    have hcross' : (a1*a5) * (a2*a4) = 1 := by
      rw [show (a1*a5)*(a2*a4) = (a1*a4)*(a2*a5) by ring, hA, hC, mul_one]
    have hsq0 : (a1*a5 + a2*a4)^2 = 0 := by rw [hcross]; ring
    have : (a1*a5)*(a2*a4) = 0 := by
      have h2 : (a1*a5 + a2*a4)^2 = (a1*a5)^2 + (a2*a4)^2 + 2*((a1*a5)*(a2*a4)) := by ring
      nlinarith [sq_nonneg (a1*a5 - a2*a4)]
    rw [hcross'] at this
    exact one_ne_zero this

/-! ## Systems of two quadratic equations -/

/-- 38. Example: the system `x² - y² - 4x + 4 = 0`, `x² + y² - 2x = 0` has
solutions `(1,1)`, `(1,-1)`, `(2,0)`. -/
example :
    (∀ z w : ℂ,
        (z ^ 2 - w ^ 2 - 4 * z + 4 = 0 ∧ z ^ 2 + w ^ 2 - 2 * z = 0) →
        (z, w) = (1, 1) ∨ (z, w) = (1, -1) ∨ (z, w) = (2, 0)) ∧
      (∀ z w : ℂ, (z, w) = (1, 1) ∨ (z, w) = (1, -1) ∨ (z, w) = (2, 0) →
        z ^ 2 - w ^ 2 - 4 * z + 4 = 0 ∧ z ^ 2 + w ^ 2 - 2 * z = 0) ∧
      discriminantQuad 1 0 (-1) (-2) 0 4 = 0 ∧
      discriminantQuad 1 0 1 (-1) 0 0 = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z w ⟨h1, h2⟩
    have hsum : 2 * z ^ 2 - 6 * z + 4 = 0 := by linear_combination h1 + h2
    have hw2 : w ^ 2 = 2 * z - z ^ 2 := by linear_combination h2
    have hfac : 2 * (z - 1) * (z - 2) = 0 := by linear_combination hsum
    rcases mul_eq_zero.mp hfac with hz | hz
    · have hz1 : z = 1 := by
        rcases mul_eq_zero.mp hz with h' | h'
        · exact absurd h' (by norm_num)
        · linear_combination h'
      subst hz1
      have hw : w ^ 2 = 1 := by linear_combination hw2
      have hw' : (w - 1) * (w + 1) = 0 := by linear_combination hw
      rcases mul_eq_zero.mp hw' with h | h
      · left; have hw1 : w = 1 := by linear_combination h
        rw [hw1]
      · right; left; have hw1 : w = -1 := by linear_combination h
        rw [hw1]
    · have hz2 : z = 2 := by linear_combination hz
      subst hz2
      have hw : w ^ 2 = 0 := by linear_combination hw2
      have hw0 : w = 0 := pow_eq_zero hw
      right; right
      rw [hw0]
  · rintro z w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · simp [discriminantQuad, det3]; norm_num
  · simp [discriminantQuad, det3]

/-- 39. Example: for the system `x² + 3y² + 2x - 11 = 0`,
`3x² - y² - 4x - 3 = 0`, the discriminants are `Δ₁ = -36` and `Δ₂ = 13`, so
direct factorization fails. -/
example :
    discriminantQuad 1 0 3 1 0 (-11) = -36 ∧
      discriminantQuad 3 0 (-1) (-2) 0 (-3) = 13 := by
  constructor <;> (simp [discriminantQuad, det3]; norm_num)

/-- 40. Theorem: for any complex `k`, the system `f₁ = f₂ = 0` has the same
solutions as `f₁ + k f₂ = 0`, `f₂ = 0`. -/
theorem system_tuned_iff (f₁ f₂ : ℂ → ℂ → ℂ) (k : ℂ) :
    (∀ z w : ℂ, (f₁ z w = 0 ∧ f₂ z w = 0) ↔ (f₁ z w + k * f₂ z w = 0 ∧ f₂ z w = 0)) := by
  intro z w
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2]; ring, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have : f₁ z w + k * f₂ z w - k * f₂ z w = 0 - k * 0 := by rw [h1, h2]
    simpa using this

/-- 41. Example: solving the previous system by choosing `k`: for
`f₃ = f₁ + k f₂` the discriminantQuad is `(k-3)(13k² + 32k + 12)`, and `k = 3`
gives `f₃ = 10(x-2)(x+1)`, hence the solutions `(2,±1)`, `(-1,±2)`. -/
example :
    (∀ k : ℂ,
      discriminantQuad (1 + 3 * k) 0 (3 - k) (1 - 2 * k) 0 (-3 * k - 11) =
        (k - 3) * (13 * k ^ 2 + 32 * k + 12)) ∧
      (∀ x y : ℂ,
        quadForm 10 0 0 (-5) 0 (-20) x y = 10 * (x - 2) * (x + 1)) ∧
      (∀ z w : ℂ,
        (z ^ 2 + 3 * w ^ 2 + 2 * z - 11 = 0 ∧ 3 * z ^ 2 - w ^ 2 - 4 * z - 3 = 0) ↔
        (z, w) = (2, 1) ∨ (z, w) = (2, -1) ∨ (z, w) = (-1, 2) ∨ (z, w) = (-1, -2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; simp [discriminantQuad, det3]; ring
  · intro x y; simp only [quadForm]; ring
  · intro z w
    constructor
    · rintro ⟨h1, h2⟩
      have hsum : 10 * z ^ 2 - 10 * z - 20 = 0 := by linear_combination h1 + 3 * h2
      have hfac : 10 * (z - 2) * (z + 1) = 0 := by linear_combination hsum
      rcases mul_eq_zero.mp hfac with hz | hz
      · have hz2 : z = 2 := by linear_combination hz / 10
        subst hz2
        have hw : w ^ 2 = 1 := by linear_combination h1 / 3
        have hw' : (w - 1) * (w + 1) = 0 := by
          have : (w - 1) * (w + 1) = w ^ 2 - 1 := by ring
          rw [this, hw]; norm_num
        rcases mul_eq_zero.mp hw' with hh | hh
        · left; have hw1 : w = 1 := by linear_combination hh
          rw [hw1]
        · right; left; have hw1 : w = -1 := by linear_combination hh
          rw [hw1]
      · have hz1 : z = -1 := by linear_combination hz
        subst hz1
        have hw : w ^ 2 = 4 := by linear_combination h1 / 3
        have hw' : (w - 2) * (w + 2) = 0 := by
          have : (w - 2) * (w + 2) = w ^ 2 - 4 := by ring
          rw [this, hw]; norm_num
        rcases mul_eq_zero.mp hw' with hh | hh
        · right; right; left; have hw1 : w = 2 := by linear_combination hh
          rw [hw1]
        · right; right; right; have hw1 : w = -2 := by linear_combination hh
          rw [hw1]
    · rintro (h | h | h | h)
      all_goals
        obtain ⟨rfl, rfl⟩ := h
        norm_num

/-- 42. Example: solving the quartic `x⁴ - 2x³ - 10x² + 44x - 48 = 0` via the
system `-2xy + y² + 44x - 10y - 48 = 0`, `x² - y = 0`, tuning `k` using the
discriminantQuad `Δ₃ = -¼(k+8)(k² + 12k + 108)`. -/
example :
    (∀ k : ℂ,
      discriminantQuad k (-1) 1 22 (-k / 2 - 5) (-48) =
        -(1 / 4) * (k + 8) * (k ^ 2 + 12 * k + 108)) ∧
      (∀ x y : ℂ,
        quadForm (-8) (-1) 1 22 (-1) (-48) x y = (y + 2 * x - 8) * (y - 4 * x + 6)) ∧
      (∀ z : ℂ,
        z ^ 4 - 2 * z ^ 3 - 10 * z ^ 2 + 44 * z - 48 = 0 ↔
          z = -4 ∨ z = 2 ∨ z = 2 + Complex.I * (Real.sqrt 2 : ℂ) ∨
            z = 2 - Complex.I * (Real.sqrt 2 : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k; simp [discriminantQuad, det3]; ring
  · intro x y; simp only [quadForm]; ring
  · intro z

    constructor
    · intro h
      -- factor: z^4-2z^3-10z^2+44z-48 = (z+4)(z-2)(z^2-4z+2)
      have hfac : (z + 4) * (z - 2) * (z ^ 2 - 4 * z + 6) = 0 := by
        have : (z + 4) * (z - 2) * (z ^ 2 - 4 * z + 6) = z ^ 4 - 2 * z ^ 3 - 10 * z ^ 2 + 44 * z - 48 := by ring_nf
        rw [this]; exact h
      have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rcases mul_eq_zero.mp hfac with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2' | h2'
        · left; linear_combination h2'
        · right; left; linear_combination h2'
      · right; right
        have hq : (z - 2) ^ 2 = -2 := by linear_combination h1
        have hq' : (z - 2 - Complex.I*(Real.sqrt 2 : ℂ)) * (z - 2 + Complex.I*(Real.sqrt 2 : ℂ)) = 0 := by
          rw [show (z - 2 - Complex.I*(Real.sqrt 2 : ℂ)) * (z - 2 + Complex.I*(Real.sqrt 2 : ℂ)) = (z-2)^2 - (Complex.I*(Real.sqrt 2 : ℂ))^2 by ring]
          rw [mul_pow, show Complex.I ^ 2 = -1 from Complex.I_sq, h2]
          linear_combination hq
        rcases mul_eq_zero.mp hq' with hh | hh
        · left; linear_combination hh
        · right; linear_combination hh
    · intro h
      have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      rcases h with h | h | h | h <;> subst h
      · ring
      · ring
      · have hII : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
        have hI4 : Complex.I ^ 4 = 1 := by
          rw [show Complex.I ^ 4 = (Complex.I ^ 2)^2 by ring, hI]; norm_num
        have h24 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
          rw [show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, h2]; norm_num
        ring_nf
        rw [h2, hI, hII, hI4, h24]
        rw [show (Real.sqrt 2 : ℂ) ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, h2]]
        ring
      · have hII : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
        have hI4 : Complex.I ^ 4 = 1 := by
          rw [show Complex.I ^ 4 = (Complex.I ^ 2)^2 by ring, hI]; norm_num
        have h24 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
          rw [show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, h2]; norm_num
        ring_nf
        rw [h2, hI, hII, hI4, h24]
        rw [show (Real.sqrt 2 : ℂ) ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, h2]]
        ring

/-- 43. Theorem: a polynomial of degree `n ≤ 4` with complex coefficients
factors into linear factors. -/
theorem complex_factors_of_degree_le_four (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4)
    (a : ℕ → ℂ) (h : a 0 ≠ 0) :
    ∃ x : Fin n → ℂ,
      ∀ z : ℂ, (∑ i ∈ Finset.range (n + 1), a i * z ^ (n - i)) =
        a 0 * ∏ i : Fin n, (z - x i) := by
  exact factors_helper n hn a h _ rfl (factors_degree n a h)

/-- 44. Theorem [Fundamental theorem of algebra]: every nonconstant polynomial
with complex coefficients factors into linear factors. -/
theorem complex_factors_fta (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℂ) (h : a 0 ≠ 0) :
    ∃ x : Fin n → ℂ,
      ∀ z : ℂ, (∑ i ∈ Finset.range (n + 1), a i * z ^ (n - i)) =
        a 0 * ∏ i : Fin n, (z - x i) := by
  exact factors_helper n hn a h _ rfl (factors_degree n a h)

end

end Det
