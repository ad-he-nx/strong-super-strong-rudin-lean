module

public import Pivot.SmallCurve
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Split Kummer coordinates of actual rational points

The split cubic is `y² = x(x+U)(x+V)`. The nonzero representatives below use
the three roots in order 0, -U, -V. We follow the split descent convention
as in A. Kravatskiy's rank-window notes. The explicit halves are classical,
see Bekker and Zarhin, arXiv:1702.02255, §2, (3)–(8). The group law and the cubic
intersection identity are from Mathlib's affine Weierstrass curve library.

`K_add` states multiplication of squareclasses without a quotient type.
`K_kernel` identifies the trivial class. `K_iff` compares any two points.
-/

set_option autoImplicit false
noncomputable section

namespace RudinEC
open WeierstrassCurve

variable {U V : ℤ}

/-- Roots of the split cubic in the order used for the Kummer triple. -/
def rootX (U V : ℤ) : Fin 3 → ℚ := ![0, -(U : ℚ), -(V : ℚ)]

/-- The derivative at each root is the product of the other two differences. -/
def rootD (U V : ℤ) : Fin 3 → ℚ :=
  ![(U : ℚ) * V, (U : ℚ) * ((U : ℚ) - V), (V : ℚ) * ((V : ℚ) - U)]

private lemma index3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i

lemma root_spec (U V : ℤ) (i : Fin 3) :
    let e := rootX U V i
    e * (e + U) * (e + V) = 0 ∧
    rootD U V i = 3 * e^2 + 2 * ((U : ℚ) + V) * e + (U : ℚ) * V := by
  rcases index3 i with rfl | rfl | rfl
  all_goals
    simp [rootX, rootD] <;> ring

lemma rootD_ne_zero (pos : 0 < U) (lt : U < V) (i : Fin 3) : rootD U V i ≠ 0 := by
  have hu : (0 : ℚ) < U := by exact_mod_cast pos
  have huv : (U : ℚ) < V := by exact_mod_cast lt
  have hv := hu.trans huv
  rcases index3 i with rfl | rfl | rfl
  · exact mul_ne_zero hu.ne' hv.ne'
  · exact mul_ne_zero hu.ne' (sub_ne_zero.mpr huv.ne)
  · exact mul_ne_zero hv.ne' (sub_ne_zero.mpr huv.ne')

/-- Replace the vanishing difference at a point of order two. -/
def Kx (U V : ℤ) (x : ℚ) (i : Fin 3) : ℚ :=
  if x - rootX U V i = 0 then rootD U V i else x - rootX U V i

lemma Kx_eq (x : ℚ) (i : Fin 3) :
    Kx U V x i = if x = rootX U V i then rootD U V i else x - rootX U V i := by
  simp only [Kx, sub_eq_zero]

/-- Nonzero rational representatives of the three squareclasses. -/
def K (P : (E U V).Point) (i : Fin 3) : ℚ :=
  match P with
  | 0 => 1
  | .some x _ _ => Kx U V x i

@[simp] lemma K_zero (i : Fin 3) : K (0 : (E U V).Point) i = 1 := rfl

@[simp] lemma K_some {x y : ℚ} (h : (E U V).Nonsingular x y) (i : Fin 3) :
    K (Affine.Point.some x y h) i = Kx U V x i := rfl

@[simp] lemma K_neg (P : (E U V).Point) (i : Fin 3) : K (-P) i = K P i := by
  cases P <;> rfl

theorem K_ne_zero (pos : 0 < U) (lt : U < V) (P : (E U V).Point) (i : Fin 3) :
    K P i ≠ 0 := by
  match P with
  | 0 => exact one_ne_zero
  | .some x y h =>
    rw [K_some, Kx]
    split
    · exact rootD_ne_zero pos lt i
    · assumption

/-! ## The intersection cubic and multiplication of squareclasses -/

/-- The three coefficients for the line of slope m and intercept n.
Mathlib's identity counts a tangent intersection with multiplicity. -/
private lemma line_coeffs {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : (E U V).Nonsingular x₁ y₁) (h₂ : (E U V).Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (E U V).negY x₂ y₂)) :
    let m := (E U V).slope x₁ x₂ y₁ y₂
    let z := (E U V).addX x₁ x₂ m
    let n := y₁ - x₁ * m
    x₁ + x₂ + z + ((U : ℚ) + V) = m^2 ∧
    x₁ * x₂ + x₁ * z + x₂ * z - (U : ℚ) * V = -2 * m * n ∧
    x₁ * x₂ * z = n^2 := by
  have h := Affine.addPolynomial_slope h₁.1 h₂.1 hxy
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at h
  let m := (E U V).slope x₁ x₂ y₁ y₂
  let z := (E U V).addX x₁ x₂ m
  have hb : -m^2 - 0 * m + ((U : ℚ) + V) = -(x₁ + x₂ + z) := congrArg Cubic.b h
  have hc : 2 * x₁ * m^2 + (0 * x₁ - 2 * y₁ - 0) * m + (-0 * y₁ + (U : ℚ) * V)
      = x₁ * x₂ + x₁ * z + x₂ * z := congrArg Cubic.c h
  have hd : -x₁^2 * m^2 + (2 * x₁ * y₁ + 0 * x₁) * m - (y₁^2 + 0 * y₁ - 0)
      = -(x₁ * x₂ * z) := congrArg Cubic.d h
  change x₁ + x₂ + z + ((U : ℚ) + V) = m^2 ∧
    x₁ * x₂ + x₁ * z + x₂ * z - (U : ℚ) * V = -2 * m * (y₁ - x₁ * m) ∧
    x₁ * x₂ * z = (y₁ - x₁ * m)^2
  exact ⟨by linear_combination hb, by linear_combination -hc, by linear_combination hd⟩

private lemma pair_unchanged {b c d : ℚ} (hd : d ≠ 0) (h : b * c = d) :
    (if b = 0 then d else b) * (if c = 0 then d else c) = d := by
  have hne : b * c ≠ 0 := by rw [h]; exact hd
  obtain ⟨hb, hc⟩ := mul_ne_zero_iff.mp hne
  rw [if_neg hb, if_neg hc, h]

/-- If the line vanishes at a root then exactly one difference is zero.
The product of the remaining differences is the derivative d. -/
private lemma replaced_square {a b c d m t : ℚ} (hd : d ≠ 0)
    (value : a * b * c = t^2) (deriv : a * b + a * c + b * c = d - 2 * m * t) :
    IsSquare ((if c = 0 then d else c) *
      ((if a = 0 then d else a) * (if b = 0 then d else b))) := by
  by_cases ht : t = 0
  · have hzero : a * b * c = 0 := by simpa [ht] using value
    have hs : a * b + a * c + b * c = d := by simpa [ht] using deriv
    refine ⟨d, ?_⟩
    rcases mul_eq_zero.mp hzero with hab | hc
    · rcases mul_eq_zero.mp hab with ha | hb
      · subst a
        have hbc : b * c = d := by simpa using hs
        rw [if_pos rfl, mul_left_comm, pair_unchanged hd ((mul_comm c b).trans hbc)]
      · subst b
        have hac : a * c = d := by simpa using hs
        rw [if_pos rfl, ← mul_assoc, pair_unchanged hd ((mul_comm c a).trans hac)]
    · subst c
      have hab : a * b = d := by simpa using hs
      rw [if_pos rfl, pair_unchanged hd hab]
  · have hne : a * b * c ≠ 0 := by rw [value]; exact pow_ne_zero 2 ht
    obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
    rw [if_neg ha, if_neg hb, if_neg hc, mul_comm c, value]
    exact IsSquare.sq t

private lemma Kx_line (pos : 0 < U) (lt : U < V) (i : Fin 3) {x₁ x₂ z m n : ℚ}
    (hb : x₁ + x₂ + z + ((U : ℚ) + V) = m^2)
    (hc : x₁ * x₂ + x₁ * z + x₂ * z - (U : ℚ) * V = -2 * m * n)
    (hd : x₁ * x₂ * z = n^2) :
    IsSquare (Kx U V z i * (Kx U V x₁ i * Kx U V x₂ i)) := by
  obtain ⟨hf, hf'⟩ := root_spec U V i
  let e := rootX U V i
  change e * (e + U) * (e + V) = 0 at hf
  change rootD U V i = 3 * e^2 + 2 * ((U : ℚ) + V) * e + (U : ℚ) * V at hf'
  have value : (x₁ - e) * (x₂ - e) * (z - e) = (m * e + n)^2 := by
    linear_combination e^2 * hb - e * hc + hd - hf
  have deriv : (x₁ - e) * (x₂ - e) + (x₁ - e) * (z - e) + (x₂ - e) * (z - e)
      = rootD U V i - 2 * m * (m * e + n) := by
    linear_combination -2 * e * hb + hc - hf'
  exact replaced_square (rootD_ne_zero pos lt i) value deriv

/-- Multiplication of nonzero Kummer classes. The inverse of a class equals
itself, so the product of the output and both inputs must be square. -/
theorem K_add (pos : 0 < U) (lt : U < V) (P Q : (E U V).Point) (i : Fin 3) :
    IsSquare (K (P + Q) i * (K P i * K Q i)) := by
  match P, Q with
  | 0, R =>
    simp only [← Affine.Point.zero_def, zero_add, K_zero, one_mul]
    exact IsSquare.mul_self _
  | .some x y h, 0 =>
    simp only [← Affine.Point.zero_def, add_zero, K_zero, mul_one]
    exact IsSquare.mul_self _
  | .some x₁ y₁ h₁, .some x₂ y₂ h₂ =>
    by_cases hxy : x₁ = x₂ ∧ y₁ = (E U V).negY x₂ y₂
    · simp only [Affine.Point.add_of_Y_eq hxy.1 hxy.2, K_zero, K_some, one_mul]
      rw [hxy.1]
      exact IsSquare.mul_self _
    · simp only [Affine.Point.add_some hxy, K_some]
      obtain ⟨hb, hc, hd⟩ := line_coeffs h₁ h₂ hxy
      exact Kx_line pos lt i hb hc hd

theorem K_add_div (pos : 0 < U) (lt : U < V) (P Q : (E U V).Point) (i : Fin 3) :
    IsSquare (K (P + Q) i / (K P i * K Q i)) := by
  have hn := mul_ne_zero (K_ne_zero pos lt P i) (K_ne_zero pos lt Q i)
  have h := (K_add pos lt P Q i).div (IsSquare.mul_self (K P i * K Q i))
  rw [mul_div_mul_right _ _ hn] at h
  exact h

theorem K_sub (pos : 0 < U) (lt : U < V) (P Q : (E U V).Point) (i : Fin 3) :
    IsSquare (K (P - Q) i * (K P i * K Q i)) := by
  simpa only [sub_eq_add_neg, K_neg] using K_add pos lt P (-Q) i

private lemma square_equiv {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsSquare (a * b)) :
    IsSquare a ↔ IsSquare b := by
  constructor
  · intro h
    have h' := hab.div h
    rw [mul_div_cancel_left₀ _ ha] at h'
    exact h'
  · intro h
    have h' := hab.div h
    rw [mul_div_cancel_right₀ _ hb] at h'
    exact h'

theorem K_double (pos : 0 < U) (lt : U < V) (P : (E U V).Point) (i : Fin 3) :
    IsSquare (K ((2 : ℤ) • P) i) := by
  rw [two_zsmul]
  have hn := K_ne_zero pos lt P i
  exact (square_equiv (K_ne_zero pos lt (P + P) i) (mul_ne_zero hn hn)
    (K_add pos lt P P i)).mpr (IsSquare.mul_self _)

/-! ## Constructing a half -/

lemma ordinary_square {x : ℚ} {i : Fin 3} (h : IsSquare (Kx U V x i)) :
    IsSquare (x - rootX U V i) := by
  by_cases hx : x - rootX U V i = 0
  · rw [hx]
    exact ⟨0, (zero_mul _).symm⟩
  · simpa only [Kx, if_neg hx] using h

lemma ordinary_triple {x y : ℚ} (h : (E U V).Nonsingular x y)
    (hk : ∀ i, IsSquare (K (Affine.Point.some x y h) i)) :
    IsSquare x ∧ IsSquare (x + U) ∧ IsSquare (x + V) := by
  have hs (i : Fin 3) : IsSquare (x - rootX U V i) :=
    ordinary_square (U := U) (V := V) (x := x) (i := i) (hk i)
  exact ⟨by simpa [rootX] using hs 0, by simpa [rootX] using hs 1,
    by simpa [rootX] using hs 2⟩

variable [(E U V).IsElliptic]

/-- The signed square roots give an actual finite point with nonvertical
tangent. No division by an ordinate of the original point is used. -/
private lemma half_of_signed_roots (pos : 0 < U) (lt : U < V) {x y r s t : ℚ}
    (h : (E U V).Nonsingular x y) (hr : r^2 = x) (hs : s^2 = x + U)
    (ht : t^2 = x + V) (hp : r * s * t = -y) :
    ∃ Y : (E U V).Point, Affine.Point.some x y h = (2 : ℤ) • Y := by
  have hu : (0 : ℚ) < U := by exact_mod_cast pos
  have huv : (U : ℚ) < V := by exact_mod_cast lt
  have hv := hu.trans huv
  have hrs : r + s ≠ 0 := by
    intro he
    apply hu.ne'
    linear_combination hr - hs - (r - s) * he
  have hrt : r + t ≠ 0 := by
    intro he
    apply hv.ne'
    linear_combination hr - ht - (r - t) * he
  have hst : s + t ≠ 0 := by
    intro he
    apply (sub_pos.mpr huv).ne'
    linear_combination hs - ht - (s - t) * he
  let S := r + s + t
  let T := r * s + r * t + s * t
  let A := x + T
  let B := -((r + s) * (r + t) * (s + t))
  have hB : B ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hrs hrt) hst)
  have hA : A = (r + s) * (r + t) := by
    dsimp only [A, T]
    linear_combination -hr
  have hAU : A + U = (r + s) * (s + t) := by
    dsimp only [A, T]
    linear_combination -hs
  have hAV : A + V = (r + t) * (s + t) := by
    dsimp only [A, T]
    linear_combination -ht
  have hn : (E U V).Nonsingular A B := by
    apply (nonsing (U := U) (V := V) A B).mpr
    rw [hAU, hAV, hA]
    dsimp only [B]
    ring
  have hnv : B ≠ (E U V).negY A B := by
    intro he
    apply hB
    simp only [Affine.negY, E, zero_mul, sub_zero] at he
    linear_combination (1 / 2 : ℚ) * he
  have deriv : 3 * A^2 + 2 * ((U : ℚ) + V) * A + (U : ℚ) * V = -2 * S * B := by
    calc
      _ = A * (A + U) + A * (A + V) + (A + U) * (A + V) := by ring
      _ = _ := by
        rw [hAU, hAV, hA]
        dsimp only [B, S]
        ring
  have slope : (E U V).slope A A B B = -S := by
    rw [Affine.slope_of_Y_ne rfl hnv]
    apply (div_eq_iff (sub_ne_zero.mpr hnv)).mpr
    simp only [Affine.negY, E, zero_mul, sub_zero]
    linear_combination deriv
  have hx : (E U V).addX A A ((E U V).slope A A B B) = x := by
    rw [slope]
    simp only [Affine.addX, E, S, A, T]
    linear_combination hr + hs + ht
  have hy : (E U V).addY A A B ((E U V).slope A A B B) = y := by
    simp only [Affine.addY, Affine.negAddY, hx]
    rw [slope]
    simp only [Affine.negY, E, S, A, T, B]
    linear_combination -hp
  refine ⟨Affine.Point.some A B hn, ?_⟩
  rw [two_zsmul, Affine.Point.add_self_of_Y_ne hnv, Affine.Point.some.injEq]
  exact ⟨hx.symm, hy.symm⟩

/-- The classical sufficient criterion at a finite point, allowing zero
as one of the three ordinary squares. -/
theorem half_of_squares (pos : 0 < U) (lt : U < V) {x y : ℚ}
    (h : (E U V).Nonsingular x y)
    (hx : IsSquare x) (hu : IsSquare (x + U)) (hv : IsSquare (x + V)) :
    ∃ Y : (E U V).Point, Affine.Point.some x y h = (2 : ℤ) • Y := by
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hx
  obtain ⟨s, hs⟩ := (isSquare_iff_exists_sq _).mp hu
  obtain ⟨t, ht⟩ := (isSquare_iff_exists_sq _).mp hv
  have hprod : (r * s * t)^2 = y^2 := by
    rw [mul_pow, mul_pow, ← hr, ← hs, ← ht]
    exact ((nonsing (U := U) (V := V) x y).mp h).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod with hp | hp
  · exact half_of_signed_roots pos lt (r := -r) (s := s) (t := t) h
      (by rw [neg_sq, ← hr]) hs.symm ht.symm (by rw [neg_mul, neg_mul, hp])
  · exact half_of_signed_roots pos lt h hr.symm hs.symm ht.symm hp

/-- The kernel criterion on the full rational point group. -/
theorem K_kernel (pos : 0 < U) (lt : U < V) (P : (E U V).Point) :
    (∀ i, IsSquare (K P i)) ↔ ∃ Y : (E U V).Point, P = (2 : ℤ) • Y := by
  constructor
  · intro h
    cases P with
    | zero => exact ⟨0, by change (0 : (E U V).Point) = (2 : ℤ) • 0; rw [two_zsmul,zero_add]⟩
    | some x y hn =>
      obtain ⟨hx, hu, hv⟩ := ordinary_triple hn h
      exact half_of_squares pos lt hn hx hu hv
  · rintro ⟨Y, rfl⟩
    exact K_double pos lt Y

/-- Equivalent ordinary-coordinate criterion, also when y = 0. -/
theorem finite_double_iff (pos : 0 < U) (lt : U < V) {x y : ℚ}
    (h : (E U V).Nonsingular x y) :
    (IsSquare x ∧ IsSquare (x + U) ∧ IsSquare (x + V)) ↔
    ∃ Y : (E U V).Point, Affine.Point.some x y h = (2 : ℤ) • Y := by
  refine ⟨fun hs => half_of_squares pos lt h hs.1 hs.2.1 hs.2.2, ?_⟩
  intro h2
  exact ordinary_triple h ((K_kernel pos lt _).mpr h2)

/-- Two actual points have the same Kummer triple exactly when their
difference is a double. No nonvanishing or generic-position case is left. -/
theorem K_iff (pos : 0 < U) (lt : U < V) (P Q : (E U V).Point) :
    (∀ i, IsSquare (K P i * K Q i)) ↔ ∃ Y : (E U V).Point, P - Q = (2 : ℤ) • Y := by
  refine Iff.trans ?_ (K_kernel pos lt (P - Q))
  refine forall_congr' fun i => ?_
  exact (square_equiv (K_ne_zero pos lt (P - Q) i)
    (mul_ne_zero (K_ne_zero pos lt P i) (K_ne_zero pos lt Q i)) (K_sub pos lt P Q i)).symm

end RudinEC
