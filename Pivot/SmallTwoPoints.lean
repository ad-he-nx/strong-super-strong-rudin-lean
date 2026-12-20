module

public import Pivot.SmallGroup
public import Pivot.SmallTranslate
public import Pivot.SmallKummerPair

@[expose] public section

/-!
# The four rational points killed by two

The tag order is infinity, the root 0, the root -U and the root -V.
The two classes have the signs in A. Kravatskiy's rank-window notes.
The general integral-root lemmas also supply the hypotheses of SmallTranslate.
-/

set_option autoImplicit false
noncomputable section

namespace RudinEC
open WeierstrassCurve

section IntegralRoot
variable {U V : ℤ} [(E U V).IsElliptic]

/-- The actual finite point at an integral root. -/
def twoPoint (r : ℤ) (hr : r * (r + U) * (r + V) = 0) : (E U V).Point :=
  .some (r : ℚ) 0 (by
    rw [nonsing]
    have e : (r : ℚ) * ((r : ℚ) + U) * ((r : ℚ) + V) = 0 := by exact_mod_cast hr
    exact (zero_pow (by decide : (2 : ℕ) ≠ 0)).trans e.symm)

variable {r : ℤ}

lemma twoPoint_xRep (hr : r * (r + U) * (r + V) = 0) :
    (twoPoint r hr).xRep = ![(r : ℚ), 1] := rfl

lemma twoPoint_ne_zero (hr : r * (r + U) * (r + V) = 0) :
    twoPoint r hr ≠ 0 := by
  unfold twoPoint
  exact Affine.Point.some_ne_zero _

@[simp] lemma X_twoPoint (hr : r * (r + U) * (r + V) = 0) :
    X (twoPoint r hr) = r := by simp [twoPoint]

@[simp] lemma Z_twoPoint (hr : r * (r + U) * (r + V) = 0) :
    Z (twoPoint r hr) = 1 := by simp [twoPoint]

@[simp] lemma neg_twoPoint (hr : r * (r + U) * (r + V) = 0) :
    -twoPoint r hr = twoPoint r hr := by
  unfold twoPoint
  rw [Affine.Point.neg_some, Affine.Point.some.injEq]
  exact ⟨rfl, by simp [Affine.negY, E]⟩

@[simp] lemma double_twoPoint (hr : r * (r + U) * (r + V) = 0) :
    (2 : ℤ) • twoPoint r hr = 0 := by
  rw [two_zsmul, ← neg_eq_iff_add_eq_zero]
  exact neg_twoPoint hr

lemma odd_twoPoint (hr : r * (r + U) * (r + V) = 0) {m : ℤ} (hm : Odd m) :
    m • twoPoint r hr = twoPoint r hr := by
  exact actFixed hm (neg_twoPoint hr)

lemma eq_twoPoint_of_x {x y : ℚ} (h : (E U V).Nonsingular x y)
    (hr : r * (r + U) * (r + V) = 0) (hx : x = (r : ℚ)) :
    Affine.Point.some x y h = twoPoint r hr := by
  have ey := (equation (U := U) (V := V) x y).mp h.1
  have e : (r : ℚ) * ((r : ℚ) + U) * ((r : ℚ) + V) = 0 := by exact_mod_cast hr
  rw [hx, e] at ey
  unfold twoPoint
  rw [Affine.Point.some.injEq]
  exact ⟨hx, sq_eq_zero_iff.mp ey⟩

theorem integral_add_twoPoint (P : (E U V).Point) (hr : r * (r + U) * (r + V) = 0) :
    Z (P + twoPoint r hr) = 1 ↔ offset r P ≠ 0 ∧ offset r P ∣ derivative U V r :=
  translate_integral P hr (neg_twoPoint hr) (twoPoint_xRep hr)

theorem divisor_add_twoPoint (P : (E U V).Point) (hr : r * (r + U) * (r + V) = 0)
    (m : ℤ) (hm : Odd m) (h : Z (m • P + twoPoint r hr) = 1) :
    offset r P ≠ 0 ∧ offset r P ∣ derivative U V r :=
  translate_divisor P hr (neg_twoPoint hr) (twoPoint_xRep hr) m hm h

end IntegralRoot

def dPoint (U V : ℤ) [(E U V).IsElliptic] : Fin 4 → (E U V).Point :=
  ![0, twoPoint (U := U) (V := V) 0 (by simp),
       twoPoint (U := U) (V := V) (-U) (by simp),
       twoPoint (U := U) (V := V) (-V) (by simp)]

def dClass₀ (U V : ℤ) : Fin 4 → ℤ := ![1, U * V, -U, -V]

def dClass₁ (U V : ℤ) : Fin 4 → ℤ := ![1, U, -U * (V - U), -(V - U)]

lemma dTag_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
  (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) j

variable {U V : ℤ} [(E U V).IsElliptic]

@[simp] lemma double_dPoint (j : Fin 4) : (2 : ℤ) • dPoint U V j = 0 := by
  rcases dTag_cases j with rfl | rfl | rfl | rfl
  · change (2 : ℤ) • (0 : (E U V).Point) = 0
    rw [two_zsmul,zero_add]
  · exact double_twoPoint (U := U) (V := V) (r := 0) (by simp)
  · exact double_twoPoint (U := U) (V := V) (r := -U) (by simp)
  · exact double_twoPoint (U := U) (V := V) (r := -V) (by simp)

/-- Either an explicit tag applies, or all three ordinary factors are nonzero. -/
theorem dPoint_or_regular (P : (E U V).Point) :
    (∃ j, P = dPoint U V j) ∨
    ∃ (x y : ℚ) (h : (E U V).Nonsingular x y),
      P = Affine.Point.some x y h ∧ x ≠ 0 ∧ x + U ≠ 0 ∧ x + V ≠ 0 := by
  match P with
  | 0 => exact Or.inl ⟨0, rfl⟩
  | .some x y h =>
    by_cases hx : x = 0
    · refine Or.inl ⟨1, ?_⟩
      exact eq_twoPoint_of_x (r := 0) h (by simp) (by simpa using hx)
    by_cases hu : x + U = 0
    · refine Or.inl ⟨2, ?_⟩
      exact eq_twoPoint_of_x (r := -U) h (by simp)
        (by rw [Int.cast_neg]; linear_combination hu)
    by_cases hv : x + V = 0
    · refine Or.inl ⟨3, ?_⟩
      exact eq_twoPoint_of_x (r := -V) h (by simp)
        (by rw [Int.cast_neg]; linear_combination hv)
    exact Or.inr ⟨x, y, h, rfl, hx, hu, hv⟩

/-- The four tags exhaust the kernel of multiplication by two. -/
theorem double_zero_iff_dPoint (P : (E U V).Point) :
    (2 : ℤ) • P = 0 ↔ ∃ j, P = dPoint U V j := by
  constructor
  · intro hp
    rcases dPoint_or_regular P with h | ⟨x, y, h, e, hx, hu, hv⟩
    · exact h
    rw [e, two_zsmul, ← neg_eq_iff_add_eq_zero, Affine.Point.neg_some,
      Affine.Point.some.injEq] at hp
    have hy := hp.2
    simp only [Affine.negY, E, zero_mul, sub_zero] at hy
    have hy0 : y = 0 := by linear_combination (-1 / 2 : ℚ) * hy
    have hzero : x * (x + U) * (x + V) = 0 := by
      simpa [hy0] using ((equation (U := U) (V := V) x y).mp h.1).symm
    exact (mul_ne_zero (mul_ne_zero hx hu) hv hzero).elim
  · rintro ⟨j, rfl⟩
    exact double_dPoint j

/-- Exact representatives, before any square factors are removed. -/
theorem K_dPoint (pos : 0 < U) (lt : U < V) (j : Fin 4) :
    K (dPoint U V j) 0 = (dClass₀ U V j : ℚ) ∧
    K (dPoint U V j) 1 = (dClass₁ U V j : ℚ) := by
  have hu : (0 : ℚ) < U := by exact_mod_cast pos
  have huv : (U : ℚ) < V := by exact_mod_cast lt
  have h10 : -(U : ℚ) ≠ 0 := neg_ne_zero.mpr hu.ne'
  have h20 : -(V : ℚ) ≠ 0 := neg_ne_zero.mpr (hu.trans huv).ne'
  have h21 : -(V : ℚ) ≠ -(U : ℚ) := fun he => huv.ne' (neg_inj.mp he)
  rcases dTag_cases j with rfl | rfl | rfl | rfl
  · simp [dPoint, dClass₀, dClass₁]
  · change Kx U V ((0 : ℤ) : ℚ) 0 = ((U * V : ℤ) : ℚ) ∧
      Kx U V ((0 : ℤ) : ℚ) 1 = (U : ℚ)
    rw [Int.cast_zero, Kx_zero, Kx_one, if_pos rfl, if_neg h10.symm, Int.cast_mul, zero_add]
    exact ⟨rfl, rfl⟩
  · change Kx U V ((-U : ℤ) : ℚ) 0 = ((-U : ℤ) : ℚ) ∧
      Kx U V ((-U : ℤ) : ℚ) 1 = ((-U * (V - U) : ℤ) : ℚ)
    rw [Int.cast_neg, Kx_zero, Kx_one, if_neg h10, if_pos rfl]
    exact ⟨rfl, by push_cast; ring⟩
  · change Kx U V ((-V : ℤ) : ℚ) 0 = ((-V : ℤ) : ℚ) ∧
      Kx U V ((-V : ℤ) : ℚ) 1 = ((-(V - U) : ℤ) : ℚ)
    rw [Int.cast_neg, Kx_zero, Kx_one, if_neg h20, if_neg h21]
    exact ⟨rfl, by push_cast; ring⟩

end RudinEC
