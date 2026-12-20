module

public import Pivot.SmallTwoPoints
public import Pivot.SmallGroup
public import Pivot.SmallQuartet
public import Pivot.SmallHeightRat

@[expose] public section

/-!
# From eight pairs of classes to the descent representatives

The hypothesis concerns finite points outside the three roots. The explicit
integer coordinates are the products before removal of square factors in
the split descent. Their Kummer comparison takes place in the rationals.
No coordinate formula for a sum with the quartet point is needed.
-/

set_option autoImplicit false
noncomputable section

namespace RudinEC
open WeierstrassCurve

/-- The optional extra factor M is b*c in the quartet application. -/
def class₀ (U V M : ℤ) (j : Fin 4) (t : Bool) : ℤ :=
  dClass₀ U V j * (if t then M else 1)

/-- The optional extra factor N is b*d in the quartet application. -/
def class₁ (U V N : ℤ) (j : Fin 4) (t : Bool) : ℤ :=
  dClass₁ U V j * (if t then N else 1)

/-- The only class-cover hypothesis. Both coordinates must use the same tag
and the same bit. -/
def ClassCover (U V M N : ℤ) : Prop :=
  ∀ x y : ℚ, (E U V).Nonsingular x y →
    x ≠ 0 → x + U ≠ 0 → x + V ≠ 0 →
    ∃ (j : Fin 4) (t : Bool),
      IsSquare (x * (class₀ U V M j t : ℚ)) ∧
      IsSquare ((x + U) * (class₁ U V N j t : ℚ))

section General
variable {U V M N : ℤ}

/-- A signed integer comparison can be used before dividing by a square
denominator. No squarefree-normalization algorithm is assumed. -/
lemma class_square_of_scaled {x : ℚ} {a c r w : ℤ} (hw : w ≠ 0)
    (form : x * (w : ℚ)^2 = (a : ℚ) * (r : ℚ)^2) (test : IsSquare (a * c)) :
    IsSquare (x * (c : ℚ)) := by
  obtain ⟨z, hz⟩ := test
  have e : (a : ℚ) * c = (z : ℚ) * z := by exact_mod_cast hz
  have h : IsSquare (x * (c : ℚ) * (w : ℚ)^2) := by
    refine ⟨(z : ℚ) * r, ?_⟩
    linear_combination (c : ℚ) * form + (r : ℚ)^2 * e
  have hn : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hd := h.div (IsSquare.sq (w : ℚ))
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)] at hd
  exact hd

/-- Optional input for a table certifying products of signed integer
classes. The table still has to cover every indicated rational solution. -/
theorem ClassCover.of_scaled
    (cert : ∀ x y : ℚ, y^2 = x * (x + U) * (x + V) →
      x ≠ 0 → x + U ≠ 0 → x + V ≠ 0 →
      ∃ (a b r s w : ℤ) (j : Fin 4) (t : Bool),
        w ≠ 0 ∧ x * (w : ℚ)^2 = (a : ℚ) * (r : ℚ)^2 ∧
        (x + U) * (w : ℚ)^2 = (b : ℚ) * (s : ℚ)^2 ∧
        IsSquare (a * class₀ U V M j t) ∧ IsSquare (b * class₁ U V N j t)) :
    ClassCover U V M N := by
  intro x y h hx hu hv
  obtain ⟨a, b, r, s, w, j, t, hw, ha, hb, c₀, c₁⟩ :=
    cert x y ((equation (U := U) (V := V) x y).mp h.1) hx hu hv
  exact ⟨j, t, class_square_of_scaled hw ha c₀, class_square_of_scaled hw hb c₁⟩

/-- Move a comparison through addition by multiplying by its square ratio. -/
lemma K_add_square (pos : 0 < U) (lt : U < V) (P D R : (E U V).Point) (i : Fin 3)
    (h : IsSquare (K P i * (K D i * K R i))) :
    IsSquare (K P i * K (D + R) i) := by
  have hn := mul_ne_zero (K_ne_zero pos lt D i) (K_ne_zero pos lt R i)
  have e := h.mul (K_add_div pos lt D R i)
  rw [← mul_div_assoc, mul_right_comm (K P i) (K D i * K R i) (K (D + R) i),
    mul_div_cancel_right₀ _ hn] at e
  exact e

variable [(E U V).IsElliptic]

def repPoint (T : (E U V).Point) (j : Fin 4) (t : Bool) : (E U V).Point :=
  dPoint U V j + (if t then T else 0)

lemma repPoint_double (T : (E U V).Point) (j : Fin 4) (t : Bool) :
    (2 : ℤ) • repPoint T j t = (2 * (if t then 1 else 0) : ℤ) • T := by
  cases t
  · change (2 : ℤ) • (dPoint U V j + 0) = (2 * 0 : ℤ) • T
    rw [add_zero, double_dPoint, mul_zero, actZero]
  · change (2 : ℤ) • (dPoint U V j + T) = (2 * 1 : ℤ) • T
    rw [actAdd, double_dPoint, zero_add, mul_one]

/-- A single bound works for all eight points, even for an arbitrary function. -/
lemma repPoint_bound (T : (E U V).Point) (h : (E U V).Point → ℝ) :
    ∃ B : ℝ, ∀ (j : Fin 4) (t : Bool), h (repPoint T j t) ≤ B := by
  let f (j : Fin 4) := max (h (repPoint T j false)) (h (repPoint T j true))
  refine ⟨max (max (f 0) (f 1)) (max (f 2) (f 3)), ?_⟩
  intro j t
  have hb : h (repPoint T j t) ≤ f j := by
    cases t
    · exact le_max_left ..
    · exact le_max_right ..
  refine le_trans hb ?_
  rcases dTag_cases j with rfl | rfl | rfl | rfl
  · exact le_trans (le_max_left (f 0) (f 1)) (le_max_left ..)
  · exact le_trans (le_max_right (f 0) (f 1)) (le_max_left ..)
  · exact le_trans (le_max_left (f 2) (f 3)) (le_max_right ..)
  · exact le_trans (le_max_right (f 2) (f 3)) (le_max_right ..)

/-- The pair of products detects the appropriate coset without evaluating any
coordinates of the sum. -/
theorem sub_repPoint (pos : 0 < U) (lt : U < V) (T : (E U V).Point)
    (k₀ : K T 0 = (M : ℚ)) (k₁ : K T 1 = (N : ℚ))
    (P : (E U V).Point) (j : Fin 4) (t : Bool)
    (h₀ : IsSquare (K P 0 * (class₀ U V M j t : ℚ)))
    (h₁ : IsSquare (K P 1 * (class₁ U V N j t : ℚ))) :
    ∃ Y : (E U V).Point, P - repPoint T j t = (2 : ℤ) • Y := by
  obtain ⟨d₀, d₁⟩ := K_dPoint pos lt j
  apply (K_pair_iff pos lt P (repPoint T j t)).mp
  unfold repPoint
  constructor
  · apply K_add_square pos lt P (dPoint U V j) (if t then T else 0) 0
    have e : K (dPoint U V j) 0 * K (if t then T else 0) 0 = (class₀ U V M j t : ℚ) := by
      cases t <;> simp [class₀, d₀, k₀]
    rw [e]
    exact h₀
  · apply K_add_square pos lt P (dPoint U V j) (if t then T else 0) 1
    have e : K (dPoint U V j) 1 * K (if t then T else 0) 1 = (class₁ U V N j t : ℚ) := by
      cases t <;> simp [class₁, d₁, k₁]
    rw [e]
    exact h₁

/-- At infinity and the roots choose the point itself and Y = 0. -/
theorem ClassCover.all_points (cover : ClassCover U V M N) (pos : 0 < U) (lt : U < V)
    (T : (E U V).Point) (k₀ : K T 0 = (M : ℚ)) (k₁ : K T 1 = (N : ℚ))
    (P : (E U V).Point) :
    ∃ (j : Fin 4) (t : Bool) (Y : (E U V).Point), P - repPoint T j t = (2 : ℤ) • Y := by
  rcases dPoint_or_regular P with ⟨j, hj⟩ | ⟨x, y, h, he, hx, hu, hv⟩
  · exact ⟨j, false, 0, by simp [hj, repPoint, two_zsmul]⟩
  obtain ⟨j, t, h₀, h₁⟩ := cover x y h hx hu hv
  have hnu : x ≠ -(U : ℚ) := fun e => hu (by rw [e, neg_add_cancel])
  refine ⟨j, t, ?_⟩
  rw [he]
  apply sub_repPoint pos lt T k₀ k₁ _ j t
  · rw [K_some, Kx_zero, if_neg hx]
    exact h₀
  · rw [K_some, Kx_one, if_neg hnu]
    exact h₁

theorem ClassCover.representatives (cover : ClassCover U V M N)
    (pos : 0 < U) (lt : U < V) (T : (E U V).Point)
    (k₀ : K T 0 = (M : ℚ)) (k₁ : K T 1 = (N : ℚ))
    (h : (E U V).Point → ℝ) : RudinDescent.representatives h T := by
  obtain ⟨B, bound⟩ := repPoint_bound T h
  refine ⟨B, ?_⟩
  intro P
  obtain ⟨j, t, Y, hY⟩ := cover.all_points pos lt T k₀ k₁ P
  exact ⟨repPoint T j t, Y, (if t then 1 else 0), hY, repPoint_double T j t, bound j t⟩

end General

namespace Quad
variable (F : Quad)

theorem K_T : K F.T 0 = (F.B : ℚ) ∧ K F.T 1 = ((F.b * F.d : ℤ) : ℚ) := by
  have hb : (0 : ℚ) < F.B := by exact_mod_cast F.Bpos
  have hu : (0 : ℚ) < F.u := by exact_mod_cast F.upos
  have hn : (F.B : ℚ) ≠ -(F.u : ℚ) := ne_of_gt (by linarith only [hb, hu])
  unfold T
  constructor
  · rw [K_some, Kx_zero, if_neg hb.ne']
  · rw [K_some, Kx_one, if_neg hn]
    unfold B u
    push_cast
    ring

/-- The explicit class-cover input supplies the representatives required by
the descent for the marked quartet. -/
theorem representatives_of_classes (cover : ClassCover F.u F.v F.B (F.b * F.d)) :
    RudinDescent.representatives ht F.T :=
  cover.representatives F.upos F.ult F.T F.K_T.1 F.K_T.2 ht

end Quad
end RudinEC
