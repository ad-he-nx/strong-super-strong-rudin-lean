module

public import Pivot.SmallSatRoots
public import Pivot.SmallQuartet

@[expose] public section

/-!
# The distinguished quartet point is saturated under the finite test

This is the integral-abscissa criterion from the split quartet descent.
It uses all three shifted products, including the shift by V.
-/
set_option autoImplicit false
noncomputable section

namespace RudinEC.Quad
open WeierstrassCurve RudinEC.SmallSat

variable (F : Quad)

lemma sat_T_pair : X F.T = F.B ∧ Z F.T = 1 := by
  simp [T, Rat.num_intCast, Rat.den_intCast]

/-- T and all three translates are integral. The positive quotients
are (d-c)(d-b), (d-c)(c-b) and (d-b)(c-b) in this order. -/
lemma sat_T_divs : Divides F.u F.v (X F.T) (Z F.T) := by
  rw [F.sat_T_pair.1, F.sat_T_pair.2]
  refine ⟨⟨(F.d-F.c)*(F.d-F.b), ?_⟩, ⟨(F.d-F.c)*(F.c-F.b), ?_⟩,
    ⟨(F.d-F.b)*(F.c-F.b), ?_⟩⟩
  all_goals unfold B u v
  all_goals ring

lemma sat_T_weights :
    K F.T 0 = (F.B:ℚ) ∧ K F.T 1 = ((F.b*F.d : ℤ):ℚ) ∧
    K F.T 2 = ((F.c*F.d : ℤ):ℚ) := by
  have p : 0 < (F.B:ℚ) := by exact_mod_cast F.Bpos
  have a : 0 < (F.u:ℚ) := by exact_mod_cast F.upos
  have b : 0 < (F.v:ℚ) := by exact_mod_cast F.upos.trans F.ult
  have h₁ : (F.B:ℚ) ≠ -(F.u:ℚ) := ne_of_gt ((neg_lt_zero.mpr a).trans p)
  have h₂ : (F.B:ℚ) ≠ -(F.v:ℚ) := ne_of_gt ((neg_lt_zero.mpr b).trans p)
  refine ⟨?_, ?_, ?_⟩
  · simp only [T, K_some, Kx_zero, if_neg p.ne']
  · simp only [T, K_some, Kx_one, if_neg h₁]
    unfold B u
    push_cast
    ring
  · simp only [T, K_some, Kx_two, if_neg h₂]
    unfold B v
    push_cast
    ring

/-- The signed integer multiplier may be negative. Its parity controls
the classes and the translates independently of its sign. -/
theorem saturated_of_check (cert : satCheck F.b F.c F.d F.u F.v = true) :
    RudinDescent.saturated F.T := by
  intro m P hm eq
  have hz : Z P = 1 := integral_of_multiple (m:=m)
    (by rw [eq]; exact F.sat_T_pair.2)
  have hp : P ≠ 0 := by intro e; rw [e, Z_zero] at hz; exact zero_ne_one hz
  have hs : IsSquare (Z P) := by rw [hz]; exact IsSquare.one
  have ds := divs_of_odd F.upos F.ult P hm (by rw [eq]; exact F.sat_T_divs)
  have k (i : Fin 3) : IsSquare (K F.T i * K P i) := by
    have h := class_of_odd F.upos F.ult P hm i
    rwa [eq] at h
  obtain ⟨a, b, c⟩ := F.sat_T_weights
  obtain ⟨s₀, s₁, s₂⟩ := weighted_three hp hs F.B (F.b*F.d) (F.c*F.d)
    (by rw [← a]; exact k 0) (by rw [← b]; exact k 1) (by rw [← c]; exact k 2)
  have pos := first_pos F.upos F.ult F.Bpos ds s₀
  rw [hz] at ds
  have xx : X P = F.B := satCheck_sound F.upos F.ult cert pos ds s₀
    (by simpa only [hz, mul_one] using s₁) (by simpa only [hz, mul_one] using s₂)
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  rw [vec_of_integral hz, xx, F.Tx]

end RudinEC.Quad
