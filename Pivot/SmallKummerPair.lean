module

public import Pivot.SmallKummer

@[expose] public section

/-!
# Two-coordinate version of the split Kummer criterion

The two-coordinate convention of Kravatskiy's rank-window notes discards
the final coordinate only after replacing the vanishing factor at a root.
-/

set_option autoImplicit false
noncomputable section

namespace RudinEC
open WeierstrassCurve

variable {U V : ℤ}

lemma Kx_zero (x : ℚ) : Kx U V x 0 = if x = 0 then (U : ℚ) * V else x := by
  simp [Kx_eq, rootX, rootD]

lemma Kx_one (x : ℚ) :
    Kx U V x 1 = if x = -(U : ℚ) then (U : ℚ) * ((U : ℚ) - V) else x + U := by
  simp [Kx_eq, rootX, rootD]

lemma Kx_two (x : ℚ) :
    Kx U V x 2 = if x = -(V : ℚ) then (V : ℚ) * ((V : ℚ) - U) else x + V := by
  simp [Kx_eq, rootX, rootD]

/-- The three classes have square product, including at each root. -/
theorem K_product (pos : 0 < U) (lt : U < V) (P : (E U V).Point) :
    IsSquare (K P 0 * K P 1 * K P 2) := by
  match P with
  | 0 => simp [← Affine.Point.zero_def]
  | .some x y h =>
    have hu : (0 : ℚ) < U := by exact_mod_cast pos
    have huv : (U : ℚ) < V := by exact_mod_cast lt
    have hv := hu.trans huv
    simp only [K_some, Kx_zero, Kx_one, Kx_two]
    by_cases hz : x = 0
    · have h1 : x ≠ -(U : ℚ) := by rw [hz]; exact (neg_ne_zero.mpr hu.ne').symm
      have h2 : x ≠ -(V : ℚ) := by rw [hz]; exact (neg_ne_zero.mpr hv.ne').symm
      rw [if_pos hz, if_neg h1, if_neg h2, hz]
      exact ⟨(U : ℚ) * V, by ring⟩
    rw [if_neg hz]
    by_cases h1 : x = -(U : ℚ)
    · have h2 : x ≠ -(V : ℚ) := fun he => huv.ne (neg_inj.mp (h1.symm.trans he))
      rw [if_pos h1, if_neg h2, h1]
      exact ⟨(U : ℚ) * ((U : ℚ) - V), by ring⟩
    rw [if_neg h1]
    by_cases h2 : x = -(V : ℚ)
    · rw [if_pos h2, h2]
      exact ⟨(V : ℚ) * ((V : ℚ) - U), by ring⟩
    rw [if_neg h2, ← (equation (U := U) (V := V) x y).mp h.1]
    exact IsSquare.sq y

/-- Comparing the first two coordinates suffices. -/
theorem K_pair_iff [(E U V).IsElliptic] (pos : 0 < U) (lt : U < V)
    (P Q : (E U V).Point) :
    (IsSquare (K P 0 * K Q 0) ∧ IsSquare (K P 1 * K Q 1)) ↔
    ∃ Y : (E U V).Point, P - Q = (2 : ℤ) • Y := by
  rw [← K_iff pos lt P Q]
  constructor
  · rintro ⟨h0,h1⟩ i
    have h : IsSquare ((K P 0 * K Q 0) * (K P 1 * K Q 1) * (K P 2 * K Q 2)) := by
      rw [show (K P 0 * K Q 0) * (K P 1 * K Q 1) * (K P 2 * K Q 2) =
        (K P 0 * K P 1 * K P 2) * (K Q 0 * K Q 1 * K Q 2) by ring]
      exact (K_product pos lt P).mul (K_product pos lt Q)
    have hn (j : Fin 3) := mul_ne_zero (K_ne_zero pos lt P j) (K_ne_zero pos lt Q j)
    have h2 := h.div (h0.mul h1)
    rw [mul_div_cancel_left₀ _ (mul_ne_zero (hn 0) (hn 1))] at h2
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 from
      (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i) with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · exact fun h => ⟨h 0, h 1⟩

end RudinEC
