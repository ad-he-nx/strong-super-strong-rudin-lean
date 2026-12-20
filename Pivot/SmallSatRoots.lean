module

public import Pivot.SmallSatTests
public import Pivot.SmallTranslate
public import Pivot.SmallKummerPair
public import Pivot.SmallGroup

@[expose] public section

/-!
# Divisibility and squareclasses of odd multiples

All group multipliers are integers. The action on each of the three
finite points fixed by negation is the identity for every odd multiplier.
At the middle root the derivative is negative. The integer test uses its
absolute value and `dvd_neg` accounts for the sign.
-/
set_option autoImplicit false
noncomputable section

namespace RudinEC.SmallSat
open WeierstrassCurve

variable {U V r m : ℤ}

lemma odd_fixed {A : Type*} [AddCommGroup A] {S : A} (hm : Odd m) (neg : -S = S) :
    m • S = S := by
  obtain ⟨k, e⟩ := hm
  have dbl : (2:ℤ) • S = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact neg
  rw [e, add_smul, one_smul, mul_comm (2:ℤ), mul_smul, dbl, smul_zero, zero_add]

lemma odd_translate {A : Type*} [AddCommGroup A] (P : A) {S : A}
    (hm : Odd m) (neg : -S = S) :
    m • (P + S) = m • P + S := by
  rw [smul_add, odd_fixed hm neg]

lemma actOddSub {A : Type*} [AddCommGroup A] (P : A) (k : ℤ) :
    (2*k+1) • P - P = (2 : ℤ) • (k • P) := by
  rw [add_smul, one_smul, add_sub_cancel_right, mul_smul]

section Roots
variable [(E U V).IsElliptic]

def rootPoint (r : ℤ) (hr : r*(r+U)*(r+V) = 0) : (E U V).Point :=
  .some (r:ℚ) 0 (by
    rw [nonsing]
    have e : (r:ℚ)*((r:ℚ)+U)*((r:ℚ)+V) = 0 := by exact_mod_cast hr
    rw [e, zero_pow (by decide : 2 ≠ 0)])

lemma root_neg (r : ℤ) (hr : r*(r+U)*(r+V) = 0) :
    -rootPoint r hr = rootPoint r hr := by
  unfold rootPoint
  rw [Affine.Point.neg_some, Affine.Point.some.injEq]
  exact ⟨rfl, by simp [Affine.negY, E]⟩

/-- Translate, pull integrality back through the multiplier, and translate back. -/
lemma through_root (P : (E U V).Point) (r : ℤ) (hr : r*(r+U)*(r+V) = 0)
    (hm : Odd m) (hd : derivative U V r ≠ 0)
    (target : offset r (m • P) ∣ derivative U V r) :
    offset r P ∣ derivative U V r := by
  let S := rootPoint r hr
  have neg : -S = S := root_neg r hr
  have hx : S.xRep = ![(r:ℚ),1] := rfl
  have nz : offset r (m • P) ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at target
    exact hd target
  have integral : Z (m • (P+S)) = 1 := by
    rw [odd_translate P hm neg]
    exact (translate_integral (m • P) hr neg hx).mpr ⟨nz, target⟩
  exact ((translate_integral P hr neg hx).mp (integral_of_multiple integral)).2

/-- Use roots 0, -U, -V in that order. The conclusion also applies
when the target is infinity, whose homogeneous pair is (1,0). -/
lemma divs_of_odd (hu : 0 < U) (hv : U < V) (P : (E U V).Point) (hm : Odd m)
    (target : Divides U V (X (m • P)) (Z (m • P))) :
    Divides U V (X P) (Z P) := by
  have vp := hu.trans hv
  have wp := sub_pos.mpr hv
  constructor
  · have d : derivative U V 0 = U*V := by unfold derivative; ring
    have h := through_root P 0 (by ring) hm
      (by rw [d]; exact (mul_pos hu vp).ne')
      (by rw [d]; simpa [offset] using target.first)
    rw [d] at h
    simpa [offset] using h
  · have d : derivative U V (-U) = -(U*(V-U)) := by unfold derivative; ring
    have h := through_root P (-U) (by ring) hm
      (by rw [d]; exact neg_ne_zero.mpr (mul_pos hu wp).ne')
      (by rw [d, dvd_neg]; simpa [offset] using target.middle)
    rw [d, dvd_neg] at h
    simpa [offset] using h
  · have d : derivative U V (-V) = V*(V-U) := by unfold derivative; ring
    have h := through_root P (-V) (by ring) hm
      (by rw [d]; exact (mul_pos vp wp).ne')
      (by rw [d]; simpa [offset] using target.last)
    rw [d] at h
    simpa [offset] using h

/-- The first point is the multiple. This orientation gives the weights
in the order appearing in the two integer tests. -/
lemma class_of_odd (hu : 0 < U) (hv : U < V) (P : (E U V).Point) (hm : Odd m) :
    ∀ i, IsSquare (K (m • P) i * K P i) := by
  apply (K_iff hu hv (m • P) P).mpr
  obtain ⟨k, e⟩ := hm
  exact ⟨k • P, by rw [e]; exact actOddSub P k⟩

end Roots

variable {P : (E U V).Point}

lemma finite_last (hp : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h => rfl

lemma finite_x (hp : P ≠ 0) : P.xRep 0 * (Z P : ℚ) = (X P : ℚ) := by
  obtain ⟨a, _, hx, hz⟩ := rep P
  rw [hz, hx, finite_last hp, mul_one, mul_comm]

lemma vec_of_integral (hz : Z P = 1) : P.xRep = ![(X P : ℚ), 1] := by
  have hp : P ≠ 0 := by intro e; rw [e, Z_zero] at hz; exact zero_ne_one hz
  have hx := finite_x hp
  rw [hz, Int.cast_one, mul_one] at hx
  rw [← hx]
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h => rfl

/-- A rational x square forces the reduced positive denominator to be square. -/
lemma square_Z (hp : P ≠ 0) (hs : IsSquare (K P 0)) : IsSquare (Z P) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have a : IsSquare x := by
      simpa [rootX] using
        (ordinary_square (U:=U) (V:=V) (x:=x) (i:=0) hs)
    rw [Z_some]
    exact Int.isSquare_natCast_iff.mpr (Rat.isSquare_iff.mp a).2

/-- A possibly weighted squareclass gives an integer square after
multiplication by the square denominator. If the ordinary difference
vanishes, its square property is automatic. -/
lemma square_shift (hp : P ≠ 0) (hz : IsSquare (Z P)) (a r : ℤ) (i : Fin 3)
    (hr : rootX U V i = -(r:ℚ)) (hs : IsSquare ((a:ℚ) * K P i)) :
    IsSquare (a * (X P + r * Z P)) := by
  have h : IsSquare ((a:ℚ) * (P.xRep 0 + (r:ℚ))) := by
    cases P with
    | zero => exact (hp rfl).elim
    | some x y h =>
      rw [K_some, Kx, hr, sub_neg_eq_add] at hs
      change IsSquare ((a:ℚ) * (x + (r:ℚ)))
      by_cases z : x + (r:ℚ) = 0
      · rw [z, mul_zero]
        exact ⟨0, (zero_mul _).symm⟩
      rwa [if_neg z] at hs
  have e := h.mul (Rat.isSquare_intCast_iff.mpr hz)
  rw [mul_assoc, add_mul, finite_x hp] at e
  apply Rat.isSquare_intCast_iff.mp
  simpa only [Int.cast_mul, Int.cast_add] using e

lemma weighted_three (hp : P ≠ 0) (hz : IsSquare (Z P)) (a b c : ℤ)
    (s₀ : IsSquare ((a:ℚ) * K P 0)) (s₁ : IsSquare ((b:ℚ) * K P 1))
    (s₂ : IsSquare ((c:ℚ) * K P 2)) :
    IsSquare (a * X P) ∧ IsSquare (b * (X P + U*Z P)) ∧
      IsSquare (c * (X P + V*Z P)) := by
  exact ⟨by simpa only [zero_mul, add_zero] using
      square_shift hp hz a 0 0 (by simp [rootX]) s₀,
    square_shift hp hz b U 1 rfl s₁, square_shift hp hz c V 2 rfl s₂⟩

lemma first_pos (hu : 0 < U) (hv : U < V) {a x z : ℤ} (ha : 0 < a)
    (divs : Divides U V x z) (h : IsSquare (a*x)) : 0 < x := by
  have nz : x ≠ 0 := by
    intro e
    have d := divs.first
    rw [e, zero_dvd_iff] at d
    exact (mul_pos hu (hu.trans hv)).ne' d
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h.nonneg ha) nz.symm

end RudinEC.SmallSat
