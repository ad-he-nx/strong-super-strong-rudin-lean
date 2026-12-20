/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.CurvePack

@[expose] public section


namespace Rudin.Elliptic.Split
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (E : Split)

set_option maxHeartbeats 800000 in
private theorem relation_of_cross {p q r s : E.Coord} {x z u v : ℚ}
    (hp : (p.u:ℚ) = x*p.v) (hq : (q.u:ℚ) = z*q.v)
    (hr : (r.u:ℚ) = u*r.v) (hs : (s.u:ℚ) = v*s.v)
    (hprod : u*v*(x-z)^2 = (x*z-E.B*E.C)^2)
    (hsum : (u+v)*(x-z)^2 = 2*E.T x z) : Coord.Relation p q r s := by
  have hm : (p.M q:ℚ) = (x*z-E.B*E.C)*(p.v*q.v:ℚ) := by
    unfold Coord.M
    push_cast
    rw [hp,hq]
    ring
  have hd : (p.D q:ℚ) = (x-z)*(p.v*q.v:ℚ) := by
    unfold Coord.D
    push_cast
    rw [hp,hq]
    ring
  have he : (p.S q:ℚ) = (u+v)*(x-z)^2*(p.v*q.v:ℚ)^2 := by
    rw [hsum]
    unfold Coord.S T
    push_cast
    rw [hp,hq]
    ring
  constructor
  · apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [hm,hd,hr,hs,mul_pow,← hprod]
    ring
  · apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [he,hm,hr,hs,mul_pow,← hprod]
    ring

theorem packed_relation {x y z w : ℚ} (hx : E.curve.Nonsingular x y)
    (hz : E.curve.Nonsingular z w) (hne : x ≠ z)
    (hp : E.Outer (some x y hx)) (hq : E.Outer (some z w hz)) :
    Coord.Relation (E.pack hp) (E.pack hq) (E.pack (E.outer_add hp hq)) (E.pack (E.outer_sub hp hq)) :=
  E.relation_of_cross (E.pack_finite hp (xRep_some hx)) (E.pack_finite hq (xRep_some hz))
    (E.pack_finite _ (E.chord_add hx hz hne)) (E.pack_finite _ (E.chord_sub hx hz hne))
    (E.chord_prod hx hz hne) (E.chord_sum _ _ _ _ hne)

noncomputable section
open scoped Classical

def ht (P : E.Pt) : ℝ := if h : E.Outer P then (E.pack h).h else 0
def height (P : E.Pt) : ℝ := if h : E.Outer P then (E.pack h).canonical else 0

variable {P Q : E.Pt}

theorem ht_pack (h : E.Outer P) : E.ht P = (E.pack h).h := by rw [ht,dite_eq_left h]
theorem height_pack (h : E.Outer P) : E.height P = (E.pack h).canonical := by rw [height,dite_eq_left h]
@[simp] theorem ht_zero : E.ht 0 = 0 := by rw [E.ht_pack E.outer_zero,Coord.h,E.pack_zero]; simp
@[simp] theorem ht_neg (P : E.Pt) : E.ht (-P) = E.ht P := by
  by_cases hp : E.Outer P
  · rw [E.ht_pack ((E.outer_neg P).mpr hp),E.ht_pack hp,E.pack_neg P hp]
  · simp [ht,hp]

theorem ht_double (h : E.Outer P) : E.ht (P+P) ≤ 4*E.ht P := by
  rw [E.ht_pack (E.outer_double h),E.ht_pack h,E.pack_double h]
  exact (E.pack h).h_double.2

theorem ht_pair (hp : E.Outer P) (hq : E.Outer Q) :
    E.ht (P+Q)+E.ht (P-Q) ≤ 2*E.ht P+2*E.ht Q := by
  have h₀ : (Point.zero : E.Pt) = 0 := rfl
  cases P with
  | zero => rw [h₀]; simp; linarith
  | some x y hx =>
    cases Q with
    | zero => rw [h₀]; simp; linarith
    | some z w hz =>
      rcases eq_or_ne x z with he|hne
      · rcases (X_eq_iff (h₁:=hx) (h₂:=hz)).mp he with he|he
        · rw [he,sub_self,ht_zero]
          linarith only [E.ht_double hq]
        · rw [he,neg_add_cancel,sub_eq_add_neg,←neg_add_rev,ht_zero,ht_neg,ht_neg]
          linarith only [E.ht_double hq]
      rw [E.ht_pack (E.outer_add hp hq),E.ht_pack (E.outer_sub hp hq),E.ht_pack hp,E.ht_pack hq]
      exact (E.packed_relation hx hz hne hp hq).upper

end
end Rudin.Elliptic.Split
