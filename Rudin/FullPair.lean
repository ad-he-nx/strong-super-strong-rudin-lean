/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Quadratic

@[expose] public section


namespace Rudin.Elliptic.Split
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (E : Split) {P Q : E.Pt}

theorem zero_den : (E.pack E.outer_zero).v = 0 := by simp [pack]

namespace Coord
variable {E} {p q r s : E.Coord}

theorem Relation.swap (h : Relation p q r s) : Relation p q s r := by
  constructor
  · rw [mul_comm s.v,mul_comm s.u]; exact h.prod
  · rw [mul_comm s.u r.v,mul_comm s.v r.u,add_comm,mul_comm s.u r.u]
    exact h.sum

theorem Relation.switch (h : Relation p q r s) : Relation q p r s := by
  have he : q.M p = p.M q := by unfold M; ring
  have hd : q.D p = -p.D q := by unfold D; ring
  have hs : q.S p = p.S q := by unfold S; ring
  constructor
  · rw [he,hd,neg_sq]; exact h.prod
  · rw [he,hs]; exact h.sum

theorem at_zero (p : E.Coord) : Relation p (E.pack E.outer_zero) p p := by
  constructor <;> unfold M <;> simp only [D,S,E.pack_zero,E.zero_den] <;> ring

theorem at_double (p : E.Coord) : Relation p p p.double (E.pack E.outer_zero) := by
  have h₁ : p.M p ^ 2 = p.f := by unfold M f F; ring
  have h₂ : p.S p = p.k := by unfold S k K; ring
  constructor
  · simp [D,E.zero_den,mul_comm]
  · rw [h₁,h₂,E.pack_zero,E.zero_den]
    linarith only [p.cross]

end Coord

theorem full_relation (hp : E.Outer P) (hq : E.Outer Q)
    (hr : E.Outer (P+Q)) (hs : E.Outer (P-Q)) :
    Coord.Relation (E.pack hp) (E.pack hq) (E.pack hr) (E.pack hs) := by
  by_cases h : Q = 0
  · subst Q
    simp only [add_zero,sub_zero] at hr hs ⊢
    exact (E.pack hp).at_zero
  by_cases h' : P = 0
  · subst P
    simp only [zero_add,zero_sub] at hr hs ⊢
    rw [E.pack_neg Q hq]
    exact (E.pack hq).at_zero.switch
  rcases eq_or_ne P Q with he|he
  · subst Q
    simp only [sub_self] at hs ⊢
    rw [E.pack_double hp]
    exact (E.pack hp).at_double
  by_cases he' : P = -Q
  · subst P
    simp only [neg_add_cancel,sub_eq_add_neg,←neg_add_rev] at hr hs ⊢
    rw [E.pack_neg Q hq,E.pack_neg _ (E.outer_double hq),E.pack_double hq]
    exact (E.pack hq).at_double.swap
  cases P with
  | zero => exact (h' rfl).elim
  | some x y hx =>
    cases Q with
    | zero => exact (h rfl).elim
    | some z w hz =>
      have hn : x ≠ z := fun a => ((Point.X_eq_iff (h₁:=hx) (h₂:=hz)).mp a).elim he he'
      exact E.packed_relation hx hz hn hp hq

end Rudin.Elliptic.Split
