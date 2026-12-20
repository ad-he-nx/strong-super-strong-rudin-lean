/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.DupHeight

@[expose] public section


/-! The two cross-multiplied identities for a sum and difference
suffice for a one-sided parallelogram inequality. -/
namespace Rudin.Elliptic.Split.Coord
open Real
variable {E : Split}

def M (p q : E.Coord) := p.u*q.u-E.B*E.C*(p.v*q.v)
def D (p q : E.Coord) := p.u*q.v-p.v*q.u
def S (p q : E.Coord) :=
  2*(p.u*q.v+p.v*q.u)*(p.u*q.u+E.B*E.C*p.v*q.v)-4*(E.B+E.C)*p.u*q.u*p.v*q.v

structure Relation (p q r s : E.Coord) : Prop where
  prod : M p q ^ 2*(r.v*s.v) = D p q ^ 2*(r.u*s.u)
  sum : M p q ^ 2*(r.u*s.v+r.v*s.u) = S p q*(r.u*s.u)

private theorem cancel_pair {d f x y : ℤ} (hc : IsCoprime x y) (hx : d ∣ f*x)
    (hy : d ∣ f*y) : d ∣ f := by
  obtain ⟨a,b,he⟩ := hc
  have hh : f = f*x*a + f*y*b := by linarith only [congrArg (fun z => f*z) he]
  exact hh.symm ▸ (dvd_add (dvd_mul_of_dvd_left hx a) (dvd_mul_of_dvd_left hy b))

private theorem side {d f x y u v : ℤ} (hu : IsCoprime u v)
    (hp : d ∣ f*(y*v)) (hs : d ∣ f*(x*v+y*u)) : d ∣ f*y^2 := by
  apply cancel_pair hu
  · rw [show f*y^2*u = f*(x*v+y*u)*y-f*(y*v)*x by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_left hp _)
  · rw [show f*y^2*v = f*(y*v)*y by ring]
    exact dvd_mul_of_dvd_left hp _

theorem primitive_pair {f : ℤ} (r s : E.Coord)
    (hp : r.u*s.u ∣ f*(r.v*s.v)) (hs : r.u*s.u ∣ f*(r.u*s.v+r.v*s.u)) :
    r.u*s.u ∣ f := by
  have h₁ := side s.cop hp hs
  have h₂ := side (d:=r.u*s.u) (f:=f) (x:=s.u) (y:=s.v) r.cop
    (by rwa [mul_comm s.v]) (by rwa [mul_comm s.u,mul_comm s.v,add_comm])
  apply cancel_pair (show IsCoprime s.u (s.v^2) from s.cop.pow_right) _ h₂
  apply cancel_pair (show IsCoprime r.u (r.v^2) from r.cop.pow_right)
  · rw [show f*s.u*r.u = r.u*s.u*f by ring]
    exact dvd_mul_right _ _
  · rw [show f*s.u*r.v^2 = f*r.v^2*s.u by ring]
    exact dvd_mul_of_dvd_left h₁ _

variable {p q r s : E.Coord}

theorem Relation.dvd (h : Relation p q r s) : r.u*s.u ∣ M p q ^ 2 := by
  apply primitive_pair
  · rw [h.prod]; exact dvd_mul_left _ _
  · rw [h.sum]; exact dvd_mul_left _ _

theorem M_pos (p q : E.Coord) : 0 < M p q := by
  have hc : E.C*q.v < q.u := by
    rcases q.vp.eq_or_lt with he|hl
    · rw [←he,mul_zero]; exact q.up
    · exact (mul_lt_mul_of_pos_right E.large hl).trans_le q.outer
  have hp := mul_le_mul_of_nonneg_right p.outer (mul_nonneg E.small.le q.vp)
  unfold M
  linarith only [hp,mul_lt_mul_of_pos_left hc p.up]

theorem Relation.upper (h : Relation p q r s) :
    r.h+s.h ≤ 2*p.h+2*q.h := by
  have he := Int.le_of_dvd (pow_pos (M_pos p q) 2) h.dvd
  have hh : M p q ≤ p.u*q.u :=
    sub_le_self _ (mul_nonneg (mul_pos E.pos E.small).le (mul_nonneg p.vp q.vp))
  have hl := he.trans (pow_le_pow_left₀ (M_pos p q).le hh 2)
  have hc := log_le_log (mul_pos r.hp s.hp)
    (by exact_mod_cast hl : (r.u:ℝ)*s.u ≤ ((p.u:ℝ)*q.u)^2)
  rw [log_mul r.hp.ne' s.hp.ne',log_pow,log_mul p.hp.ne' q.hp.ne'] at hc
  norm_num only [Nat.cast_ofNat] at hc
  unfold Coord.h
  linarith only [hc]

end Rudin.Elliptic.Split.Coord
