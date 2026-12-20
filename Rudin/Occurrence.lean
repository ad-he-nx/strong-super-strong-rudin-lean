/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Frame
public import Rudin.EndpointCap

@[expose] public section


namespace Rudin.Elliptic

/-- An oriented occurrence. The signed dilation d may be negative. -/
structure Occurs (n : ℕ) (v : ℕ → ℕ) (p : Pattern) (i : ℕ) (d : ℤ) : Prop where
  start : i ≤ n
  scale : d ≠ 0
  fst : ∃ j, j ≤ n ∧ (v j:ℤ) = v i + p.a*d
  snd : ∃ j, j ≤ n ∧ (v j:ℤ) = v i + p.b*d
  last : ∃ j, j ≤ n ∧ (v j:ℤ) = v i + p.c*d

namespace Occurs
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i : ℕ} {d : ℤ}
  (o : Occurs n v p i d) (r : Rival n q a v)

theorem selected {l : ℤ} (r : Rival n q a v)
    (h : ∃ j, j ≤ n ∧ (v j:ℤ) = v i + l*d) :
    0 < (q*v i+a)+l*(q*d) ∧ IsSquare ((q*v i+a)+l*(q*d)) := by
  obtain ⟨j,hj,he⟩ := h
  have ha := r.positive
  have hq : 0 < q := by have := r.step; omega
  rw [show (q*v i+a)+l*(q*d) = q*v j+a by rw [he]; ring]
  exact ⟨by positivity,r.hit _ hj⟩

def frame (o : Occurs n v p i d) (r : Rival n q a v) : Frame p where
  V := q*v i+a
  t := q*d
  vp := by have := r.step; have := r.positive; positivity
  tn := mul_ne_zero (by have := r.step; omega) o.scale
  last := (selected r o.last).1
  sq₀ := r.hit i o.start
  sq₁ := (selected r o.fst).2
  sq₂ := (selected r o.snd).2
  sq₃ := (selected r o.last).2

theorem primitive (o : Occurs n v p i d) (r : Rival n q a v) :
    IsCoprime (o.frame r).V q := by
  obtain ⟨x,y,h⟩ := r.primitive
  change IsCoprime (q*v i+a) q
  exact ⟨x,y-x*v i,by linarith⟩

theorem recovers (o : Occurs n v p i d) (r : Rival n q a v) :
    (o.frame r).V*((o.frame r).z.u - p.base*(o.frame r).z.v) =
      p.scale*q*d*(o.frame r).z.v := by
  let f := o.frame r
  have he : f.z.u*f.V = f.U*f.z.v := p.E.reduce_cross f.up f.vp.le f.outer.le
  rw [f.U_eq,show f.t = q*d from rfl] at he
  change f.V*(f.z.u-p.base*f.z.v) = p.scale*q*d*f.z.v
  linarith only [he]

theorem divides (o : Occurs n v p i d) (r : Rival n q a v) :
    q ∣ (o.frame r).z.u - p.base*(o.frame r).z.v := by
  apply (o.primitive r).symm.dvd_of_dvd_mul_left
  rw [o.recovers r]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

theorem num_lower (o : Occurs n v p i d) (r : Rival n q a v) :
    q ≤ p.base*(o.frame r).z.u := by
  let f := o.frame r
  have hu := f.z.up
  have hv := f.z.vp
  have hb : 1 ≤ p.base := p.base_pos
  have he : f.z.u ≠ p.base*f.z.v := by
    intro he
    have hc : f.z.u*f.V = f.U*f.z.v := p.E.reduce_cross f.up f.vp.le f.outer.le
    rw [he] at hc hu
    have hv' : 0 < f.z.v := by
      by_contra! h
      rw [show f.z.v=0 by omega,mul_zero] at hu
      omega
    rw [f.U_eq] at hc
    exact (mul_ne_zero (mul_ne_zero p.scale_pos.ne' f.tn) hv'.ne') (by linarith only [hc])
  have hd : q ∣ f.z.u - p.base*f.z.v := o.divides r
  have hl : f.z.v ≤ f.z.u :=
    (le_mul_of_one_le_left hv (show 1 ≤ p.E.B from p.E.pos)).trans f.z.outer
  change q ≤ p.base*f.z.u
  rcases he.lt_or_gt with h|h
  · have hh := Int.le_of_dvd (neg_pos.mpr (sub_neg.mpr h)) (dvd_neg.mpr hd)
    linarith only [hh,hu,mul_le_mul_of_nonneg_left hl p.base_pos.le]
  · have hh := Int.le_of_dvd (sub_pos.mpr h) hd
    linarith only [hh,mul_nonneg p.base_pos.le hv,le_mul_of_one_le_left hu.le hb]

theorem num_upper (o : Occurs n v p i d) (r : Rival n q a v) :
    ∃ j, j ≤ v n ∧ (o.frame r).z.u ≤ p.base*(q*j+a) := by
  obtain ⟨j,hj,he⟩ := o.fst
  refine ⟨v j,r.le hj le_rfl,?_⟩
  let f := o.frame r
  have hu : f.U = p.base*(q*v j+a) := by
    change p.base*(q*v i+a+p.a*(q*d)) = _
    rw [he]
    ring
  rw [← hu]
  have hc : f.z.u * (Int.gcd f.U f.V:ℤ) = f.U := p.E.reduce_num f.up f.vp.le f.outer.le
  exact Int.le_of_dvd f.up ⟨_,hc.symm⟩

end Occurs
end Rudin.Elliptic
