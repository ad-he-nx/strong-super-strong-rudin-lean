/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FullPair

@[expose] public section


/-! No reduction hypotheses. The reduced denominator of the shifted
coordinate divides that of every multiple, with denominator zero at
infinity. This also covers bad primes. -/
namespace Rudin.Elliptic.Split

namespace Coord
variable {E : Split} {p q r s : E.Coord}

theorem cop_M (h : p.v ∣ q.v) : IsCoprime p.v (p.M q) := by
  have hh := p.cop.symm.mul_right (q.cop.symm.of_isCoprime_of_dvd_left h)
  obtain ⟨a,b,he⟩ := hh
  exact ⟨a+b*E.B*E.C*q.v,b,by unfold M; linarith only [he]⟩

theorem denom (h : Relation p q r s) (hq : p.v ∣ q.v) (hs : p.v ∣ s.v) : p.v ∣ r.v := by
  have hd : p.v ∣ p.S q := by
    obtain ⟨a,ha⟩ := hq
    unfold S
    rw [ha]
    exact ⟨2*(p.u*a+q.u)*(p.u*q.u+E.B*E.C*p.v*(p.v*a))-
      4*(E.B+E.C)*p.u*q.u*(p.v*a),by ring⟩
  have he : p.v ∣ r.u*s.v+r.v*s.u := by
    apply (show IsCoprime p.v (p.M q ^ 2) from (cop_M hq).pow_right).dvd_of_dvd_mul_left
    rw [h.sum]
    exact dvd_mul_of_dvd_left hd _
  have hx : p.v ∣ r.v*s.u := by
    simpa using dvd_sub he (dvd_mul_of_dvd_right hs r.u)
  exact (s.cop.symm.of_isCoprime_of_dvd_left hs).dvd_of_dvd_mul_right hx

end Coord

variable (E : Split) {P : E.Pt}

theorem denom_mul (hp : E.Outer P) (k : ℕ) :
    (E.pack hp).v ∣ (E.pack (E.outer_mul hp k)).v := by
  induction k using Nat.twoStepInduction with
  | zero => simp [E.zero_den]
  | one => simp
  | more k ih ih' =>
    have hq := E.outer_mul hp (k+1)
    have h := E.full_relation hp hq (E.outer_add hp hq) (E.outer_sub hp hq)
    have hs : P-(k+1) • P = -(k • P) := by rw [succ_nsmul]; abel
    have hr : P+(k+1) • P = (k+2) • P := by rw [succ_nsmul P (k+1)]; abel
    simp only [hs,hr] at h
    rw [E.pack_neg _ (E.outer_mul hp k)] at h
    exact Coord.denom h ih' ih

theorem integral_parent (hp : E.Outer P) {k : ℕ} (h : (E.pack (E.outer_mul hp k)).v = 1) :
    (E.pack hp).v = 1 := Int.eq_one_of_dvd_one (E.pack hp).vp (h ▸ E.denom_mul hp k)

theorem integer_iff (hp : E.Outer P) :
    (E.pack hp).v = 1 ↔ ∃ z : ℤ, P.xRep = ![(z:ℚ),1] := by
  constructor
  · intro he
    cases P with
    | zero =>
      have hz : (WeierstrassCurve.Affine.Point.zero : E.Pt) = 0 := rfl
      simp only [hz] at hp he
      rw [E.zero_den] at he
      contradiction
    | some x y h =>
      have hc := E.pack_finite hp (WeierstrassCurve.Affine.Point.xRep_some h)
      rw [he,Int.cast_one,mul_one] at hc
      exact ⟨_,by rw [hc]; rfl⟩
  · rintro ⟨z,hz⟩
    have he := E.pack_finite hp hz
    have hd : (E.pack hp).v ∣ (E.pack hp).u := ⟨z,by rw [mul_comm]; exact_mod_cast he⟩
    have h := (E.pack hp).cop.isUnit_of_dvd' hd dvd_rfl
    have := (E.pack hp).vp
    rcases Int.isUnit_iff.mp h with h|h <;> omega

end Rudin.Elliptic.Split
