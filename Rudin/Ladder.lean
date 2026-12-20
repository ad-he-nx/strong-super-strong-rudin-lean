/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FullPair

@[expose] public section


/-! Division-free scalar multiplication on the shifted abscissa.
Only projective proportionality is needed for a sieve. A common factor
of zero after reduction gives no exclusion, which is safe at any modulus. -/
namespace Rudin.Elliptic.Ladder
variable {R : Type*} [CommRing R]

def twice (B C : R) (x : R × R) :=
  ((x.1^2-B*C*x.2^2)^2,4*x.1*x.2*(x.1-C*x.2)*(x.1-B*x.2))

def plus (B C : R) (x y d : R × R) :=
  ((x.1*y.1-B*C*(x.2*y.2))^2*d.2,(x.1*y.2-x.2*y.1)^2*d.1)

def pair (B C : R) (g : R × R) (k : ℕ) : (R × R) × R × R :=
  if k = 0 then ((1,0),g) else
  let xy := pair B C g (k/2)
  let t := plus B C xy.1 xy.2 g
  if k % 2 = 0 then (twice B C xy.1,t) else (t,twice B C xy.2)
termination_by k
decreasing_by omega

def map {T : Type*} [CommRing T] (f : R →+* T) (x : R × R) := (f x.1,f x.2)

variable {T : Type*} [CommRing T] (f : R →+* T) (B C : R) (g : R × R)

@[simp] theorem map_twice (x : R × R) :
    map f (twice B C x) = twice (f B) (f C) (map f x) := by simp [map,twice,map_ofNat]

@[simp] theorem map_plus (x y d : R × R) :
    map f (plus B C x y d) = plus (f B) (f C) (map f x) (map f y) (map f d) := by
  simp [map,plus]

theorem map_pair (k : ℕ) :
    (map f (pair B C g k).1,map f (pair B C g k).2) = pair (f B) (f C) (map f g) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    conv_lhs => unfold pair
    conv_rhs => unfold pair
    by_cases h : k = 0
    · simp [h,map]
    simp only [h,↓reduceIte,←ih (k/2) (by omega)]
    split <;> simp only [map_twice,map_plus]

open Split
variable {E : Split}

def Tracks (x : ℤ × ℤ) (p : E.Coord) : Prop := ∃ k : ℤ, x.1 = k*p.u ∧ x.2 = k*p.v

theorem tracks_of_cross {x : ℤ × ℤ} {p : E.Coord} (h : x.1*p.v = x.2*p.u) :
    Tracks x p := by
  have hd := p.cop.dvd_of_dvd_mul_right (show p.u ∣ x.1*p.v by rw [h]; exact dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,by rw [hk,mul_comm],?_⟩
  apply mul_right_cancel₀ p.up.ne'
  rw [←h,hk]
  ring

variable {x y d : ℤ × ℤ} {p q r s : E.Coord}

theorem Tracks.twice_ok (h : Tracks x p) : Tracks (twice E.B E.C x) p.double := by
  obtain ⟨m,hm,hn⟩ := h
  refine ⟨m^4*p.gcd,?_,?_⟩
  · rw [mul_assoc,mul_comm p.gcd,p.num]
    unfold twice Coord.f F
    simp only [hm,hn]
    ring
  · rw [mul_assoc,mul_comm p.gcd,p.den]
    unfold twice Coord.k K
    simp only [hm,hn]
    ring

theorem Tracks.plus_ok (hx : Tracks x p) (hy : Tracks y q) (hd : Tracks d s)
    (h : Coord.Relation p q r s) : Tracks (plus E.B E.C x y d) r := by
  obtain ⟨a,ha,ha'⟩ := hx
  obtain ⟨b,hb,hb'⟩ := hy
  obtain ⟨c,hc,hc'⟩ := hd
  apply tracks_of_cross
  have he := h.prod
  unfold Coord.M Coord.D at he
  simp only [plus,ha,ha',hb,hb',hc,hc']
  linarith only [congrArg (fun z : ℤ => a^2*b^2*c*z) he]

end Rudin.Elliptic.Ladder
