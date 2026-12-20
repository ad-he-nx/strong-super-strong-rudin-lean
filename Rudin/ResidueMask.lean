/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Scalar
public import Rudin.Occurrence

@[expose] public section


namespace Rudin.Elliptic

namespace Pattern
open Ladder

variable (p : Pattern)

def filterValue (d j : ℤ) (x : ℤ × ℤ) :=
  let b := p.scale*d*x.2
  b*(b+j*(x.1-p.base*x.2))

/-- The parameter m encodes the modulus m+1. No primality test needed. -/
def imageAt (u : ℤ) (k m : ℕ) : ZMod (m+1) × ZMod (m+1) :=
  (Ladder.pair (p.E.B:ZMod (m+1)) p.E.C (u,1) k).1

def maskAt (d u : ℤ) (k m : ℕ) (j : ℤ) : Bool :=
  let x := p.imageAt u k m
  let b := p.scale*d*x.2
  decide (∃ t : ZMod (m+1), b*(b+j*(x.1-p.base*x.2)) = t*t)

theorem mask_of_square (d u : ℤ) (k m : ℕ) (j : ℤ)
    (hs : IsSquare (p.filterValue d j (Ladder.pair p.E.B p.E.C (u,1) k).1)) :
    p.maskAt d u k m j = true := by
  let f := Int.castRingHom (ZMod (m+1))
  have he := congrArg Prod.fst (map_pair f p.E.B p.E.C (u,1) k)
  have he' : p.imageAt u k m = Ladder.map f (Ladder.pair p.E.B p.E.C (u,1) k).1 := by
    simpa [f,imageAt,Ladder.map] using he.symm
  obtain ⟨t,ht⟩ := hs.map f
  unfold maskAt
  dsimp only
  rw [decide_eq_true_eq]
  refine ⟨t,?_⟩
  rw [he']
  simpa [filterValue,Ladder.map,f] using ht

end Pattern

namespace Occurs
open Ladder
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i : ℕ} {d : ℤ}

private theorem sq_transfer {A B V q j : ℤ} (h : V*A=B*q) (hv : 0 < V)
    (h₁ : IsSquare V) (h₂ : IsSquare (V+q*j)) :
    IsSquare (B*(B+j*A)) := by
  have he : B*(B+j*A)*V = B^2*(V+q*j) := by
    linarith only [congrArg (fun z => B*j*z) h]
  have hl := IsSquare.map (Int.castRingHom ℚ) (show IsSquare (B*(B+j*A)*V) by
    rw [he]; exact (IsSquare.sq _).mul h₂)
  have hs := IsSquare.map (Int.castRingHom ℚ) h₁
  have ht := hl.div hs
  have hp : (V:ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [←Rat.isSquare_intCast_iff]
  simpa [Int.coe_castRingHom, hp] using ht

theorem filter_square (o : Occurs n v p i d) (r : Rival n q a v) {x : ℤ × ℤ}
    (ht : Ladder.Shows x (o.frame r).Q) {l : ℕ} (hl : l ≤ n) :
    IsSquare (p.filterValue d ((v l:ℤ)-v i) x) := by
  obtain ⟨ho,hx⟩ := ht
  change Ladder.Tracks x (p.E.pack (o.frame r).Q_outer) at hx
  rw [(o.frame r).pack] at hx
  obtain ⟨c,hc,hc'⟩ := hx
  let f := o.frame r
  apply sq_transfer (V:=f.V) (q:=q) _ f.vp f.sq₀
  · rw [show f.V + q*((v l:ℤ)-v i) = q*v l+a by change q*v i+a+_=_; ring]
    exact r.hit _ hl
  · rw [hc,hc']
    unfold f
    linarith only [congrArg (fun z => c*z) (o.recovers r)]

theorem mask (o : Occurs n v p i d) (r : Rival n q a v) {G : p.E.Pt} {u : ℤ}
    (hg : Ladder.Shows (u,1) G) {k : ℕ} (he : (o.frame r).Q = k • G ∨ (o.frame r).Q = -(k • G))
    (m : ℕ) {l : ℕ} (hl : l ≤ n) :
    p.maskAt d u k m ((v l:ℤ)-v i) = true :=
  p.mask_of_square d u k m _ (o.filter_square r ((hg.ladder k).1.sign he) hl)

end Occurs
end Rudin.Elliptic
