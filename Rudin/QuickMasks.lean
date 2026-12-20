/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


/-! The bit patterns are certificates. Every square residue is
checked directly in Lean. In particular no primality proof is used. -/
namespace Rudin.Elliptic

def masks : List (ℕ × ℕ) := [
  (19,199411),
  (13,5659),
  (11,571),
  (17,107287),
  (31,303908791),
  (37,96068509339),
  (29,332473075),
  (53,5310023542746835),
  (41,1870503675703),
  (43,3678700564051),
  (47,4626135339999),
  (59,156326468341437115),
  (61,1662926210933060155),
  (67,61808106872519771731),
  (71,20052041432995567487),
  (73,9059857384996697084767),
  (79,89932533647391829339959),
  (83,2911111237809585785085595),
  (89,526807005835216593886842679),
  (97,152076272278209298711361952607),
  (101,1550432784880709368503235994227),
  (103,1760368345969468176824550810519)]

def covers (t : ℕ × ℕ) :=
  decide (0 < t.1) && (List.range t.1).all fun i => t.2.testBit (i^2%t.1)

set_option maxHeartbeats 3000000 in
theorem covers_all : masks.all covers = true := by decide +kernel

def quickSquare (z : ℤ) := masks.all fun t => t.2.testBit (z.natAbs%t.1)

theorem quickSquare_of_square {z : ℤ} (h : IsSquare z) : quickSquare z = true := by
  obtain ⟨x,rfl⟩ := h
  apply List.all_eq_true.mpr
  intro t ht
  have hc := List.all_eq_true.mp covers_all _ ht
  rw [covers,Bool.and_eq_true,decide_eq_true_eq] at hc
  have he := List.all_eq_true.mp hc.2 _ (List.mem_range.mpr (Nat.mod_lt x.natAbs hc.1))
  rw [Int.natAbs_mul,←sq,←show (x.natAbs%t.1)^2%t.1=x.natAbs^2%t.1 from (Nat.mod_modEq _ _).pow 2]
  exact he

namespace Pattern
variable (p : Pattern)

def pool (A B : ℤ) (H W : ℕ) := (List.range W).filter fun t : ℕ =>
  quickSquare (B*(B+((H:ℤ)-t)*A))

def few (A B : ℤ) (H W lo : ℕ) :=
  if 840*Int.gcd A B ≤ A.natAbs then decide ((pool A B H W).length ≤ lo)
  else true

def trialRow (d : ℤ) (M H lo : ℕ) :=
  (List.range' 3 ((M-1)/2) 2).all fun k =>
    let x := p.ratioPair d k
    few x.1 x.2 H (2*H+1-(p.c*d).toNat) lo

theorem trial_bound {d : ℤ} {M H lo k : ℕ} (ht : p.trialRow d M H lo = true)
    (hk : Odd k) (hk' : k ≠ 1) (hm : k ≤ M)
    (h : 840*Int.gcd (p.ratioPair d k).1 (p.ratioPair d k).2 ≤ (p.ratioPair d k).1.natAbs) :
    (pool (p.ratioPair d k).1 (p.ratioPair d k).2 H (2*H+1-(p.c*d).toNat)).length ≤ lo := by
  obtain ⟨l,hl⟩ := hk
  have ha := List.all_eq_true.mp ht k (List.mem_range'.mpr ⟨l-1,by omega,by omega⟩)
  simpa only [few,h,↓reduceIte,decide_eq_true_eq] using ha

end Pattern
end Rudin.Elliptic
