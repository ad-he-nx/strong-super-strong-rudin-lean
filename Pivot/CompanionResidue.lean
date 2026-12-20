module

public import Pivot.CompanionModulus
public import Pivot.CompanionCanonical

@[expose] public section

/-!
Keep the floor in @vincentkoc's original_upper. This is the small modulus
bound in the prime-companion argument.
-/

set_option autoImplicit false
namespace RudinCompanion
open RudinsConjecture RudinsConjecture.ResidueBounds

theorem residue_contradiction {q r N K z : ℕ} (hq : 0 < q)
    (many : 2000 ≤ K) (width : 8*N < 3*K^2)
    (small : q < 6144) (few : r ≤ q) (gap : 15*r^2 ≤ 32*q)
    (span : z^2 ≤ q*N) (upper : K ≤ ((z+1)/q+1)*r) : False := by
  have rc : r ≤ 114 := by
    by_contra! bad
    have u := Nat.pow_le_pow_left (show 115 ≤ r by omega) 2
    omega
  have h1 := Nat.mul_le_mul_right q upper
  have h2 := Nat.mul_le_mul_right r (Nat.mul_div_le (z+1) q)
  have h3 := Nat.mul_le_mul_right q rc
  have h4 := Nat.mul_le_mul_right q many
  have lower : 9*(K*q) ≤ 10*(r*z) := by
    nlinarith only [few,h1,h2,h3,h4]
  have lo := Nat.pow_le_pow_left lower 2
  have hi := Nat.mul_le_mul gap span
  have endpt := Nat.mul_lt_mul_of_pos_right width (show 0 < q^2 by positivity)
  nlinarith only [lo,hi,endpt,Nat.zero_le (K^2*q^2)]

theorem modulus_min {q a N K : ℕ} (hq : 0 < q) (cop : q.Coprime a)
    (size : Q N q a = K) (many : 2000 ≤ K) (width : 8*N < 3*K^2)
    (ne : q ≠ 24) : 6144 ≤ q := by
  have few : (roots q a).card ≤ q := by
    simpa only [Finset.card_range] using Finset.card_le_card
      (show roots q a ⊆ Finset.range q from Finset.filter_subset _ _)
  exact le_of_not_gt fun small => residue_contradiction hq many width small few
    (coefficient_gap q a hq cop.symm ne) (Nat.sqrt_le' (q*N))
    (size.symm.trans_le (original_upper N a hq))

theorem different {q a N : ℕ} (cop : q.Coprime a) (strict : Q N 24 1 < Q N q a) :
    q ≠ 24 := by
  rintro rfl
  exact strict.not_ge (difference_twentyfour N a cop.symm)

end RudinCompanion
