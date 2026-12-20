module

public import Pivot.MiddleShortPeriod
public import Pivot.OddMiddleSpacing

@[expose] public section

/-! For odd R the extra prime in 2R pays for all short periods. -/
set_option autoImplicit false
noncomputable section
namespace RudinOddMiddle
open RudinShort
open RudinMiddle (floor3 floor4 floor5)

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)
include r

theorem nz : 0 < R.primeFactors.card :=
  Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr r.gt)

theorem extra : (2*R).primeFactors.card = R.primeFactors.card+1 := by
  have no : 2 ∉ R.primeFactors := by
    intro h
    obtain ⟨v,hv⟩ := r.odd
    have hit := Nat.dvd_of_mem_primeFactors h
    omega
  rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) r.pos.ne',Nat.prime_two.primeFactors,
    Finset.singleton_union,Finset.card_insert_of_notMem no]

theorem full {m k : ℕ} (size : m=2^(R.primeFactors.card-1))
    (minimum : 2 ≤ k) (room : m*(k-1)<K) :
    2*R*(k-2) < 3*m^2*k := by
  have nz := r.nz
  have e := Nat.prod_primeFactors_pow_factorization r.pos.ne'
  have span := r.packet_span R.primeFactors (Finset.Subset.refl _) size
    (show 2*R = 2*∏ p ∈ R.primeFactors, pp R p from congrArg (2*·) e) nz minimum room
  by_contra! ge
  linarith only [span,Nat.mul_le_mul_left (2*R) ge]

theorem five : 5 ≤ R.primeFactors.card := by
  have nz := r.nz
  have step := r.gt
  have many := r.many
  have extra := r.extra
  have pos : 0 < 2*R := by omega
  by_contra! small
  have rows : R.primeFactors.card=1 ∨ R.primeFactors.card=2 ∨
      R.primeFactors.card=3 ∨ R.primeFactors.card=4 := by omega
  rcases rows with s|s|s|s
  · have f := r.full (m:=1) (k:=22) (by rw [s]; decide) (by decide) (by omega)
    omega
  · have := floor3 pos (by omega)
    have f := r.full (m:=2) (k:=11) (by rw [s]; decide) (by decide) (by omega)
    omega
  · have := floor4 pos (by omega)
    have f := r.full (m:=4) (k:=6) (by rw [s]; decide) (by decide) (by omega)
    omega
  · have bound := floor5 pos (by omega)
    rw [extra,s] at bound
    have f := r.full (m:=8) (k:=3) (by rw [s]; decide) (by decide) (by omega)
    omega

theorem words : K ≤ 2^R.primeFactors.card := by
  by_contra! lt
  have five := r.five
  have room : 2^(R.primeFactors.card-1)*(3-1)<K := by
    rw [show (3:ℕ)-1=2 by decide,←pow_succ,Nat.sub_add_cancel (by omega)]
    exact lt
  have f := r.full rfl (by decide : 2≤3) room
  linarith only [f,floor5 r.pos five]

end Marks

end RudinOddMiddle
