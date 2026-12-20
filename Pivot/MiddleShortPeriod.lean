module

public import Pivot.MiddleSpacing

@[expose] public section

/-! Initial prime products and exclusion of short periods. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinShort RudinCompanion

theorem product_cut {R B m c : ℕ} (pos : 0 < R) (bp : 0 < B) (cp : 0 < c)
    (size : (slab 0 B).card=m) (prod : c ≤ ∏ p ∈ slab 0 B, p)
    (room : m ≤ R.primeFactors.card) : c*B^(R.primeFactors.card-m) ≤ R := by
  have raw := replacement (q:=R) (A:=0) (B:=B) (U:=R.primeFactors)
    bp (Finset.Subset.refl _) (fun _ _ => Nat.zero_le _)
  rw [size,all_weights pos] at raw
  have lower := Real.log_le_log (by positivity : 0 < (c:ℝ))
    (show (c:ℝ) ≤ ((∏ p ∈ slab 0 B, p:ℕ):ℝ) by exact_mod_cast prod)
  have eqn : Real.log ((c:ℝ)*B^(R.primeFactors.card-m)) ≤ Real.log (R:ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_sub room]
    linarith only [raw,lower]
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp eqn

theorem floor2 {R : ℕ} (pos : 0 < R) (s : R.primeFactors.card=2) : 6 ≤ R := by
  simpa [s] using product_cut pos (by decide : 0<4) (by decide : 0<6)
    (by decide : (slab 0 4).card=2) (by decide) s.ge

theorem floor3 {R : ℕ} (pos : 0 < R) (s : R.primeFactors.card=3) : 30 ≤ R := by
  simpa [s] using product_cut pos (by decide : 0<6) (by decide : 0<30)
    (by decide : (slab 0 6).card=3) (by decide) s.ge

theorem floor4 {R : ℕ} (pos : 0 < R) (s : R.primeFactors.card=4) : 210 ≤ R := by
  simpa [s] using product_cut pos (by decide : 0<8) (by decide : 0<210)
    (by decide : (slab 0 8).card=4) (by decide) s.ge

theorem floor5 {R : ℕ} (pos : 0 < R) (s : 5 ≤ R.primeFactors.card) :
    9*(2^(R.primeFactors.card-1))^2 ≤ 2*R := by
  have floor := product_cut pos (by decide : 0<12) (by decide : 0<2310)
    (by decide : (slab 0 12).card=5) (by decide) s
  rw [show R.primeFactors.card-1 = 4+(R.primeFactors.card-5) by omega,pow_add,mul_pow,
    show ((2:ℕ)^(R.primeFactors.card-5))^2=(2^2)^(R.primeFactors.card-5) by
      rw [←pow_mul,←pow_mul,Nat.mul_comm _ 2]]
  have le := Nat.pow_le_pow_left (by decide : 2^2 ≤ 12) (R.primeFactors.card-5)
  linarith only [floor,le,Nat.zero_le (12^(R.primeFactors.card-5))]

theorem half_card {R : ℕ} (pos : 0 < R) (four : 4 ∣ R) :
    ∃ d : ℕ, 0 < d ∧ R = 2*d ∧ d.primeFactors.card=R.primeFactors.card := by
  obtain ⟨b,rfl⟩ := four
  have nz : 0<2*b := by omega
  have sub := Nat.primeFactors_mono (show 4*b ∣ (2*b)^2 from ⟨b,by ring⟩)
    (show (2*b)^2 ≠ 0 by positivity)
  rw [Nat.primeFactors_pow (2*b) (by decide : 2 ≠ 0)] at sub
  have back := Nat.primeFactors_mono (show 2*b ∣ 4*b from ⟨2,by ring⟩) pos.ne'
  exact ⟨2*b,nz,by omega,congrArg Finset.card (Finset.Subset.antisymm back sub)⟩

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)
include r

theorem dyadic : 2 ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,r.even,r.pos.ne'⟩

theorem full {m k : ℕ} (size : m=2^(R.primeFactors.card-1))
    (minimum : 2 ≤ k) (room : m*(k-1)<K) :
    2*R*(k-2) < 3*m^2*k := by
  have nz := Finset.card_pos.mpr ⟨2,r.dyadic⟩
  have e := Nat.prod_primeFactors_pow_factorization r.pos.ne'
  have span := r.packet_span R.primeFactors (Finset.Subset.refl _) size
    (show 2*R = 2*∏ p ∈ R.primeFactors, pp R p from congrArg (2*·) e) nz minimum room
  by_contra! ge
  linarith only [span,Nat.mul_le_mul_left (2*R) ge]

theorem reduced (four : ¬ 4 ∣ R) (more : 2 ≤ R.primeFactors.card)
    {m k : ℕ} (size : m=2^(R.primeFactors.card-2))
    (minimum : 2 ≤ k) (room : m*(k-1)<K) :
    R*(k-2) < 6*m^2*k := by
  have two : pp R 2=2 := by
    have e : R.factorization 2 < 2 := by
      by_contra! ge
      exact four ((Nat.pow_dvd_pow 2 ge).trans (Nat.ordProj_dvd R 2))
    have le := pp_lower r.dyadic
    unfold pp at le ⊢
    rcases (show R.factorization 2 = 0 ∨ R.factorization 2=1 by omega) with h|h
    · rw [h,pow_zero] at le
      omega
    · rw [h,pow_one]
  let U := R.primeFactors.erase 2
  have s : U.card = R.primeFactors.card-1 := Finset.card_erase_of_mem r.dyadic
  have prod : R = 2*∏ p ∈ U, pp R p := by
    have h : R = ∏ p ∈ R.primeFactors, pp R p := Nat.prod_primeFactors_pow_factorization r.pos.ne'
    rw [←Finset.mul_prod_erase _ (pp R) r.dyadic,two] at h
    exact h
  have e : m=2^(U.card-1) := by rw [s,Nat.sub_sub]; exact size
  have span := r.packet_span U (Finset.erase_subset _ _) e prod (by omega) minimum room
  by_contra! ge
  linarith only [span,Nat.mul_le_mul_left R ge]

theorem five : 5 ≤ R.primeFactors.card := by
  have nz := Finset.card_pos.mpr ⟨2,r.dyadic⟩
  have len := r.many
  have pos := r.pos
  have dv := r.even
  by_contra! small
  by_cases one : R.primeFactors.card=1
  · have f := r.full (m:=1) (k:=22) (by rw [one]; decide) (by decide) (by omega)
    omega
  have more : 2 ≤ R.primeFactors.card := by omega
  have rows : R.primeFactors.card=2 ∨ R.primeFactors.card=3 ∨ R.primeFactors.card=4 := by omega
  by_cases four : 4 ∣ R
  · obtain ⟨d,dp,eq,c⟩ := half_card pos four
    rcases rows with s|s|s
    · have := floor2 dp (c.trans s)
      have f := r.full (m:=2) (k:=11) (by rw [s]; decide) (by decide) (by omega)
      omega
    · have := floor3 dp (c.trans s)
      have f := r.full (m:=4) (k:=6) (by rw [s]; decide) (by decide) (by omega)
      omega
    · have := floor4 dp (c.trans s)
      have f := r.full (m:=8) (k:=3) (by rw [s]; decide) (by decide) (by omega)
      omega
  · rcases rows with s|s|s
    · have ne := r.other
      have := floor2 pos s
      have f := r.reduced four more (m:=1) (k:=22) (by rw [s]; decide) (by decide) (by omega)
      omega
    · have := floor3 pos s
      have f := r.reduced four more (m:=2) (k:=11) (by rw [s]; decide) (by decide) (by omega)
      omega
    · have := floor4 pos s
      have f := r.reduced four more (m:=4) (k:=6) (by rw [s]; decide) (by decide) (by omega)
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
end RudinMiddle
