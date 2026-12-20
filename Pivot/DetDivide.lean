module

public import Pivot.DetCount
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Data.Int.Basic

@[expose] public section

/-! D3. Each odd prime label contributes nine powers. -/
set_option autoImplicit false
noncomputable section
namespace RudinDet
open RudinMiddle RudinShort Real
variable {K R a : ℕ}

theorem local_sign (r : Marks K R a) {p : ℕ} (hp : p ∈ R.primeFactors) (i : Fin K) :
    (p:ℤ) ∣ (r.x r.lo:ℤ) - signZ (r.chart.bit p i) * (r.x i:ℤ) := by
  obtain ⟨pr,dv,z⟩ := Nat.mem_primeFactors.mp hp
  have d1 : p ∣ pp R p := Nat.dvd_ordProj_of_dvd z pr dv
  have d := (dvd_mul_of_dvd_right d1 2).trans (r.sign hp i)
  cases he : r.chart.bit p i
  · rw [he] at d
    change p ∣ r.x i + r.x r.lo at d
    have f : (p:ℤ) ∣ (r.x i:ℤ)+(r.x r.lo:ℤ) := by exact_mod_cast d
    simpa [signZ,add_comm] using f
  · rw [he] at d
    change p ∣ r.x i - r.x r.lo at d
    have f : (p:ℤ) ∣ ((r.x i - r.x r.lo : ℕ):ℤ) := by exact_mod_cast d
    rw [Nat.cast_sub (r.sorted.monotone (r.below i))] at f
    simpa [signZ] using dvd_neg.mpr f

theorem local_hit (r : Marks K R a) (start : r.n r.lo = 0) (i : Fin K) :
    (r.x i:ℤ)^2 = (r.x r.lo:ℤ)^2 + 4*(R:ℤ)*(r.n i:ℤ) := by
  have e : (r.x i)^2 = (r.x r.lo)^2 + 4*R*r.n i := by
    rw [← r.hit, ← r.hit, start,mul_zero,zero_add,add_comm]
  exact_mod_cast e

namespace Pack
variable {r : Marks K R a} (s : Pack r)

theorem prime_div (start : r.n r.lo = 0) {p : ℕ} (h : p ∈ s.oddKeys) :
    (p:ℤ)^9 ∣ s.A.det := by
  obtain ⟨pr,ge,k,hp,e⟩ := s.odd_spec h
  have cx := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) (r.primitive r.lo)
  have c2 := (Nat.coprime_primes pr Nat.prime_two).mpr (show p ≠ 2 by omega)
  have cop : IsCoprime (p:ℤ) (2*(r.x r.lo:ℤ)) := by
    exact_mod_cast (c2.mul_right cx).isCoprime
  have f := s.coeff_row k k
  change (∑ i, s.cof k i * row r (s.f k) i) = _ at f
  rw [ite_eq_left rfl,e] at f
  rw [← f]
  refine lift_sign (d := 9) (r.x r.lo:ℤ) (p:ℤ) (4*(R:ℤ)) (s.cof k)
    (fun i => (r.x i:ℤ)) (fun i => (r.n i:ℤ)) (row r (.prime ⟨p,hp⟩)) cop
    (fun i => signZ_sq _) (local_sign r hp) (local_hit r start) ?_
  intro j hj
  exact s.coeff_vanish k (.root ⟨j,hj⟩) (by rw [e]; exact Nat.lt_succ_self 1)

theorem det_lower (start : r.n r.lo = 0) (S : Finset ℕ) (sub : S ⊆ s.oddKeys) :
    9*(∑ p ∈ S, log (p:ℝ)) ≤ log (s.A.det:ℝ) := by
  have prime (p : ℕ) (hp : p ∈ S) := (s.odd_spec (sub hp)).1
  have div : (∏ p ∈ S, (p:ℤ)^9) ∣ s.A.det := by
    refine Finset.prod_dvd_of_coprime ?_ (fun p hp => s.prime_div start (sub hp))
    intro p hp q hq ne
    exact ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne).isCoprime.pow
  have pos (p : ℕ) (hp : p ∈ S) : 0 < (p:ℝ)^9 :=
    pow_pos (by exact_mod_cast (prime p hp).pos) _
  have posProd := Finset.prod_pos pos
  have absle := Nat.cast_le (α := ℝ) |>.mpr (Int.natAbs_le_of_dvd_ne_zero div s.nz)
  simp only [Nat.cast_natAbs,Int.cast_abs,Int.cast_prod,Int.cast_pow,Int.cast_natCast,
    abs_of_pos posProd] at absle
  have le := log_le_log posProd absle
  rw [log_prod (fun p hp => (pos p hp).ne'),log_abs] at le
  simpa only [log_pow,Nat.cast_ofNat,← Finset.mul_sum] using le

end Pack
end RudinDet
