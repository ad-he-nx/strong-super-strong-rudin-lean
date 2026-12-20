/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Spacing

@[expose] public section


/-! The sign of a square root at each prime power of a primitive step.
We remove a factor of four only when four divides q. In the case
q ≡ 2 mod 4 the extra column at two can be constant. -/
namespace Rudin.Signs
open Finset RudinABC

def pp (Q p : ℕ) := p^Q.factorization p

structure Base (q : ℤ) (δ Q : ℕ) : Prop where
  scale : δ = 1 ∨ δ = 2
  positive : 0 < Q
  eq : q = (δ:ℤ)^2 * Q
  odd : δ = 1 → ¬ 4 ∣ Q

theorem base {q : ℤ} (hq : 0 < q) : ∃ δ Q : ℕ, Base q δ Q := by
  by_cases h : 4 ∣ q.natAbs
  · obtain ⟨Q,hQ⟩ := h
    exact ⟨2,Q,Or.inr rfl,by omega,by norm_num; omega,by intro he; omega⟩
  · exact ⟨1,q.natAbs,Or.inl rfl,by omega,by rw [Nat.cast_one,one_pow,one_mul,Int.natAbs_of_nonneg hq.le],fun _ => h⟩

variable {q x r : ℤ} {δ Q : ℕ}

theorem Base.dpos (h : Base q δ Q) : 0 < δ := by rcases h.scale with he|he <;> omega

theorem Base.Qdvd (h : Base q δ Q) : (Q:ℤ) ∣ q := by rw [h.eq]; exact dvd_mul_left _ _

theorem Base.two (h : Base q δ Q) (hx : q ∣ x^2-r^2) :
    (δ:ℤ) ∣ x-r ∧ (δ:ℤ) ∣ x+r := by
  rcases h.scale with he|he
  · simp [he]
  rw [h.eq,he] at hx
  have hd : (2:ℤ) ∣ (x-r)*(x+r) := by
    rw [show (x-r)*(x+r)=x^2-r^2 by ring]
    exact (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _).trans hx
  rw [he]; norm_num
  rcases Int.prime_two.dvd_or_dvd hd with hd|hd <;> omega

theorem Base.sign (h : Base q δ Q) (hc : IsCoprime (r^2) q) (hx : q ∣ x^2-r^2)
    {p : ℕ} (hp : p ∈ Q.primeFactors) :
    (δ:ℤ)*pp Q p ∣ x-r ∨ (δ:ℤ)*pp Q p ∣ x+r := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hr : ¬ (p:ℤ) ∣ r := fun hd => (Nat.prime_iff_prime_int.mp hp').not_isUnit
    (hc.isUnit_of_dvd' (hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
      ((Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)).trans h.Qdvd))
  have hdiv : (p:ℤ)^Q.factorization p ∣ (Q:ℤ) := by exact_mod_cast Nat.ordProj_dvd Q p
  unfold pp
  rw [Nat.cast_pow]
  by_cases hp2 : p = 2
  · subst p
    have hh := h.eq
    rcases h.scale with hd|hd
    · have he : Q.factorization 2 = 1 := by
        have h₁ : ¬ 2 ≤ Q.factorization 2 := fun hh =>
          h.odd hd ((Nat.prime_two.pow_dvd_iff_le_factorization h.positive.ne').mpr hh)
        have h₂ : Q.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp hp
        omega
      have hh' : (2:ℤ) ∣ (x-r)*(x+r) := by
        rw [show (x-r)*(x+r)=x^2-r^2 by ring]
        exact ((Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)).trans h.Qdvd).trans hx
      rw [he,hd]
      norm_num
      exact Int.prime_two.dvd_or_dvd hh'
    · have hh' : (2:ℤ)^(Q.factorization 2+1+1) ∣ x^2-r^2 := by
        apply dvd_trans _ hx
        rw [hh,hd,show Q.factorization 2+1+1 = 2+Q.factorization 2 by omega,pow_add]
        exact mul_dvd_mul_left _ hdiv
      rw [hd]
      simpa only [Nat.cast_ofNat,pow_succ'] using two_power_sign x r hr hh'
  · have hs := odd_prime_power_sign hp' hp2 x r hr (hdiv.trans (h.Qdvd.trans hx))
    have hcp : IsCoprime (δ:ℤ) ((p:ℤ)^Q.factorization p) := by
      rw [← Nat.cast_pow]
      apply Nat.Coprime.isCoprime
      apply hp'.coprime_pow_of_not_dvd
      intro hd
      rcases h.scale with he|he
      · rw [he] at hd; exact hp'.ne_one (Nat.dvd_one.mp hd)
      · rw [he] at hd
        exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim hp'.ne_one hp2
    exact hs.imp (hcp.mul_dvd (h.two hx).1) (hcp.mul_dvd (h.two hx).2)

def bit (δ Q : ℕ) (r x : ℤ) (p : ℕ) := decide ((δ:ℤ)*pp Q p ∣ x-r)

theorem Base.prod_dvd (h : Base q δ Q) {z : ℤ} {T : Finset ℕ}
    (ht : T ⊆ Q.primeFactors) (hd : (δ:ℤ) ∣ z)
    (ht' : ∀ p ∈ T, (δ:ℤ)*pp Q p ∣ z) :
    (δ:ℤ) * (∏ p ∈ T, (pp Q p:ℤ)) ∣ z := by
  obtain ⟨k,rfl⟩ := hd
  apply mul_dvd_mul_left
  apply prod_dvd_of_coprime
  · intro p hp l hl hne
    exact (Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (ht hp))
      (Nat.prime_of_mem_primeFactors (ht hl)) hne).isCoprime
  · exact fun p hp => (Int.mul_dvd_mul_iff_left (by exact_mod_cast h.dpos.ne' : (δ:ℤ) ≠ 0)).mp
      (ht' p hp)

theorem Base.pair (h : Base q δ Q) (hc : IsCoprime (r^2) q) {y : ℤ}
    (hx : q ∣ x^2-r^2) (hy : q ∣ y^2-r^2) :
    ((δ:ℤ)*(∏ p ∈ Q.primeFactors with bit δ Q r x p = bit δ Q r y p, (pp Q p:ℤ)) ∣ x-y) ∧
    ((δ:ℤ)*(∏ p ∈ Q.primeFactors with bit δ Q r x p ≠ bit δ Q r y p, (pp Q p:ℤ)) ∣ x+y) := by
  have h₁ : (δ:ℤ) ∣ x-y := by simpa using dvd_sub (h.two hx).1 (h.two hy).1
  have h₂ : (δ:ℤ) ∣ x+y := by
    convert dvd_add (h.two hx).1 (h.two hy).2 using 1
    ring
  refine ⟨h.prod_dvd (filter_subset _ _) h₁ ?_,h.prod_dvd (filter_subset _ _) h₂ ?_⟩
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    simp only [bit,decide_eq_decide] at he
    by_cases hdx : (δ:ℤ)*pp Q p ∣ x-r
    · simpa using dvd_sub hdx (he.mp hdx)
    · simpa using dvd_sub ((h.sign hc hx hp).resolve_left hdx)
        ((h.sign hc hy hp).resolve_left (mt he.mpr hdx))
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    simp only [bit,ne_eq,decide_eq_decide] at he
    by_cases hdx : (δ:ℤ)*pp Q p ∣ x-r
    · have hdy := (h.sign hc hy hp).resolve_left (fun hy' => he ⟨fun _ => hy',fun _ => hdx⟩)
      convert dvd_add hdx hdy using 1
      ring
    · have hdy : (δ:ℤ)*pp Q p ∣ y-r := by
        by_contra hy'; exact he ⟨fun h => (hdx h).elim,fun h => (hy' h).elim⟩
      convert dvd_add ((h.sign hc hx hp).resolve_left hdx) hdy using 1
      ring

end Rudin.Signs
