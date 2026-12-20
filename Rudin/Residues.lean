/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import RudinABC.DivisorBound
public import Mathlib.Tactic.IntervalCases

@[expose] public section


/-! Uniform bounds for roots of primitive square classes. These avoid
scanning the first 30000 moduli. -/
namespace Rudin
open RudinABC Finset

def weight (p e : ℕ) : ℕ :=
  if e = 0 then 1 else if p = 2 then (if e = 1 then 1 else if e = 2 then 2 else 4) else 2

def capacity (q : ℕ) : ℕ := ∏ p ∈ q.primeFactors, weight p (q.factorization p)

theorem capacity_pow (q : ℕ) : ∃ k : ℕ, capacity q = 2^k := by
  unfold capacity
  induction q.primeFactors using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert p s hp ih =>
    obtain ⟨k,hk⟩ := ih
    rw [prod_insert hp,hk]
    have hw : ∃ j : ℕ, weight p (q.factorization p) = 2^j := by
      unfold weight
      split_ifs <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩
    obtain ⟨j,hj⟩ := hw
    exact ⟨j+k,by rw [hj,pow_add]⟩

private theorem residue_small (m : ℕ) [NeZero m] (a : ℤ)
    (h : m = 2 ∨ m = 4) (ha : ¬ (2:ℤ) ∣ a) :
    residueCount m a ≤ m/2 := by
  classical
  rw [residueCount_eq]
  have hc : ∀ x ∈ residueSet m a, x.val % 2 = 1 := by
    intro x hx
    by_contra! hne
    have he : x.val % 2 = 0 := by omega
    have H : ((x.val : ℤ)^2 : ℤ) - a ≡ 0 [ZMOD (m:ℤ)] := by
      apply Int.modEq_zero_iff_dvd.mpr
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val,
        (mem_residueSet _ _ _).mp hx,sub_self]
    have hd := Int.modEq_zero_iff_dvd.mp H
    have ht : (2:ℤ) ∣ (m:ℤ) := by rcases h with rfl|rfl <;> decide
    have hv : (2:ℤ) ∣ (x.val:ℤ)^2 :=
      (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero he)).trans (dvd_pow_self _ (by decide))
    exact ha (by simpa using dvd_sub hv (ht.trans hd))
  rw [← card_range (m/2)]
  apply card_le_card_of_injOn (fun x : ZMod m => x.val/2)
  · intro x hx
    exact mem_range.mpr (by change x.val/2 < m/2; have := x.val_lt; have := hc x hx; omega)
  · intro x hx y hy he
    change x.val/2=y.val/2 at he
    have := hc x hx
    have := hc y hy
    exact ZMod.val_injective m (by omega)

private theorem local_bound {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (a : ℤ) (ha : ¬ (p:ℤ) ∣ a) : residueCount (p^e) a ≤ weight p e := by
  unfold weight
  rw [ite_eq_right he]
  by_cases h : p = 2
  · subst p
    have ha' : ¬ (2:ℤ) ∣ a := by simpa using ha
    rw [ite_eq_left (show 2=2 from rfl)]
    split_ifs with h1 h2
    · subst e; exact residue_small 2 a (Or.inl rfl) ha'
    · subst e; exact residue_small 4 a (Or.inr rfl) ha'
    · exact residueCount_two_pow he a ha'
  · simpa [h] using residueCount_odd_prime_pow hp h he a ha

theorem residue_le_capacity (q : ℕ) (hq : 0 < q) (a : ℤ) (hc : IsCoprime a (q:ℤ)) :
    residueCount q a ≤ capacity q := by
  suffices H : ∀ s : Finset ℕ, s ⊆ q.primeFactors →
      residueCount (∏ p ∈ s, p^q.factorization p) a ≤ ∏ p ∈ s, weight p (q.factorization p) by
    have h := H _ (Subset.refl _)
    rwa [← Nat.prod_primeFactors_pow_factorization hq.ne'] at h
  intro s
  induction s using Finset.induction with
  | empty =>
    intro
    simp only [prod_empty, residueCount_eq]
    exact (card_le_univ _).trans_eq (ZMod.card _)
  | insert p s hp ih =>
    intro hs
    have hmem := hs (mem_insert_self _ _)
    have hsub : s ⊆ q.primeFactors := fun _ h => hs (mem_insert_of_mem h)
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have he : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hmem
    have ha : ¬ (p:ℤ) ∣ a := fun hd => (Nat.prime_iff_prime_int.mp hprime).not_isUnit
      (hc.isUnit_of_dvd' hd (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hmem)))
    have hcop : (p^q.factorization p).Coprime (∏ r ∈ s, r^q.factorization r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact Nat.coprime_pow_primes _ _ hprime (Nat.prime_of_mem_primeFactors (hsub hr))
        (fun h => hp (h ▸ hr))
    rw [prod_insert hp,prod_insert hp]
    exact (residueCount_mul_le (Nat.pow_pos hprime.pos) (prod_pos fun r hr =>
      Nat.pow_pos (Nat.pos_of_mem_primeFactors (hsub hr))) hcop a).trans
      (Nat.mul_le_mul (local_bound hprime he a ha) (ih hsub))

private theorem moment (q k : ℕ) (S : Finset ℕ) (den num : ℕ → ℕ)
    (hS : ∀ p ∈ S, den p ≤ num p)
    (hi : ∀ p e : ℕ, p.Prime → e ≠ 0 → p ∈ S → weight p e ^ k * den p ≤ p^e * num p)
    (ho : ∀ p e : ℕ, p.Prime → e ≠ 0 → p ∉ S → weight p e ^ k ≤ p^e)
    (s : Finset ℕ) (hs : s ⊆ q.primeFactors) :
    (∏ p ∈ s, weight p (q.factorization p))^k * (∏ p ∈ S, den p) ≤
      (∏ p ∈ s, p^q.factorization p) * ∏ p ∈ S, num p := by
  let U := s ∪ S
  have H (t : Finset ℕ) (ht : t ⊆ U) (f : ℕ → ℕ) :
      ∏ p ∈ t, f p = ∏ p ∈ U, if p ∈ t then f p else 1 := by
    rw [prod_ite_mem,inter_eq_right.mpr ht]
  have hsU : s ⊆ U := subset_union_left
  have hSU : S ⊆ U := subset_union_right
  rw [← prod_pow, H s hsU, H S hSU, H s hsU, H S hSU, ← prod_mul_distrib, ← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  by_cases h : p ∈ s
  · have hpr := Nat.prime_of_mem_primeFactors (hs h)
    have he : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (hs h)
    by_cases h' : p ∈ S
    · simpa only [h,h',ite_true] using hi p _ hpr he h'
    · simpa only [h,h',ite_true,ite_false,mul_one] using ho p _ hpr he h'
  · have h' := (mem_union.mp hp).resolve_left h
    simpa only [h,h',ite_true,ite_false,one_mul] using hS p h'

private def pay (p : ℕ) := if p = 2 then 8 else p
private def gain (k p : ℕ) := if p = 2 then 4^k else 2^k

private theorem local_moment {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 4) (p e : ℕ)
    (_ : p.Prime) (he : e ≠ 0) : weight p e ^ k * pay p ≤ p^e * gain k p := by
  by_cases hp : p = 2
  · subst p
    have hu : e = 1 ∨ e = 2 ∨ 3 ≤ e := by omega
    rcases hu with rfl|rfl|hu
    · rcases hk with rfl|rfl|rfl <;> decide
    · rcases hk with rfl|rfl|rfl <;> decide
    · have h := Nat.pow_le_pow_right (by decide : 0 < 2) hu
      simp only [weight,he,show e ≠ 1 by omega,show e ≠ 2 by omega,ite_true,ite_false,pay,gain]
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ h
  · simp only [weight,he,hp,ite_false,pay,gain]
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow he _)

private theorem std_moment (q k : ℕ) (S : Finset ℕ) (hk : k=2 ∨ k=3 ∨ k=4)
    (hS : ∀ p ∈ S, pay p ≤ gain k p) (h2 : 2 ∈ S)
    (hall : ∀ p : ℕ, p.Prime → p < 2^k → p ∈ S)
    (s : Finset ℕ) (hs : s ⊆ q.primeFactors) :
    (∏ p ∈ s, weight p (q.factorization p))^k * (∏ p ∈ S, pay p) ≤
      (∏ p ∈ s, p^q.factorization p) * ∏ p ∈ S, gain k p := by
  apply moment q k S pay (gain k) hS (fun p e hp he _ => local_moment hk p e hp he) _ s hs
  intro p e hp he ho
  have hn : p ≠ 2 := by rintro rfl; contradiction
  simp only [weight,he,hn,ite_false]
  exact (le_of_not_gt (fun hl => ho (hall p hp hl))).trans (Nat.le_self_pow he _)

private theorem second (q : ℕ) (s : Finset ℕ) (hs : s ⊆ q.primeFactors) :
    (∏ p ∈ s, weight p (q.factorization p))^2 * 24 ≤
      (∏ p ∈ s, p^q.factorization p) * 64 := by
  exact std_moment q 2 {2,3} (by decide) (by decide) (by decide)
    (by intro p hp h; interval_cases p <;> first | decide | exact absurd hp (by decide)) s hs

theorem fourth_exact (q : ℕ) (hq : 0 < q) : capacity q ^ 4 * 120120 ≤ q * 268435456 := by
  have h := std_moment q 4 {2,3,5,7,11,13} (by decide) (by decide) (by decide)
    (by intro p hp h; interval_cases p <;> first | decide | exact absurd hp (by decide)) _ (Subset.refl _)
  rw [← Nat.prod_primeFactors_pow_factorization hq.ne'] at h
  exact h

theorem fourth (q : ℕ) (hq : 0 < q) : capacity q ^ 4 ≤ 2304*q := by
  have h := fourth_exact q hq
  omega

theorem third (q : ℕ) (hq : 0 < q) : capacity q ^ 3 ≤ 40*q := by
  have h := std_moment q 3 {2,3,5,7} (by decide) (by decide) (by decide)
    (by intro p hp h; interval_cases p <;> first | decide | exact absurd hp (by decide)) _ (Subset.refl _)
  rw [← Nat.prod_primeFactors_pow_factorization hq.ne'] at h
  change capacity q ^ 3 * 840 ≤ q * 32768 at h
  omega

private theorem smooth_two_three (i j : ℕ) (h : 2^i*3^j ≠ 24) :
    15 * (weight 2 i * weight 3 j)^2 ≤ 32 * (2^i * 3^j) := by
  have hi : weight 2 i ^ 2 ≤ 2*2^i := by
    by_cases h : i ≤ 3
    · interval_cases i <;> decide
    · have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i by omega)
      simp [weight,show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
      omega
  by_cases hj : 2 ≤ j
  · have H : weight 3 j ^ 2 ≤ 3^j := by
      have hh := Nat.pow_le_pow_right (by decide : 0 < 3) hj
      simp [weight,show j ≠ 0 by omega]
      omega
    rw [mul_pow]
    nlinarith [Nat.mul_le_mul hi H]
  by_cases hj0 : j = 0
  · subst j
    rw [show weight 3 0 = 1 by rfl, pow_zero, mul_one, mul_one]
    omega
  have hj1 : j = 1 := by omega
  subst j
  by_cases he : i ≤ 3
  · interval_cases i <;> first | decide | contradiction
  · have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ i by omega)
    simp [weight,show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
    omega

theorem runnerUp (q : ℕ) (hq : 0 < q) (h24 : q ≠ 24) : 15 * capacity q ^ 2 ≤ 32*q := by
  let s := q.primeFactors
  have hd : (∏ p ∈ s, p^q.factorization p) = q :=
    (Nat.prod_primeFactors_pow_factorization hq.ne').symm
  by_cases ht : ∃ p ∈ s, 5 ≤ p
  · obtain ⟨p,hp,h5⟩ := ht
    have he : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hw : weight p (q.factorization p) = 2 := by simp [weight,he,show p ≠ 2 by omega]
    have h := second q (s.erase p) (erase_subset _ _)
    have hpp := h5.trans (Nat.le_self_pow he p)
    have hq' := (mul_prod_erase s (fun r => r^q.factorization r) hp).trans hd
    have hbound := Nat.mul_le_mul_right (∏ r ∈ s.erase p, r^q.factorization r) hpp
    rw [hq'] at hbound
    unfold capacity
    rw [← mul_prod_erase s _ hp,hw,mul_pow]
    omega
  · have hsub : s ⊆ ({2,3} : Finset ℕ) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hl : p < 5 := lt_of_not_ge (fun h => ht ⟨p,hp,h⟩)
      interval_cases p <;> first | decide | exact absurd hpr (by decide)
    have hz (p : ℕ) (hp : p ∉ s) : q.factorization p = 0 := by
      by_contra hn
      exact hp (Finsupp.mem_support_iff.mpr hn)
    have hQ : q = 2^q.factorization 2 * 3^q.factorization 3 := by
      calc
        q = _ := hd.symm
        _ = ∏ p ∈ ({2,3} : Finset ℕ), p^q.factorization p :=
          prod_subset hsub (by intro p _ hp; rw [hz p hp,pow_zero])
        _ = _ := by simp
    have hR : capacity q = weight 2 (q.factorization 2)*weight 3 (q.factorization 3) := by
      unfold capacity
      rw [prod_subset hsub (by intro p _ hp; simp [hz p hp,weight])]
      simp
    rw [hR]
    exact (smooth_two_three _ _ (hQ ▸ h24 : 2^q.factorization 2 * 3^q.factorization 3 ≠ 24)).trans_eq
      (congrArg (32 * ·) hQ.symm)

end Rudin
