/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.ShortPeriod

@[expose] public section


namespace Rudin
open Finset

/-- Count distinct odd prime factors and count 2 just when 8 divides q. -/
def columns (q : ℕ) := (q.primeFactors.erase 2).card + if 8 ∣ q then 1 else 0

theorem slots_eq {q : ℕ} (hq : 0 < q) : slots q = 2^columns q := by
  let f := fun p => weight p (q.factorization p)
  have he : (∏ p ∈ q.primeFactors.erase 2, f p) = 2^(q.primeFactors.erase 2).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨hne,hm⟩ := mem_erase.mp hp
    have hh : q.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hm
    simp [f,weight,hh,hne]
  have h₄ : 4 ∣ q ↔ 2 ≤ q.factorization 2 := Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hq.ne'
  have h₈ : 8 ∣ q ↔ 3 ≤ q.factorization 2 := Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) hq.ne'
  have hc : capacity q = f 2 * 2^(q.primeFactors.erase 2).card := by
    rw [←he]
    change (∏ p ∈ q.primeFactors, f p) = _
    by_cases h : 2 ∈ q.primeFactors
    · exact (mul_prod_erase _ f h).symm
    · have h' : q.factorization 2 = 0 := by
        by_contra hn
        exact h (Finsupp.mem_support_iff.mpr hn)
      rw [erase_eq_of_notMem h,show f 2 = 1 by simp [f,weight,h'],one_mul]
  rw [slots,columns,hc,pow_add]
  simp only [f,weight,ite_true]
  split_ifs <;> norm_num <;> omega

theorem columns_mono {q r : ℕ} (h : q ∣ r) (hr : 0 < r) : columns q ≤ columns r := by
  have hh : q.primeFactors.erase 2 ⊆ r.primeFactors.erase 2 :=
    erase_subset_erase _ (Nat.primeFactors_mono h hr.ne')
  apply Nat.add_le_add (card_le_card hh)
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (h₂ (h₁.trans h)).elim
  · decide
  · decide

theorem Rival.three_columns {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}
    (h : Rival n q a v) : 3 ≤ columns q.natAbs := by
  obtain ⟨r,_,hr,h'⟩ := h.shortest_prefix
  have := h'.many
  rw [slots_eq (by have := h.step; omega)] at hr
  by_contra! hle
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show columns q.natAbs ≤ 2 by omega)
  omega

private theorem odd_member {q p : ℕ} (h : p ∈ q.primeFactors.erase 2) :
    p.Prime ∧ p ∣ q ∧ 3 ≤ p ∧ p%2 = 1 := by
  obtain ⟨hn,hp⟩ := mem_erase.mp h
  have hm := Nat.prime_of_mem_primeFactors hp
  exact ⟨hm,Nat.dvd_of_mem_primeFactors hp,by have := hm.two_le; omega,
    hm.eq_two_or_odd.resolve_left hn⟩

theorem column_min {q : ℕ} (hq : 0 < q) (h : 3 ≤ columns q) : 105 ≤ q := by
  unfold columns at h
  split at h
  next hd =>
    obtain ⟨t,ht,he⟩ := exists_subset_card_eq (show 2 ≤ (q.primeFactors.erase 2).card by omega)
    obtain ⟨p,r,hn,rfl⟩ := card_eq_two.mp he
    obtain ⟨hp,hp',hp₀,hp₁⟩ := odd_member (ht (show p ∈ ({p,r}:Finset ℕ) by simp))
    obtain ⟨hr,hr',hr₀,hr₁⟩ := odd_member (ht (show r ∈ ({p,r}:Finset ℕ) by simp))
    have hpr := ((Nat.coprime_primes hp hr).mpr hn).mul_dvd_of_dvd_of_dvd hp' hr'
    have hc : (2^3).Coprime (p*r) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ p) |>.mul_right
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ r))).pow_left 3
    have hl := Nat.le_of_dvd hq (hc.mul_dvd_of_dvd_of_dvd hd hpr)
    have h₅ : 15 ≤ p*r := by
      rcases (show 5 ≤ p ∨ 5 ≤ r by omega) with hh|hh
      · exact Nat.mul_le_mul hh hr₀
      · exact Nat.mul_le_mul hp₀ hh
    omega
  next hd =>
    obtain ⟨t,ht,he⟩ := exists_subset_card_eq (show 3 ≤ (q.primeFactors.erase 2).card by omega)
    obtain ⟨p,r,s,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp he
    obtain ⟨hp,hp',hp₀,hp₁⟩ := odd_member (ht (show p ∈ ({p,r,s}:Finset ℕ) by simp))
    obtain ⟨hr,hr',hr₀,hr₁⟩ := odd_member (ht (show r ∈ ({p,r,s}:Finset ℕ) by simp))
    obtain ⟨hs,hs',hs₀,hs₁⟩ := odd_member (ht (show s ∈ ({p,r,s}:Finset ℕ) by simp))
    have hpr := ((Nat.coprime_primes hp hr).mpr h₁).mul_dvd_of_dvd_of_dvd hp' hr'
    have hc := ((Nat.coprime_primes hp hs).mpr h₂).mul_left ((Nat.coprime_primes hr hs).mpr h₃)
    apply le_trans _ (Nat.le_of_dvd hq (hc.mul_dvd_of_dvd_of_dvd hpr hs'))
    have H (a b c : ℕ) (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) : 105 ≤ a*b*c :=
      Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    rcases (show 5 ≤ r ∧ 7 ≤ s ∨ 5 ≤ s ∧ 7 ≤ r ∨ 5 ≤ p ∧ 7 ≤ s ∨
      5 ≤ s ∧ 7 ≤ p ∨ 5 ≤ p ∧ 7 ≤ r ∨ 5 ≤ r ∧ 7 ≤ p by omega) with
      z|z|z|z|z|z
    · exact H _ _ _ hp₀ z.1 z.2
    · convert H _ _ _ hp₀ z.1 z.2 using 1; ring
    · convert H _ _ _ hr₀ z.1 z.2 using 1; ring
    · convert H _ _ _ hr₀ z.1 z.2 using 1; ring
    · convert H _ _ _ hs₀ z.1 z.2 using 1; ring
    · convert H _ _ _ hs₀ z.1 z.2 using 1; ring

end Rudin
