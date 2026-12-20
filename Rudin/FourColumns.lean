/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.DoubleCount

@[expose] public section


namespace Rudin
open Finset RudinABC

theorem strip_odd {q k : ℕ} (hq : 0 < q)
    (h : k+1 ≤ (q.primeFactors.erase 2).card) (h₃ : 3 ≤ k) :
    ∃ d r : ℕ, 11 ≤ d ∧ 0 < r ∧ q = d*r ∧ k ≤ (r.primeFactors.erase 2).card := by
  have hex : ∃ p ∈ q.primeFactors.erase 2, 11 ≤ p := by
    by_contra! hle
    have hh : q.primeFactors.erase 2 ⊆ ({3,5,7}:Finset ℕ) := by
      intro p hp
      have hl := hle p hp
      obtain ⟨hn,hp⟩ := mem_erase.mp hp
      have hm := Nat.prime_of_mem_primeFactors hp
      revert hn hm
      interval_cases p <;> decide
    have := card_le_card hh
    rw [show ({3,5,7}:Finset ℕ).card = 3 by decide] at this
    omega
  obtain ⟨p,hp,hl⟩ := hex
  have hm := (mem_erase.mp hp).2
  obtain ⟨r,hr⟩ := Nat.dvd_of_mem_primeFactors hm
  have hr' : r ≠ 0 := by intro he; simp [he] at hr; omega
  refine ⟨p,r,hl,by omega,hr,?_⟩
  have hh : (q.primeFactors.erase 2).erase p ⊆ r.primeFactors.erase 2 := by
    intro t ht
    obtain ⟨htp,ht⟩ := mem_erase.mp ht
    obtain ⟨hn,ht⟩ := mem_erase.mp ht
    obtain ⟨ht',hd,_⟩ := Nat.mem_primeFactors.mp ht
    have hc := (Nat.coprime_primes ht' (Nat.prime_of_mem_primeFactors hm)).mpr htp
    rw [hr] at hd
    exact mem_erase.mpr ⟨hn,Nat.mem_primeFactors.mpr ⟨ht',hc.dvd_of_dvd_mul_left hd,hr'⟩⟩
  have := card_le_card hh
  rw [card_erase_of_mem hp] at this
  omega

theorem strip_eight {q k : ℕ} (hq : 0 < q) (h : k+1 ≤ columns q) (hd : 8 ∣ q) :
    ∃ r : ℕ, 0 < r ∧ q = 8*r ∧ k ≤ (r.primeFactors.erase 2).card := by
  have hh := hd
  obtain ⟨r,hr⟩ := hd
  have hr' : 0 < r := by omega
  refine ⟨r,hr',hr,?_⟩
  rw [columns,ite_eq_left hh] at h
  have hu : q.primeFactors.erase 2 ⊆ r.primeFactors.erase 2 := by
    intro t ht
    obtain ⟨hn,ht⟩ := mem_erase.mp ht
    obtain ⟨ht',hd,_⟩ := Nat.mem_primeFactors.mp ht
    have hc : t.Coprime 8 := ((Nat.coprime_primes ht' Nat.prime_two).mpr hn).pow_right 3
    rw [hr] at hd
    exact mem_erase.mpr ⟨hn,Nat.mem_primeFactors.mpr ⟨ht',hc.dvd_of_dvd_mul_left hd,hr'.ne'⟩⟩
  exact le_trans (by omega : k ≤ (q.primeFactors.erase 2).card) (card_le_card hu)

theorem odd_four_min {q : ℕ} (hq : 0 < q) (h : 4 ≤ (q.primeFactors.erase 2).card) :
    1155 ≤ q := by
  obtain ⟨d,r,hd,hr,rfl,hl⟩ := strip_odd (k:=3) hq h le_rfl
  exact Nat.mul_le_mul hd (column_min hr (by unfold columns; omega))

theorem four_min {q : ℕ} (hq : 0 < q) (h : 4 ≤ columns q) : 840 ≤ q := by
  by_cases hd : 8 ∣ q
  · obtain ⟨r,hr,rfl,hl⟩ := strip_eight (k:=3) hq h hd
    have := column_min hr (by unfold columns; omega)
    omega
  · rw [columns,ite_eq_right hd,add_zero] at h
    have := odd_four_min hq h
    omega

variable {N : ℕ} {a q : ℤ}

private theorem three_reject (hq : 0 < q) (hc : columns q.natAbs ≤ 3)
    {n : ℕ} {Q A : ℤ} {u : ℕ → ℕ} (hd : Q ∣ q) (r : Rival n Q A u) : False := by
  have hd' : Q.natAbs ∣ q.natAbs := by
    obtain ⟨k,hk⟩ := hd
    exact ⟨k.natAbs,by rw [hk,Int.natAbs_mul]⟩
  have hh := columns_mono hd' (Int.natAbs_pos.mpr hq.ne')
  have := r.four_columns
  omega

theorem three_factors (hN : 6 ≤ N) (hq : 0 < q) (hc : columns q.natAbs ≤ 3) :
    QZ N q a ≤ QZ N 24 1 := by
  have hk : 4 ≤ QZ N 24 1 := (more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega)
  have hl : N ≤ pos (QZ N 24 1) :=
    le_of_not_gt fun hlt => (lt_irrefl _) ((more_iff _ _).mpr hlt)
  by_contra! h
  have := (rigidity_divisor (fun _ _ _ => three_reject hq hc) hk (Nat.le_succ_of_le hl) hq h).1
  omega

theorem three_factors_jump (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hc : columns q.natAbs ≤ 3) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := (jump_iff N).mp hj
    have hi : 4 ≤ i := by
      by_contra! hu
      have hh := pos_strict.monotone (show i ≤ 3 by omega)
      rw [show pos 3 = 5 by decide] at hh
      omega
    rw [reference_count] at he
    exact (rigidity_divisor (fun _ _ _ => three_reject hq hc) hi le_rfl hq
      (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

theorem below_840 (hN : 6 ≤ N) (hq : 0 < q) (hl : q < 840) :
    QZ N q a ≤ QZ N 24 1 := by
  apply three_factors hN hq
  by_contra! h
  have := four_min (Int.natAbs_pos.mpr hq.ne') h
  omega

theorem below_840_jump (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q) (hl : q < 840) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  apply three_factors_jump hN hj hq
  by_contra! h
  have := four_min (Int.natAbs_pos.mpr hq.ne') h
  omega

end Rudin
