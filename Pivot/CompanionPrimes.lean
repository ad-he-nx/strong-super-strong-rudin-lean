module

public import Pivot.PrimeFactors

@[expose] public section

/-!
Small prime sets. Charge each eligible prime below B once to cover the
total loss relative to log B. This avoids any restriction on the order
of the prime divisors of q.
-/
set_option autoImplicit false
noncomputable section
namespace RudinCompanion
open RudinShort

def slab (A B : ℕ) : Finset ℕ := (Finset.range B).filter fun p => p.Prime ∧ A ≤ p

theorem slab_mem {A B p : ℕ} (hp : p ∈ slab A B) : p.Prime ∧ A ≤ p ∧ p < B := by
  obtain ⟨lt,prime,lo⟩ := Finset.mem_filter.mp hp
  exact ⟨prime,lo,Finset.mem_range.mp lt⟩

theorem slab_subset {q A B : ℕ} {U : Finset ℕ} (sub : U ⊆ q.primeFactors)
    (lo : ∀ p ∈ U, A ≤ p) : U.filter (· < B) ⊆ slab A B := by
  intro p hp
  obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,
    Nat.prime_of_mem_primeFactors (sub mem),lo p mem⟩

theorem small_primes (q A : ℕ) :
    (q.primeFactors.filter (· < A)).card ≤ (slab 0 A).card :=
  Finset.card_le_card (slab_subset (Finset.Subset.refl _) (fun p _ => Nat.zero_le p))

theorem outside {q h A : ℕ} (space : h + (slab 0 A).card ≤ q.primeFactors.card) :
    ∃ U : Finset ℕ, U ⊆ q.primeFactors ∧ U.card = h ∧ ∀ p ∈ U, A ≤ p := by
  have enough : h ≤ (q.primeFactors.filter fun p => ¬ p < A).card := by
    have partition := q.primeFactors.card_filter_add_card_filter_not (· < A)
    have few := small_primes q A
    omega
  obtain ⟨U,sub,e⟩ := Finset.exists_subset_card_eq enough
  exact ⟨U,fun _ hp => (Finset.mem_filter.mp (sub hp)).1,e,
    fun _ hp => le_of_not_gt (Finset.mem_filter.mp (sub hp)).2⟩

theorem replacement {q A B : ℕ} {U : Finset ℕ} (hb : 0 < B) (sub : U ⊆ q.primeFactors)
    (lo : ∀ p ∈ U, A ≤ p) :
    ((U.card : ℝ) - ((slab A B).card:ℝ)) * Real.log B +
      Real.log ((∏ p ∈ slab A B, p : ℕ) : ℝ) ≤ ∑ p ∈ U, weight q p := by
  let c := Real.log (B:ℝ)
  have step : (∑ p ∈ U, (c - weight q p)) ≤
      ∑ p ∈ slab A B, (c - Real.log (p:ℝ)) := by
    calc
      _ ≤ ∑ p ∈ U.filter (· < B), (c - Real.log (p:ℝ)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro p hp
        have prime := Nat.prime_of_mem_primeFactors (sub hp)
        have l : Real.log p ≤ weight q p := Real.log_le_log
          (by exact_mod_cast prime.pos) (by exact_mod_cast pp_lower (sub hp))
        by_cases small : p < B
        · rw [ite_eq_left small]
          exact sub_le_sub_left l c
        · rw [ite_eq_right small]
          have u : c ≤ Real.log p := Real.log_le_log (by exact_mod_cast hb)
            (by exact_mod_cast le_of_not_gt small)
          exact sub_nonpos.mpr (u.trans l)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (slab_subset sub lo) (by
        intro p hp _
        have ep := slab_mem hp
        exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast ep.1.pos)
          (by exact_mod_cast ep.2.2.le)))
  have pos (p : ℕ) (hp : p ∈ slab A B) : (p:ℝ) ≠ 0 := by
    exact_mod_cast (slab_mem hp).1.pos.ne'
  rw [Nat.cast_prod,Real.log_prod pos]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at step
  unfold c at step
  linarith only [step]

theorem weight_floor {q A h t u : ℕ} (space : h + (slab 0 A).card ≤ q.primeFactors.card)
    (product : 2^u ≤ ∏ p ∈ slab A (2^t), p) :
    ∃ U : Finset ℕ, U ⊆ q.primeFactors ∧ U.card = h ∧
    ((h:ℝ) - ((slab A (2^t)).card:ℝ)) * ((t:ℝ) * Real.log 2) +
      (u:ℝ) * Real.log 2 ≤ ∑ p ∈ U, weight q p := by
  obtain ⟨U,sub,e,lo⟩ := outside space
  refine ⟨U,sub,e,?_⟩
  have base := replacement (B := 2^t) (by positivity) sub lo
  have more := Real.log_le_log (show (0:ℝ) < 2^u by positivity)
    (show (2:ℝ)^u ≤ ((∏ p ∈ slab A (2^t), p:ℕ):ℝ) by exact_mod_cast product)
  rw [e,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at base
  rw [Real.log_pow] at more
  exact (add_le_add le_rfl more).trans base

set_option maxRecDepth 4096
theorem count11 : (slab 0 11).card = 4 := by decide
theorem count16 : (slab 0 16).card = 6 := by decide
theorem count29 : (slab 0 29).card = 9 := by decide
theorem count64 : (slab 0 64).card = 18 := by decide

theorem product16 : 6*4^6 ≤ ∏ p ∈ slab 0 16, p := by decide

theorem first_floor {q h : ℕ} (space : h + 4 ≤ q.primeFactors.card) :
    ∃ U : Finset ℕ, U ⊆ q.primeFactors ∧ U.card = h ∧
      (5*(h:ℝ)-6) * Real.log 2 ≤ ∑ p ∈ U, weight q p := by
  obtain ⟨U,sub,e,lo⟩ := weight_floor (q:=q) (h:=h) (A:=11) (t:=5) (u:=29)
    (by rwa [count11]) (by decide)
  refine ⟨U,sub,e,?_⟩
  rw [show (slab 11 (2^5)).card = 7 by decide] at lo
  norm_num only [Nat.cast_ofNat] at lo
  linarith only [lo]

theorem second_floor {q h : ℕ} (space : h + 9 ≤ q.primeFactors.card) :
    ∃ U : Finset ℕ, U ⊆ q.primeFactors ∧ U.card = h ∧
      (5*(h:ℝ)-2) * Real.log 2 ≤ ∑ p ∈ U, weight q p := by
  obtain ⟨U,sub,e,lo⟩ := weight_floor (q:=q) (h:=h) (A:=29) (t:=5) (u:=8)
    (by rwa [count29]) (by decide)
  refine ⟨U,sub,e,?_⟩
  rw [show (slab 29 (2^5)).card = 2 by decide] at lo
  norm_num only [Nat.cast_ofNat] at lo
  linarith only [lo]

theorem third_floor {q h : ℕ} (space : h + 18 ≤ q.primeFactors.card) :
    ∃ U : Finset ℕ, U ⊆ q.primeFactors ∧ U.card = h ∧
      (6*(h:ℝ)) * Real.log 2 ≤ ∑ p ∈ U, weight q p := by
  obtain ⟨U,sub,e,lo⟩ := weight_floor (q:=q) (h:=h) (A:=64) (t:=6) (u:=0)
    (by rwa [count64]) (by decide)
  refine ⟨U,sub,e,?_⟩
  rw [show (slab 64 (2^6)).card = 0 by decide] at lo
  norm_num only [Nat.cast_ofNat,Nat.cast_zero] at lo
  linarith only [lo]

end RudinCompanion
