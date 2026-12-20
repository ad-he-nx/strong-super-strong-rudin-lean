/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Period

@[expose] public section


namespace Rudin
open RudinABC
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

theorem Chain.baseline_small (c : Chain n q a v) (hq : 0 < q)
    {r : ℕ} (hr : r ≤ n) (hu : r < 4) : baseline r ≤ v r := by
  interval_cases r
  · exact Nat.zero_le _
  · have := c.rise 0 1 (by decide) hr
    rw [show baseline 1 = 1 by decide]
    omega
  · have := c.rise 0 1 (by decide) (by omega)
    have := c.rise 1 2 (by decide) hr
    rw [show baseline 2 = 2 by decide]
    omega
  · exact c.span_three hq hr

theorem capacity_two : capacity 2 = 1 := by
  rw [capacity,Nat.prime_two.primeFactors,Finset.prod_singleton,Nat.prime_two.factorization_self]; rfl

theorem Rival.remove_period {r C : ℕ} (h : Rival (r+C) q a v)
    (he : capacity q.natAbs = C) : Rival r q a v := by
  obtain ⟨x,hx,h₁,h₂⟩ := h.period_growth he.le
  have hq := h.step
  have hlt : v r < baseline r := by
    by_contra! hh
    have hu := h₂.trans h.short
    obtain ⟨k,hk⟩ := capacity_pow q.natAbs
    rw [he] at hk
    rcases k with _|k
    · simp only [pow_zero] at hk
      rw [hk] at hu
      exact (single_period (by omega : 2 ≤ q.natAbs) hh hx).not_ge hu
    · have hsize : 2 ≤ C := by
        rw [hk]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k+1)
      have hev : Even C := ⟨2^k,by rw [hk,pow_succ]; omega⟩
      have hq' : 3 ≤ q.natAbs := by
        by_contra! hle
        rw [show q.natAbs = 2 by omega,capacity_two] at he
        omega
      have hco := runnerUp q.natAbs (by omega) (by have := h.other; omega)
      rw [he] at hco
      exact (full_period hsize hev (period_coeff hsize hq' hco) hh h₁).not_ge hu
  have hr : r ≤ r+C := by omega
  have hr' : 4 ≤ r := by
    by_contra! hbad
    exact hlt.not_ge (h.baseline_small (by omega) hr hbad)
  rw [baseline,ite_eq_right (by omega : r ≠ 3)] at hlt
  exact ⟨h.subchain hr,hr',h.step,h.positive,h.primitive,h.other,hlt.le⟩

theorem Rival.first_violation (h : Rival n q a v) :
    ∃ r : ℕ, r ≤ n ∧ r < capacity q.natAbs ∧ Rival r q a v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n (capacity q.natAbs) with hlt|hle
    · exact ⟨n,le_rfl,hlt,h⟩
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm] at hr
    have hp : 0 < capacity q.natAbs := by
      obtain ⟨i,hi⟩ := capacity_pow q.natAbs
      rw [hi]
      positivity
    subst n
    obtain ⟨k,hk,hk',h'⟩ := ih r (by omega) (h.remove_period rfl)
    exact ⟨k,by omega,hk',h'⟩

theorem Rival.capacity_lower (h : Rival n q a v) : 8 ≤ capacity q.natAbs := by
  obtain ⟨r,_,hr,h'⟩ := h.first_violation
  have := h'.many
  obtain ⟨k,hk⟩ := capacity_pow q.natAbs
  have h₀ : 3 ≤ k := by
    by_contra! hlt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 2 by omega)
    omega
  rw [hk]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h₀

theorem Rival.thirty (h : Rival n q a v) : 30 ≤ q := by
  have h₁ := Nat.pow_le_pow_left h.capacity_lower 2
  have h₂ := runnerUp q.natAbs (by have := h.step; omega) (by have := h.step; have := h.other; omega)
  have := h.step
  omega

end Rudin
