/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.HalfPeriod

@[expose] public section


namespace Rudin
open RudinABC
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

/-- The shorter period contributes half as many residue classes. -/
def slots (t : ℕ) := if 4 ∣ t then capacity t / 2 else capacity t

theorem Rival.remove_half {r C Q : ℕ} (h : Rival (r+C) q a v)
    (ht : q.natAbs = 4*Q) (he : capacity q.natAbs = 2*C) : Rival r q a v := by
  have hq : 0 < q := by have := h.step; omega
  have hq' : 3 ≤ Q := by have := h.thirty; omega
  have hC : 2 ≤ C := by have := h.capacity_lower; omega
  have hev : Even C := by
    obtain ⟨k,hk⟩ := capacity_pow q.natAbs
    rw [he] at hk
    rcases k with _|k
    · norm_num at hk
    rw [pow_succ'] at hk
    rcases k with _|k
    · norm_num at hk; omega
    exact ⟨2^k,by rw [pow_succ] at hk; omega⟩
  have hco := runnerUp q.natAbs (by omega) (by have := h.other; omega)
  rw [he,ht] at hco
  have hbound := period_coeff hC hq' (by linarith only [hco])
  obtain ⟨x,hx,hr⟩ := h.roots hq
  have hl := hx r (by omega)
  have hu := hx (r+C) le_rfl
  have hQ : q = 4*(Q:ℤ) := by omega
  have hstep := h.half_period hq h.primitive ht he x hx hr
  have h₁ : 4*Q*v r < (x r)^2 := by
    have hh : q*(v r:ℤ) < (x r:ℤ)^2 := by have := h.positive; omega
    rw [hQ] at hh
    exact_mod_cast hh
  have h₂ : v r + Q + x r ≤ v (r+C) := by
    have hs : ((x r:ℤ) + 2*Q)^2 ≤ (x (r+C):ℤ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left hstep 2
    have hb : (v r:ℤ)+Q+x r ≤ (v (r+C):ℤ) := by
      apply le_of_mul_le_mul_left _ hq
      rw [hQ] at hl hu ⊢
      linarith only [hs,hl,hu]
    exact_mod_cast hb
  have hlt : v r < baseline r := by
    by_contra! hh
    exact (half_bound hC hev hbound hh h₁).not_ge (h₂.trans h.short)
  have hr' : 4 ≤ r := by
    by_contra! hbad
    exact hlt.not_ge (h.baseline_small hq (by omega) hbad)
  rw [baseline,ite_eq_right (by omega : r ≠ 3)] at hlt
  exact ⟨h.subchain (by omega),hr',h.step,h.positive,h.primitive,h.other,hlt.le⟩

theorem Rival.shortest_prefix (h : Rival n q a v) :
    ∃ r : ℕ, r ≤ n ∧ r < slots q.natAbs ∧ Rival r q a v := by
  by_cases hd : 4 ∣ q.natAbs
  case neg => simpa [slots,hd] using h.first_violation
  obtain ⟨Q,hQ⟩ := hd
  have he : capacity q.natAbs = 2*slots q.natAbs := by
    obtain ⟨k,hk⟩ := capacity_pow q.natAbs
    have hd' : 4 ∣ q.natAbs := ⟨Q,hQ⟩
    rw [slots,ite_eq_left hd',hk]
    rcases k with _|k
    · have := h.capacity_lower
      norm_num at hk
      omega
    · rw [pow_succ]; omega
  have hp : 0 < slots q.natAbs := by have := h.capacity_lower; omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n (slots q.natAbs) with hlt|hle
    · exact ⟨n,le_rfl,hlt,h⟩
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm] at hr
    subst n
    obtain ⟨k,hk,hk',h'⟩ := ih r (by omega) (h.remove_half hQ he)
    exact ⟨k,by omega,hk',h'⟩

theorem Rival.single_window (h : Rival n q a v) :
    ∃ (m b : ℕ) (u : ℕ → ℕ), m ≤ n ∧ m < slots q.natAbs ∧ 0 < b ∧ b < q.natAbs ∧
      Rival m q ((b:ℤ)^2) u := by
  obtain ⟨m,hm,hl,hh⟩ := h.shortest_prefix
  obtain ⟨b,u,hb,hb',hu,_⟩ := hh.reduce_root
  exact ⟨m,b,u,hm,hl,hb,hb',hu⟩

end Rudin
