/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FourWeight
public import Rudin.Mod0
public import Rudin.Mod210
public import Rudin.Mod330
public import Rudin.PairCount
public import Rudin.Through42

@[expose] public section


namespace Rudin
open Finset RudinABC

private theorem recent_width {n : ℕ} (hn : 11 ≤ n) (hu : n < 16) :
    pos n^2/(4*369)+8 < n := by
  interval_cases n <;> decide

/-- Every primitive counterexample needs at least five independent sign
columns. The bound is uniform in the length and the start. -/
theorem Rival.five_columns {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}
    (h : Rival n q a v) : 5 ≤ columns q.natAbs := by
  obtain ⟨m,_,hm,r⟩ := h.shortest_prefix
  by_contra! hle
  have hh : slots q.natAbs ≤ 16 := by
    rw [slots_eq (by have := h.step; omega)]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show columns q.natAbs ≤ 4 by omega)
  have hv := r.short.trans (pos_strict.monotone (by omega : m ≤ 15))
  rw [show pos 15 = 92 by decide] at hv
  by_cases hm' : m < 11
  · have hs := r.four_step (by omega) (by omega)
    exact before11 m r.many hm' r (r.short_cap (by omega)
      (hs.trans (pow_le_pow_right₀ (by norm_num) (by decide : 45 ≤ 660))))
  obtain ⟨δ,Q,A,x,u,s⟩ := Opposite.scale r
  by_cases hQ : Q ≤ 368
  · rcases s.small_cases r Opposite.mod0 hQ with h|h
    · subst Q
      exact hm' (s.test_small hv r Opposite.mod210)
    · subst Q
      exact hm' (s.test_small hv r Opposite.mod330)
  have hl := s.pair_inequality r (by omega)
  have ht := recent_width (by omega : 11 ≤ m) (by omega)
  have he : v m^2/(4*Q) ≤ pos m^2/(4*369) := by
    exact (Nat.div_le_div_right (Nat.pow_le_pow_left r.short 2)).trans
      (Nat.div_le_div_left (by omega) (by decide))
  omega

theorem five_min {q : ℕ} (hq : 0 < q) (h : 5 ≤ columns q) : 9240 ≤ q := by
  by_cases hd : 8 ∣ q
  · obtain ⟨r,hr,rfl,hl⟩ := strip_eight (k:=4) hq h hd
    have := odd_four_min hr hl
    omega
  · rw [columns,ite_eq_right hd,add_zero] at h
    obtain ⟨d,r,hd₁,hr,rfl,hl⟩ := strip_odd (k:=4) hq h (by decide)
    exact le_trans (by decide : 9240 ≤ 11*1155) (Nat.mul_le_mul hd₁ (odd_four_min hr hl))

variable {N : ℕ} {a q : ℤ}

private theorem four_reject (hq : 0 < q) (hc : columns q.natAbs ≤ 4)
    {n : ℕ} {Q A : ℤ} {u : ℕ → ℕ} (hd : Q ∣ q) (r : Rival n Q A u) : False := by
  have hd' : Q.natAbs ∣ q.natAbs := by
    obtain ⟨k,hk⟩ := hd
    exact ⟨k.natAbs,by rw [hk,Int.natAbs_mul]⟩
  have hh := columns_mono hd' (Int.natAbs_pos.mpr hq.ne')
  have := r.five_columns
  omega

theorem four_factors (hN : 6 ≤ N) (hq : 0 < q) (hc : columns q.natAbs ≤ 4) :
    QZ N q a ≤ QZ N 24 1 := by
  have hk : 4 ≤ QZ N 24 1 := (more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega)
  have hl : N ≤ pos (QZ N 24 1) :=
    le_of_not_gt fun hlt => (lt_irrefl _) ((more_iff _ _).mpr hlt)
  by_contra! h
  have := (rigidity_divisor (fun _ _ _ => four_reject hq hc) hk (Nat.le_succ_of_le hl) hq h).1
  omega

theorem four_factors_jump (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hc : columns q.natAbs ≤ 4) :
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
    exact (rigidity_divisor (fun _ _ _ => four_reject hq hc) hi le_rfl hq
      (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

theorem below_9240 (hN : 6 ≤ N) (hq : 0 < q) (hl : q < 9240) :
    QZ N q a ≤ QZ N 24 1 := by
  apply four_factors hN hq
  by_contra! h
  have := five_min (Int.natAbs_pos.mpr hq.ne') h
  omega

theorem below_9240_jump (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q) (hl : q < 9240) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  apply four_factors_jump hN hj hq
  by_contra! h
  have := five_min (Int.natAbs_pos.mpr hq.ne') h
  omega

end Rudin
