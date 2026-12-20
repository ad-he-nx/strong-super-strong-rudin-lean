/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Factors

@[expose] public section


/-! No lower cutoff in the number of hits. The factor criterion is
inherited by the primitive step after exact compression. -/
namespace Rudin
open RudinABC
variable {N : ℕ} {a q : ℤ}

private theorem few_reject (hq : 0 < q) (hc : columns q.natAbs ≤ 2)
    {n : ℕ} {Q A : ℤ} {u : ℕ → ℕ} (hd : Q ∣ q) (r : Rival n Q A u) : False := by
  have hd' : Q.natAbs ∣ q.natAbs := by
    obtain ⟨k,hk⟩ := hd
    exact ⟨k.natAbs,by rw [hk,Int.natAbs_mul]⟩
  have hh := columns_mono hd' (Int.natAbs_pos.mpr hq.ne')
  have := r.three_columns
  omega

theorem few_factors (hN : 6 ≤ N) (hq : 0 < q) (hc : columns q.natAbs ≤ 2) :
    QZ N q a ≤ QZ N 24 1 := by
  have hk : 4 ≤ QZ N 24 1 := (more_iff 3 N).mpr (by rw [show pos 3 = 5 by decide]; omega)
  have hl : N ≤ pos (QZ N 24 1) :=
    le_of_not_gt fun hlt => (lt_irrefl _) ((more_iff _ _).mpr hlt)
  by_contra! h
  have := (rigidity_divisor (fun _ _ _ => few_reject hq hc) hk (Nat.le_succ_of_le hl) hq h).1
  omega

theorem few_factors_jump (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q)
    (hc : columns q.natAbs ≤ 2) :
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
    exact (rigidity_divisor (fun _ _ _ => few_reject hq hc) hi le_rfl hq
      (by omega : i < QZ (pos i+1) q a)).2
  · rintro ⟨b,hb,rfl,rfl⟩
    exact scaled_count _ _ hb

theorem below_105 (hN : 6 ≤ N) (hq : 0 < q) (hl : q < 105) :
    QZ N q a ≤ QZ N 24 1 := by
  apply few_factors hN hq
  by_contra! h
  have := column_min (Int.natAbs_pos.mpr hq.ne') h
  omega

theorem below_105_jump (hN : 8 ≤ N) (hj : Jump N) (hq : 0 < q) (hl : q < 105) :
    QZ N q a = QZ N 24 1 ↔ ∃ b : ℕ, 0 < b ∧ q = 24 * (b:ℤ)^2 ∧ a = (b:ℤ)^2 := by
  apply few_factors_jump hN hj hq
  by_contra! h
  have := column_min (Int.natAbs_pos.mpr hq.ne') h
  omega

end Rudin
