module

public import Pivot.Select
public import Pivot.Estimate
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
Quantitative five-hit theorem. The span refers to the original five
indices. There is no upper bound on the start, step or length.
-/

set_option autoImplicit false

open Real
namespace RudinPivot

/-- The full logarithmic estimate at the span of any five square hits. -/
theorem five (n : Fin 5 → ℕ) (q a : ℕ) (hq : 0 < q) (ha : 0 < a)
    (cop : Nat.Coprime q a) (mono : StrictMono n)
    (hits : ∀ i, IsSquare (q * n i + a)) :
    0.011595 * log (q : ℝ) ≤
      7.725 * log ((n 4 - n 0 : ℕ) : ℝ) + 8 +
        max 9 (log (7 * ((n 4 - n 0 : ℕ) : ℝ))) := by
  obtain ⟨d⟩ := select n q a hq ha cop mono hits
  exact estimate d

/-- A uniform power bound, valid down to the minimum possible span. -/
theorem power {q L : ℕ} (D : Data q L) : q < L ^ 1725 := by
  have pos : (0:ℝ) < L := by exact_mod_cast D.largePos
  have step : (0:ℝ) < q := by exact_mod_cast D.step
  have four : (2:ℝ)^2 ≤ L := by
    norm_num
    exact_mod_cast D.wide
  have lo := log_le_log (show (0:ℝ)<2^2 by norm_num) four
  rw [log_pow] at lo
  have hi := log_le_log (by norm_num : (0:ℝ)<7) (show (7:ℝ) ≤ 2^3 by norm_num)
  rw [log_pow] at hi
  norm_num only [Nat.cast_ofNat] at lo hi
  have e := estimate D
  rw [log_mul (by norm_num) pos.ne'] at e
  have r : log (q:ℝ) < log ((L:ℝ)^1725) := by
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    rcases le_total (9:ℝ) (log 7 + log (L:ℝ)) with h|h
    · rw [max_eq_right h] at e
      linarith only [e,lo,hi,Real.log_two_gt_d9,Real.log_two_lt_d9]
    rw [max_eq_left h] at e
    linarith only [e,lo,Real.log_two_gt_d9]
  exact_mod_cast (Real.log_lt_log_iff step (by positivity)).mp r

theorem five_power (n : Fin 5 → ℕ) (q a : ℕ) (hq : 0 < q) (ha : 0 < a)
    (cop : Nat.Coprime q a) (mono : StrictMono n)
    (hits : ∀ i, IsSquare (q * n i + a)) : q < (n 4 - n 0) ^ 1725 := by
  obtain ⟨d⟩ := select n q a hq ha cop mono hits
  exact power d

end RudinPivot
