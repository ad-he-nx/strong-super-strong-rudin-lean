module

public import Pivot.Five
public import Pivot.PivotTransfer

@[expose] public section
set_option autoImplicit false

namespace RudinPivot

open Real RudinPivotTransfer

/-- The height input to the independent test below length 52. -/
theorem base_power (n : Fin 5 → ℕ) (q a : ℕ) (hq : 0 < q) (ha : 0 < a)
    (cop : Nat.Coprime q a) (mono : StrictMono n) (hits : ∀ i, IsSquare (q * n i + a))
    (short : n 4 - n 0 ≤ 50) : q < 2 ^ 6000 := by
  let L := n 4 - n 0
  have p := five n q a hq ha cop mono hits
  have hi : (L:ℝ) ≤ 50 := by exact_mod_cast short
  have z : 0 < L := Nat.sub_pos_of_lt (mono (by decide : (0:Fin 5) < 4))
  have pos : 0 < (L:ℝ) := Nat.cast_pos.mpr z
  have lo : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have f := log_cap 5 pos (t:=9/16) (by norm_num) (by linarith)
  have g := log_cap 9 (show 0 < 7*(L:ℝ) by positivity) (t:=0) le_rfl (by linarith)
  norm_num only [Nat.cast_ofNat] at f g
  change 0.011595 * log (q:ℝ) ≤ 7.725 * log (L:ℝ) + 8 + max 9 (log (7*(L:ℝ))) at p
  rw [max_eq_left (show log (7*(L:ℝ)) ≤ 9 by linarith only [g])] at p
  have w : log (q:ℝ) < log ((2:ℝ) ^ 6000) := by
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [p, f, log_two_gt_d9]
  exact_mod_cast (log_lt_log_iff lo (by positivity)).mp w

end RudinPivot
