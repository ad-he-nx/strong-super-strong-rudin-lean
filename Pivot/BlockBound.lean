module

public import Pivot.BlockHeight
public import Pivot.WindowAverage

@[expose] public section

/-! An absolute upper bound from a single block, for even steps. -/
set_option autoImplicit false
noncomputable section
open Real RudinPivotTransfer RudinsConjecture
namespace RudinPivot.Block

lemma block_bound {K q L : ℕ} {z : ℝ} (pos : 0 < L) (lo : 0 < K)
    (span : L ≤ 6*((K-1)/4)+18) (nn : 0 ≤ z) (le : (K:ℝ) ≤ 402+z)
    (h : 0.011595 * log (q:ℝ) ≤ 7.04638 * log (L:ℝ) + 1.088 +
      max 9 (log (7*(L:ℝ)))) : log (q:ℝ) < 4780 + 2*z := by
  have bound : 2*(L:ℝ) ≤ 3*(K:ℝ)+33 := by
    exact_mod_cast (show 2*L ≤ 3*K+33 by omega)
  have p : 0 < (L:ℝ) := by positivity
  have limit : log (L:ℝ) ≤ 6.43 + z/400 := by
    have e := RudinWindow.tangent p (by norm_num : (0:ℝ) < 620)
    have v : log 620 ≤ 6.43 := by beal_num
    linarith only [v,e,le,bound,nn]
  have arch : max 9 (log (7*(L:ℝ))) ≤ 9 + z/400 := by
    apply max_le (by linarith only [nn])
    rw [log_mul (by norm_num) p.ne']
    have v : log 7 ≤ 2 := by beal_num
    linarith only [v,limit]
  linarith only [h,limit,arch,nn]

theorem upper {N K q a : ℕ} {z : ℝ} (hN : 6 ≤ N) (good : IsNontrivial q a)
    (even : 2 ∣ q) (score : Q N q a = K) (strict : Q N 24 1 < K)
    (nn : 0 ≤ z) (le : (K:ℝ) ≤ 402+z) : log (q:ℝ) < 4780 + 2*z := by
  obtain ⟨n,mono,hits,_,span⟩ := short_five hN score strict
  exact block_bound (Nat.sub_pos_of_lt (mono (show (0:Fin 5) < 4 by decide)))
    (Nat.zero_le _ |>.trans_lt strict) span nn le
    (even_five n q a good.1 good.2.1 even good.2.2.1 mono hits)

theorem bits {q : ℕ} (hq : 0 < q) (h : log (q:ℝ) < 4780) : q < 2^6900 := by
  have gap : log (q:ℝ) < log ((2:ℝ)^6900) := by
    rw [log_pow, Nat.cast_ofNat]
    linarith only [h,log_two_gt_d9]
  exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp gap

end RudinPivot.Block
