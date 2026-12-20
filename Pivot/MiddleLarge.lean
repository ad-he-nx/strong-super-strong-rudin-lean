module

public import Pivot.MiddleSparse
public import Pivot.MiddlePrimorial
public import Pivot.MiddleGap

@[expose] public section

/-! M5 for the precise adjusted step in the window transfer. -/
set_option autoImplicit false
noncomputable section
namespace RudinMiddle
open RudinWindow

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

include r
theorem large_count (lo : 220≤K) (hi : K≤1999) :
    K ≤ R.primeFactors.card+7 := by
  have kp : 0<K := by omega
  have sl : 20 ≤ R.primeFactors.card := by
    by_cases h : K≤512
    · exact r.twenty lo h
    · have := r.thirty (by omega) hi
      omega
  have bk : Real.log (2*Y K) ≤ 2*Real.log (K:ℝ) := by
    have h : 2*Y K ≤ (K:ℝ)^2 := by
      unfold Y
      linarith only [sq_nonneg (K:ℝ)]
    have pr := Real.log_le_log (by unfold Y; positivity) h
    rw [Real.log_pow,Nat.cast_ofNat] at pr
    exact pr
  have first : Real.log (2*Y K) ≤ 15 := by
    apply fee_le (p:=3000000) kp hi (by decide)
    exact high_log 3000000 5 108 (by decide) (by decide) (by decide +kernel) (by norm_num)
  have second (small : (R.primeFactors.card:ℝ) < 30) : Real.log (2*Y K) ≤ 12.2 := by
    have h : K≤512 := by
      by_contra! big
      exact small.not_ge (by exact_mod_cast r.thirty big hi)
    apply fee_le (p:=196608) kp h (by decide)
    exact high_log 196608 5 88 (by decide) (by decide) (by decide +kernel) (by norm_num)
  have gr := gap_of_support (by exact_mod_cast lo : (220:ℝ) ≤ K)
    (by exact_mod_cast sl : (20:ℝ) ≤ R.primeFactors.card) (fee_nonneg r.many) bk
    first second (weight_minimum r.pos sl) r.full_bound
  have count : K < R.primeFactors.card+8 := by
    exact_mod_cast (show (K:ℝ) < R.primeFactors.card+8 by linarith only [gr])
  omega

theorem large_bound (lo : 220≤K) (hi : K≤1999) :
    0.96*(K:ℝ)*Real.log (K:ℝ) < Real.log (R:ℝ) := by
  have g := r.large_count lo hi
  have gap : (K:ℝ) ≤ R.primeFactors.card+7 := by exact_mod_cast g
  exact pay (by exact_mod_cast lo) (by linarith only [gap] :
    (K:ℝ)-7 ≤ R.primeFactors.card) (weight_minimum r.pos (by omega))

end Marks

theorem large : RudinWindow.M5 := by
  intro K q a lo hi hq ha cp ne dv n mono thin hits
  obtain ⟨R,rfl,⟨r⟩⟩ := build (by omega) hq ha cp ne dv n mono thin hits
  rw [show 4*R/4=R by omega]
  exact r.large_bound lo hi

end RudinMiddle
