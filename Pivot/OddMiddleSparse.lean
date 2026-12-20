module

public import Pivot.MiddleSparse
public import Pivot.OddMiddlePeriod
public import Pivot.OddMiddleProjection

@[expose] public section

/-! Apply the same six PT5 sparse intervals. -/
set_option autoImplicit false
noncomputable section
namespace RudinOddMiddle
open RudinMiddle hiding Marks

namespace Marks
open RudinWindow
variable {K R a : ℕ} (r : Marks K R a)
include r

theorem at_least {n : ℕ} (lo : 2^n<K) : n+1 ≤ R.primeFactors.card := by
  by_contra! small
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show R.primeFactors.card ≤ n by omega)
  exact lo.not_ge (r.words.trans le)

theorem twenty (lo : 220≤K) (hi : K≤512) : 20 ≤ R.primeFactors.card := by
  have many := r.at_least (n:=7) (by omega)
  have upper : r.L ≤ 98304 := by
    have h : (K:ℝ)≤512 := by exact_mod_cast hi
    apply r.L_le.trans
    unfold Y
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) h 2]
  have p := r.positive_project (j:=5) (t:=7) r.five (by decide) (by decide) (by omega)
  by_contra! small
  by_cases f : R.primeFactors.card≤10
  · exact upper.not_gt (sparse8to10 p r.L_pos many f)
  by_cases e : R.primeFactors.card≤16
  · exact upper.not_gt (sparse11to16 p r.L_pos (by omega) e)
  exact upper.not_gt (sparse17to19 p r.L_pos (by omega) (by omega))

theorem thirty (lo : 513≤K) (hi : K≤1999) : 30 ≤ R.primeFactors.card := by
  have many := r.at_least (n:=9) (by omega)
  have upper : r.L ≤ 1500000 := by
    have h : (K:ℝ)≤1999 := by exact_mod_cast hi
    apply r.L_le.trans
    unfold Y
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) h 2]
  have p := r.positive_project (j:=5) (t:=15) r.five (by decide) (by decide) (by omega)
  by_contra! small
  by_cases f : R.primeFactors.card≤12
  · exact upper.not_gt (sparse10to12 p r.L_pos many f)
  by_cases e : R.primeFactors.card≤22
  · exact upper.not_gt (sparse13to22 p r.L_pos (by omega) e)
  exact upper.not_gt (sparse23to29 p r.L_pos (by omega) (by omega))

end Marks

end RudinOddMiddle
