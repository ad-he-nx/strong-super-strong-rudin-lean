module

public import Pivot.MiddleStock
public import Pivot.MiddleShortPeriod

@[expose] public section

/-! Six exact intervals replace the concavity interpolation for small
supports in M5. Each uses the lower endpoint for the five largest
weight floor and the upper endpoint in the exponent. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace RudinMiddle

theorem sparse8to10 {R : ℕ} {X : ℝ} (p : Project R 5 7 X) (pos : 0<X)
    (low : 8 ≤ R.primeFactors.card) (high : R.primeFactors.card ≤ 10) : (98304:ℝ)<X := by
  have f : Floor 8 5 323323 := stock 7 20 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact_mod_cast p.power (z:=98304) pos f low high (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem sparse11to16 {R : ℕ} {X : ℝ} (p : Project R 5 7 X) (pos : 0<X)
    (low : 11 ≤ R.primeFactors.card) (high : R.primeFactors.card ≤ 16) : (98304:ℝ)<X := by
  have f : Floor 11 5 6678671 := stock 17 32 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact_mod_cast p.power (z:=98304) pos f low high (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem sparse17to19 {R : ℕ} {X : ℝ} (p : Project R 5 7 X) (pos : 0<X)
    (low : 17 ≤ R.primeFactors.card) (high : R.primeFactors.card ≤ 19) : (98304:ℝ)<X := by
  have f : Floor 17 5 259106347 := stock 41 60 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact_mod_cast p.power (z:=98304) pos f low high (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem sparse10to12 {R : ℕ} {X : ℝ} (p : Project R 5 15 X) (pos : 0<X)
    (low : 10 ≤ R.primeFactors.card) (high : R.primeFactors.card ≤ 12) : (1500000:ℝ)<X := by
  have f : Floor 10 5 2800733 := stock 13 30 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact_mod_cast p.power (z:=1500000) pos f low high (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem sparse13to22 {R : ℕ} {X : ℝ} (p : Project R 5 15 X) (pos : 0<X)
    (low : 13 ≤ R.primeFactors.card) (high : R.primeFactors.card ≤ 22) : (1500000:ℝ)<X := by
  have f : Floor 13 5 31367009 := stock 23 42 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact_mod_cast p.power (z:=1500000) pos f low high (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

theorem sparse23to29 {R : ℕ} {X : ℝ} (p : Project R 5 15 X) (pos : 0<X)
    (low : 23 ≤ R.primeFactors.card) (high : R.primeFactors.card ≤ 29) : (1500000:ℝ)<X := by
  have f : Floor 23 5 2276990377 := stock 67 84 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact_mod_cast p.power (z:=1500000) pos f low high (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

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
end RudinMiddle
