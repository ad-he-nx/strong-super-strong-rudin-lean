module

public import Pivot.MiddleEdge
public import Pivot.MiddleStock

@[expose] public section

/-! Logarithm and support tests for s = 11 (K≤32) and 12..17 (K≤64).
All primality, power and rational comparisons use Lean proofs. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 20000
noncomputable section
namespace RudinMiddle
open RudinWindow

theorem width22 : logWindow 22 ≤ 5.9 := by
  have z : Real.log (2*Y 22) ≤ 5.9 :=
    fee_le (p:=363) (by decide) le_rfl (by decide)
      (high_log 363 43 366 (by decide) (by decide) (by decide +kernel) (by norm_num))
  simpa only [Y,logWindow,Nat.cast_ofNat] using z

theorem width26 : logWindow 26 ≤ 6.23 := by
  have z : Real.log (2*Y 26) ≤ 6.23 :=
    fee_le (p:=507) (by decide) le_rfl (by decide)
      (high_log 507 71 638 (by decide) (by decide) (by decide +kernel) (by norm_num))
  simpa only [Y,logWindow,Nat.cast_ofNat] using z

theorem width32 : logWindow 32 ≤ 6.65 := by
  have z : Real.log (2*Y 32) ≤ 6.65 :=
    fee_le (p:=768) (by decide) le_rfl (by decide)
      (high_log 768 17 163 (by decide) (by decide) (by decide +kernel) (by norm_num))
  simpa only [Y,logWindow,Nat.cast_ofNat] using z

theorem width64 : logWindow 64 ≤ 8.031 := by
  have z : Real.log (2*Y 64) ≤ 8.031 :=
    fee_le (p:=3072) (by decide) le_rfl (by decide)
      (high_log 3072 29 336 (by decide) (by decide) (by decide +kernel) (by norm_num))
  simpa only [Y,logWindow,Nat.cast_ofNat] using z

namespace Marks
variable {K R a : ℕ} (r : Marks K R a)

include r
theorem reject_tail {s b j w : ℕ} {c v : ℝ} (f : Floor s j w)
    (low : c ≤ Real.log (w:ℝ)) (pos : 0 ≤ c)
    (count : R.primeFactors.card=s) (hi : K≤b) (sd : 4≤s) (su : s≤17)
    (size : j+4=s) (max : b≤64) (win : logWindow (b:ℝ) ≤ v)
    (ll : (63/64)*((s:ℝ)-4)*(22-5)*5.9^2 < ((22:ℝ)-1-s)*c^2)
    (rr : (63/64)*((s:ℝ)-4)*((b:ℝ)-5)*v^2 < ((b:ℝ)-1-s)*c^2) : False := by
  obtain ⟨U,sub,car,sum⟩ := f R count.ge
  have bd := r.tail_bound sub (by omega)
  rw [count] at bd
  exact no_tail (by exact_mod_cast r.many : (22:ℝ)≤K) (by exact_mod_cast hi : (K:ℝ)≤b)
    (by exact_mod_cast max) (by exact_mod_cast sd : (4:ℝ)≤s) (by exact_mod_cast su)
    width22 win ll rr pos (low.trans sum) bd

theorem tail11 (hi : K≤32) (count : R.primeFactors.card=11) : False := by
  have f : Floor 11 7 955049953 := stock 11 32 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have low := low_log 955049953 17 507 (c:=20.67) (by decide) (by decide +kernel) (by norm_num)
  exact r.reject_tail (v:=6.65) f low (by norm_num) count hi (by decide) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using width32) (by norm_num) (by norm_num)

theorem tail12 (hi : K≤64) (count : R.primeFactors.card=12) : False := by
  have f : Floor 12 8 35336848261 := stock 11 38 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have low := low_log 35336848261 25 876 (c:=24.28) (by decide) (by decide +kernel) (by norm_num)
  exact r.reject_tail (v:=8.031) f low (by norm_num) count hi (by decide) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using width64) (by norm_num) (by norm_num)

theorem tail13 (hi : K≤64) (count : R.primeFactors.card=13) : False := by
  have f : Floor 13 9 1448810778701 := stock 11 42 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have low := low_log 1448810778701 48 1939 (c:=28) (by decide) (by decide +kernel) (by norm_num)
  exact r.reject_tail (v:=8.031) f low (by norm_num) count hi (by decide) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using width64) (by norm_num) (by norm_num)

theorem tail14 (hi : K≤64) (count : R.primeFactors.card=14) : False := by
  have f : Floor 14 10 62298863484143 := stock 11 44 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have low := low_log 62298863484143 17 779 (c:=31.76) (by decide) (by decide +kernel) (by norm_num)
  exact r.reject_tail (v:=8.031) f low (by norm_num) count hi (by decide) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using width64) (by norm_num) (by norm_num)

theorem tail15 (hi : K≤64) (count : R.primeFactors.card=15) : False := by
  have f : Floor 15 11 2928046583754721 := stock 11 48 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have low := low_log 2928046583754721 8 411 (c:=35.61) (by decide) (by decide +kernel) (by norm_num)
  exact r.reject_tail (v:=8.031) f low (by norm_num) count hi (by decide) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using width64) (by norm_num) (by norm_num)

theorem tail16 (hi : K≤64) (count : R.primeFactors.card=16) : False := by
  have f : Floor 16 12 155186468939000213 := stock 11 54 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have low := low_log 155186468939000213 19 1085 (c:=39.58) (by decide) (by decide +kernel) (by norm_num)
  exact r.reject_tail (v:=8.031) f low (by norm_num) count hi (by decide) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using width64) (by norm_num) (by norm_num)

theorem tail17 (hi : K≤64) (count : R.primeFactors.card=17) : False := by
  have f : Floor 17 13 9156001667401012567 := stock 11 60 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have low := low_log 9156001667401012567 84 5291 (c:=43.66) (by decide) (by decide +kernel) (by norm_num)
  exact r.reject_tail (v:=8.031) f low (by norm_num) count hi (by decide) (by decide) (by decide)
    (by decide) (by simpa only [Nat.cast_ofNat] using width64) (by norm_num) (by norm_num)

theorem eleven (hi : K≤64) (small : R.primeFactors.card≤17) :
    R.primeFactors.card≤11 := by
  by_contra! big
  have floor : 12 ≤ R.primeFactors.card := by omega
  interval_cases h : R.primeFactors.card
  · exact r.tail12 hi h
  · exact r.tail13 hi h
  · exact r.tail14 hi h
  · exact r.tail15 hi h
  · exact r.tail16 hi h
  · exact r.tail17 hi h

theorem ten (hi : K≤32) (small : R.primeFactors.card≤17) :
    R.primeFactors.card≤10 := by
  have bound := r.eleven (by omega) small
  by_contra! big
  exact r.tail11 hi (by omega)

end Marks
end RudinMiddle
