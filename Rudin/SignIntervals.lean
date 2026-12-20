/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PrimeProfiles

@[expose] public section


/-! Ten rational comparisons suffice on 314 through 2048 hits.
The global sign count bounds the right endpoint when t is very small. -/
namespace Rudin.SignData
open Real Signs

variable {m Q H : ℕ}

private theorem cap {n a b : ℕ} {x : ℝ} (hm : 314 ≤ m) (hn : m ≤ n) (hb : 0 < b)
    (hp : n^b ≤ 2^a) (hx : (a:ℝ)*0.693147181 ≤ b*x) : log (m:ℝ) ≤ x :=
  (log_le_log (by exact_mod_cast (show 0 < m by omega) : (0:ℝ) < m)
    (by exact_mod_cast hn : (m:ℝ) ≤ n)).trans (log_cap (by omega) hb hp hx)

private theorem reject (d : SignData m Q H) {W y U : ℝ} {M : ℕ}
    (hcut : Cut m Q H 5 W) (hm : M ≤ m) (hM : 32 ≤ M)
    (hy : log (m:ℝ) ≤ y) (hu : log (Q:ℝ) ≤ U)
    (hw : 2*y-0.98 ≤ W)
    (he : 32*(U-(2*y-0.98)) < (M:ℝ)*(W-(2*y-0.98))) : False := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from d.positive)
  have hl : (32:ℝ) ≤ M := by exact_mod_cast hM
  have hu' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hz : log (H:ℝ) ≤ 2*y-0.98 := by
    have := (log_span (by linarith : 0 < (m:ℝ)) (by linarith : 0 < (H:ℝ))
      (by exact_mod_cast d.span)).1
    linarith
  have h₁ := mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr (hz.trans hw))
  have h₂ := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hl)
  unfold Cut at hcut
  linarith only [hcut,h₁,h₂,hu,he]

private theorem linear (d : SignData m Q H) {W y k : ℝ} {M : ℕ}
    (hcut : Cut m Q H 5 W) (hm : M ≤ m) (hy : log (m:ℝ) ≤ y)
    (hu : log (Q:ℝ) ≤ k*log (m:ℝ)) (h : 32 ≤ M ∧ (0:ℝ) ≤ k ∧ 2*y-0.98 ≤ W ∧
      32*(k*y-(2*y-0.98)) < (M:ℝ)*(W-(2*y-0.98))) : False :=
  d.reject hcut hm h.1 hy (hu.trans (mul_le_mul_of_nonneg_left hy h.2.1)) h.2.2.1 h.2.2.2

private theorem quadratic (d : SignData m Q H) {y : ℝ} {M : ℕ}
    (hcut : Cut m Q H 5 18.36) (hm : M ≤ m) (hy : log (m:ℝ) ≤ y)
    (hu : log (Q:ℝ) ≤ 1.65*log (m:ℝ)^2) (h : 32 ≤ M ∧ 2*y-0.98 ≤ 18.36 ∧
      32*(1.65*y^2-(2*y-0.98)) < (M:ℝ)*(18.36-(2*y-0.98))) : False := by
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ m by have := h.1; omega) : (1:ℝ) ≤ m)
  exact d.reject hcut hm h.1 hy
    (hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hy 2) (by norm_num))) h.2.1 h.2.2

set_option maxHeartbeats 1400000 in
theorem intervals (d : SignData m Q H) (hm : 314 ≤ m) (hM : m ≤ 2048)
    (ht : (Q.primeFactors.card:ℝ) ≤ (m:ℝ)/2) : False := by
  have tr := d.trace hm
  have y400 (h : m ≤ 400) : log (m:ℝ) ≤ 6 :=
    cap (a:=147) (b:=17) hm h (by decide) (by decide +kernel) (by norm_num)
  have y512 (h : m ≤ 512) : log (m:ℝ) ≤ 6.24 :=
    cap (a:=9) (b:=1) hm h (by decide) (by decide) (by norm_num)
  have y704 (h : m ≤ 704) : log (m:ℝ) ≤ 6.56 :=
    cap (a:=123) (b:=13) hm h (by decide) (by decide +kernel) (by norm_num)
  have y768 (h : m ≤ 768) : log (m:ℝ) ≤ 6.65 :=
    cap (a:=163) (b:=17) hm h (by decide) (by decide +kernel) (by norm_num)
  have y1024 (h : m ≤ 1024) : log (m:ℝ) ≤ 6.94 :=
    cap (a:=10) (b:=1) hm h (by decide) (by decide) (by norm_num)
  have y2048 : log (m:ℝ) ≤ 7.63 :=
    cap (a:=11) (b:=1) hm hM (by decide) (by decide) (by norm_num)
  by_cases h₉ : Q.primeFactors.card ≤ 9
  · have hc := d.cut9 (d.nine hm)
    have hl := d.count.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h₉)
    have hu := tr.few_linear ht (k:=6.3) (by norm_num)
      (by have h : (Q.primeFactors.card:ℝ) ≤ 9 := by exact_mod_cast h₉
          linarith)
    by_cases h : m ≤ 400
    · exact d.linear hc hm (y400 h) hu (by norm_num)
    · exact d.linear hc (show 400 ≤ m by omega) (y512 hl) hu (by norm_num)
  by_cases h₁₁ : Q.primeFactors.card ≤ 11
  · have hc := d.cut10 (by omega)
    have hu := tr.few_linear ht (k:=7) (by norm_num)
      (by have h : (Q.primeFactors.card:ℝ) ≤ 11 := by exact_mod_cast h₁₁
          linarith)
    by_cases h : m ≤ 512
    · exact d.linear hc hm (y512 h) hu (by norm_num)
    by_cases h' : m ≤ 768
    · exact d.linear hc (show 512 ≤ m by omega) (y768 h') hu (by norm_num)
    by_cases h'' : m ≤ 1024
    · exact d.linear hc (show 768 ≤ m by omega) (y1024 h'') hu (by norm_num)
    have ht' : 11 ≤ Q.primeFactors.card := by
      by_contra! h
      have := d.count.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show Q.primeFactors.card ≤ 10 by omega))
      omega
    exact d.linear (d.cut11 ht') (show 1024 ≤ m by omega) y2048 hu (by norm_num)
  by_cases h₁₄ : Q.primeFactors.card ≤ 14
  · have hc := d.cut12 (by omega)
    have hu := tr.few_linear ht (k:=7.9) (by norm_num)
      (by have h : (Q.primeFactors.card:ℝ) ≤ 14 := by exact_mod_cast h₁₄
          linarith)
    by_cases h : m ≤ 768
    · exact d.linear hc hm (y768 h) hu (by norm_num)
    · exact d.linear hc (show 768 ≤ m by omega) y2048 hu (by norm_num)
  have h₁₅ : 15 ≤ Q.primeFactors.card := by omega
  have hc := d.cut15 h₁₅
  have hu := tr.few_square ht (by exact_mod_cast h₁₅)
  by_cases h : m ≤ 704
  · exact d.quadratic hc hm (y704 h) hu (by norm_num)
  · exact d.quadratic hc (show 704 ≤ m by omega) y2048 hu (by norm_num)

end Rudin.SignData
