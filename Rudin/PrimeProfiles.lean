/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PrimeTable
public import Rudin.SignData
public import Rudin.LogBounds
public import Rudin.Trace

@[expose] public section


/-! Prime-product certificates for the trace and compression estimates.
All closed integer comparisons are evaluated by kernel reduction. -/
namespace Rudin
open Finset Real Signs

namespace SignData
variable {m Q H : ℕ}

theorem nine (d : SignData m Q H) (hm : 314 ≤ m) : 9 ≤ Q.primeFactors.card := by
  by_contra! h
  have hh := d.count.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Q.primeFactors.card ≤ 8 by omega))
  omega

private theorem lin {k e s : ℕ} (hQ : 0 < Q)
    (h : (tbl (2^k)).1 = s ∧ 2^e ≤ (tbl (2^k)).2) :
    ((e:ℝ)+((Q.primeFactors.card:ℝ)-s)*k) * log 2 ≤ log (Q:ℝ) := by
  have hl := lower_total (by positivity : 0 < 2^k) hQ
  rw [h.1,Nat.cast_pow,Nat.cast_ofNat,log_pow] at hl
  have hp := log_le_log (by positivity : (0:ℝ) < 2^e)
    (by exact_mod_cast h.2 : (2:ℝ)^e ≤ (tbl (2^k)).2)
  rw [log_pow] at hp
  linarith only [hl,hp]

private theorem lin' {k e s : ℕ} (hQ : 0 < Q)
    (h : (tbl (2^k)).1 = s ∧ 2^e ≤ (tbl (2^k)).2)
    (hpos : 0 ≤ (e:ℝ)+((Q.primeFactors.card:ℝ)-s)*k) :
    ((e:ℝ)+((Q.primeFactors.card:ℝ)-s)*k) * 0.693 ≤ log (Q:ℝ) :=
  (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (0.693:ℝ) ≤ log 2) hpos).trans
    (lin hQ h)

theorem trace (d : SignData m Q H) (hm : 314 ≤ m) :
    Trace m Q.primeFactors.card (log Q) (log m) := by
  have hm' : (314:ℝ) ≤ m := by exact_mod_cast hm
  have ht : (9:ℝ) ≤ Q.primeFactors.card := by exact_mod_cast d.nine hm
  have hh : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from d.positive)
  have hp := d.positive.trans d.large
  have hq : (1:ℝ) < Q := by exact_mod_cast (show 1 < Q by have := d.positive; have := d.large; omega)
  have h₁ := lin' (k:=6) (e:=76) (s:=18) hp (by decide +kernel)
  have h₂ := lin' (k:=7) (e:=161) (s:=31) hp (by decide +kernel)
  have h₃ := lin' (k:=9) (e:=702) (s:=97) hp (by decide +kernel)
  have h₄ := lin' (k:=11) (e:=2864) (s:=309) hp large_table
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄
  refine ⟨hm',ht,by linarith [log_min hm'],log_sq_window hm',?_,log_pos hq,?_,?_,?_,?_,?_⟩
  · have hu := (log_span (by linarith : 0 < (m:ℝ)) (by linarith : 0 < (H:ℝ))
      (by exact_mod_cast d.span)).2
    have hl := log_nonneg (by linarith : 1 ≤ 2*(H:ℝ))
    have hu' := pow_le_pow_left₀ hl hu 2
    have he := mul_le_mul_of_nonneg_left hu'
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q.primeFactors.card) (by linarith : 0 ≤ (m:ℝ)-1))
    linarith only [d.rank,he]
  · intro h; linarith only [h,h₁ (by linarith)]
  · intro h; linarith only [h,h₂ (by linarith)]
  · intro h; linarith only [h,h₃ (by linarith)]
  · intro h; linarith only [h,h₄ (by linarith)]
  · intro h; linarith only [h,h₄ (by linarith)]

def Cut (m Q H b : ℕ) (W : ℝ) : Prop :=
  (m:ℝ)*(W-log H) ≤ 2^b*(log Q-log H)

theorem cut {K l b j : ℕ} {W : ℝ} (d : SignData m Q H) (hk : 0 < K) (hl : l ≤ K)
    (hc : (tbl l).1+b+j ≤ Q.primeFactors.card) (hn : b+(tbl l).1 = (tbl K).1)
    (hw : W ≤ log ((tbl K).2:ℝ)-log ((tbl l).2:ℝ)) (hx : 3.46 ≤ log (K:ℝ) ∨ j = 0) :
    Cut m Q H (b+j) (W+3.46*j) := by
  obtain ⟨T,ht,he,hu⟩ := lower_some (b:=b+j) hk hl (by omega : (tbl l).1+(b+j) ≤ Q.primeFactors.card)
  have h₁ : (j:ℝ)*3.46 ≤ (j:ℝ)*log (K:ℝ) := by
    rcases hx with h|h
    · exact mul_le_mul_of_nonneg_left h (by positivity)
    · rw [h]; simp
  rw [← hn,Nat.cast_add,Nat.cast_add,show (b:ℝ)+j+(tbl l).1-((b:ℝ)+(tbl l).1) = j by ring] at hu
  have hh := d.compress T ht
  rw [he] at hh
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [h₁,hw,hu] :
    W+3.46*j-log H ≤ (∑ p ∈ T, wt Q p)-log H) (by positivity : 0 ≤ (m:ℝ))) hh

private theorem cut5 {K l t a b : ℕ} {W : ℝ} (d : SignData m Q H) (ht : t ≤ Q.primeFactors.card)
    (h : 0 < K ∧ l ≤ K ∧ (tbl l).1+5 = t ∧ 5+(tbl l).1 = (tbl K).1 ∧
      0 < (tbl l).2 ∧ 0 < b ∧ 2^a*(tbl l).2^b ≤ (tbl K).2^b)
    (hw : b*W ≤ (a:ℝ)*0.693147180) : Cut m Q H 5 W := by
  obtain ⟨hk,hl,hc,hn,hd,hb,hp⟩ := h
  simpa only [Nat.cast_zero,mul_zero,add_zero] using
    d.cut (b:=5) (j:=0) hk hl (by omega) hn (log_floor hd hb hp hw) (Or.inr rfl)

theorem cut9 (d : SignData m Q H) (h : 9 ≤ Q.primeFactors.card) : Cut m Q H 5 13.87 :=
  d.cut5 (K:=24) (l:=8) (a:=1081) (b:=54) h (by decide +kernel) (by norm_num)
theorem cut10 (d : SignData m Q H) (h : 10 ≤ Q.primeFactors.card) : Cut m Q H 5 14.84 :=
  d.cut5 (K:=30) (l:=12) (a:=257) (b:=12) h (by decide +kernel) (by norm_num)
theorem cut11 (d : SignData m Q H) (h : 11 ≤ Q.primeFactors.card) : Cut m Q H 5 15.70 :=
  d.cut5 (K:=32) (l:=14) (a:=68) (b:=3) h (by decide +kernel) (by norm_num)
theorem cut12 (d : SignData m Q H) (h : 12 ≤ Q.primeFactors.card) : Cut m Q H 5 16.48 :=
  d.cut5 (K:=38) (l:=18) (a:=214) (b:=9) h (by decide +kernel) (by norm_num)
theorem cut15 (d : SignData m Q H) (h : 15 ≤ Q.primeFactors.card) : Cut m Q H 5 18.36 :=
  d.cut5 (K:=48) (l:=30) (a:=53) (b:=2) h (by decide +kernel) (by norm_num)

theorem cutTail (d : SignData m Q H) {j : ℕ} (h : 12+j ≤ Q.primeFactors.card) :
    Cut m Q H (6+j) (19.3+3.46*j) := by
  apply d.cut (K:=38) (l:=14) (by decide) (by decide) _ (by decide +kernel)
  · exact log_floor (a:=195) (b:=7) (by decide +kernel) (by decide) (by decide +kernel)
      (by norm_num)
  · left
    have hh := log_le_log (by norm_num : (0:ℝ) < 2^5)
      (by norm_num : (2:ℝ)^5 ≤ (38:ℕ))
    rw [log_pow] at hh
    push_cast at hh ⊢
    linarith [log_two_gt_d9]
  · rw [show (tbl 14).1 = 6 by decide +kernel]
    exact h

end SignData
end Rudin
