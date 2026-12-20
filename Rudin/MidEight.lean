/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PrimeProfiles

@[expose] public section


/-! A short alternative to comparison tables in the intermediate range.
Leaving out the two lightest columns handles the delicate eight-column case. -/
namespace Rudin.SignData
open Finset Real Signs

variable {m Q H : ℕ}

theorem tangent (d : SignData m Q H) (hm : 153 ≤ m) :
    log (H:ℝ) ≤ 9.09+((m:ℝ)-153)/76 := by
  have hm' : (153:ℝ) ≤ m := by exact_mod_cast hm
  have hh := (log_span (by linarith : 0 < (m:ℝ)) (by exact_mod_cast d.positive : 0 < (H:ℝ))
    (by exact_mod_cast d.span)).1
  have hp := log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)/153)
  rw [log_div (by positivity) (by norm_num)] at hp
  have he : log 153 ≤ 5.035 := log_cap (n:=153) (a:=138) (b:=19)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  linarith

private theorem dropLight (s : Finset ℕ) (f : ℕ → ℝ) (hs : 0 < s.card) :
    ∃ t ⊆ s, t.card = s.card-1 ∧
      (s.card:ℝ)*(∑ p ∈ t, f p) ≥ ((s.card:ℝ)-1)*(∑ p ∈ s, f p) := by
  obtain ⟨p,hp,hl⟩ := s.exists_min_image f (card_pos.mp hs)
  refine ⟨s.erase p,erase_subset _ _,card_erase_of_mem hp,?_⟩
  have he : ∑ _ ∈ s, f p ≤ ∑ j ∈ s, f j := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul] at he
  linarith only [he,congrArg (fun z : ℝ => s.card*z) (sum_erase_add s f hp)]

theorem mid_nine (d : SignData m Q H) (hm : 153 ≤ m) :
    9 ≤ Q.primeFactors.card := by
  by_contra! h
  have hu := d.count.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Q.primeFactors.card ≤ 8 by omega))
  have ht : Q.primeFactors.card = 8 := by
    by_contra! he
    have := d.count.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Q.primeFactors.card ≤ 7 by omega))
    omega
  have hQ := d.positive.trans d.large
  have hL : 16 ≤ log (Q:ℝ) := by
    have ha := lower_total (by decide : 0 < 20) hQ
    rw [ht,show (tbl 20).1 = 8 by decide +kernel,sub_self,zero_mul,add_zero] at ha
    have hb := log_le_log (by positivity : (0:ℝ) < 2^116)
      (by exact_mod_cast (show 2^116 ≤ (tbl 20).2^5 by decide +kernel) :
        (2:ℝ)^116 ≤ ((tbl 20).2:ℝ)^5)
    rw [log_pow,log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    linarith [log_two_gt_d9]
  obtain ⟨s,hs,hs',hsum⟩ := dropLight Q.primeFactors (wt Q) (by omega)
  obtain ⟨t,ht',ht'',htsum⟩ := dropLight s (wt Q) (by omega)
  have hc := d.compress t (ht'.trans hs)
  rw [show t.card = 6 by omega] at hc
  rw [ht,wt_sum hQ] at hsum
  rw [show s.card = 7 by omega] at htsum
  norm_num only [Nat.cast_ofNat] at hsum htsum
  have hl : 3*log (Q:ℝ) ≤ 4*∑ p ∈ t, wt Q p := by linarith only [hsum,htsum]
  have hm' : (153:ℝ) ≤ m := by exact_mod_cast hm
  have hu' : (m:ℝ) ≤ 256 := by exact_mod_cast hu
  linarith only [hc,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left (d.tangent hm) (by linarith : (0:ℝ) ≤ m-64),
    mul_le_mul_of_nonneg_left hL (by linarith : (0:ℝ) ≤ 3*m-256),
    mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr hu'),hm',hu']

end Rudin.SignData
