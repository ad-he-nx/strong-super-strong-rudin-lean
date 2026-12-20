/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.QuartetHeight

@[expose] public section


namespace Rudin.Elliptic.Pattern
open Real
variable {p : Pattern}

theorem generator_upper (hc : p.c ≤ 2048) : p.E.height p.P < 6*log 2 := by
  have hx : p.b+p.c-p.a < 2^12 := by have := p.hbc; have := p.ha; omega
  have hp : 0 < p.b+p.c-p.a := by have := p.hab; have := p.hc; omega
  have hh : p.z₀.double.u < 2^24 := p.double_bound.trans_lt
    ((pow_lt_pow_left₀ hx hp.le (by decide : 2 ≠ 0)).trans_le (by norm_num))
  have hl := log_lt_log (by exact_mod_cast p.z₀.double.up : 0 < (p.z₀.double.u:ℝ))
    (by exact_mod_cast hh : (p.z₀.double.u:ℝ) < 2^24)
  rw [log_pow,Nat.cast_ofNat] at hl
  have ht := (p.E.height_estimate (p.E.outer_double p.outer_P)).2
  rw [p.E.height_double p.outer_P,p.E.ht_pack (p.E.outer_double p.outer_P),
    p.E.pack_double p.outer_P,p.pack_P,Split.Coord.h] at ht
  linarith only [ht,hl]

theorem parent_integral {G : p.E.Pt} (hg : p.E.Outer G) {s : ℕ} (he : s • G = p.P) :
    (p.E.pack hg).v = 1 := by
  apply p.E.integral_parent hg (k:=s)
  apply (p.E.integer_iff _).mpr
  exact ⟨p.base,by rw [he]; exact p.rep_P⟩

theorem parent_cube (hc : p.c ≤ 2048) {G : p.E.Pt} (hg : p.E.Outer G)
    {s : ℕ} (hs : 3 ≤ s) (he : s • G = p.P) :
    (p.E.pack hg).u^3 < 16*p.E.B^4*p.E.C^2 := by
  have h₀ := p.E.height_mul hg s
  rw [he] at h₀
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have h₁ : 9*p.E.height G < 6*log 2 := by
    linarith only [h₀,generator_upper hc,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs' 2) (p.E.height_pos hg)]
  have h₂ := (p.E.height_estimate hg).1
  rw [p.E.ht_pack hg,Split.Coord.h,Split.error] at h₂
  have h₃ : (0:ℝ) < p.E.loss := by exact_mod_cast p.E.loss_pos
  have h₄ := (p.E.pack hg).hp
  have hw : ((p.E.pack hg).u:ℝ)^3 < 2^2*(p.E.loss:ℝ) := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) h₃.ne',log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [h₁,h₂]
  rw [show 16*p.E.B^4*p.E.C^2 = 2^2*p.E.loss by unfold Split.loss; ring]
  exact_mod_cast hw

theorem parent_bound (hc : p.c ≤ 2048) {G : p.E.Pt} (hg : p.E.Outer G)
    {s : ℕ} (hs : 3 ≤ s) (he : s • G = p.P) :
    (p.E.pack hg).u < 3*p.E.B^2 := by
  have hb := p.E.pos
  have hl := parent_cube hc hg hs he
  have hh := pow_le_pow_left₀ p.E.small.le p.E.large.le 2
  by_contra! h
  have hu := pow_le_pow_left₀ (by positivity) h 3
  linarith only [hl,hu,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 16*p.E.B^4),
    pow_pos hb 6]

theorem other_parent {G : p.E.Pt} (hg : p.E.Outer G) {s : ℕ} (hs : 3 ≤ s)
    (he : s • G = p.P) (hp : 0 < p.E.height p.P) :
    (p.E.pack hg).u ≠ p.base := by
  intro h
  have hx : G.xRep = p.P.xRep := by
    obtain ⟨x,hx⟩ := (p.E.integer_iff hg).mp (parent_integral hg he)
    have ht := p.E.pack_finite hg hx
    rw [parent_integral hg he,h,Int.cast_one,mul_one] at ht
    rw [hx,p.rep_P,ht]
  have hG : p.E.height G = p.E.height p.P := by
    rcases WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mp hx with hu|hu
    · rw [hu]
    · rw [hu,p.E.height_neg p.outer_P]
  have h₁ := p.E.height_mul hg s
  rw [he,hG] at h₁
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  linarith only [h₁,hp,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs' 2) hp.le]

end Rudin.Elliptic.Pattern
