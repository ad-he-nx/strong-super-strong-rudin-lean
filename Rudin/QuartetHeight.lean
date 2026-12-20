/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Occurrence

@[expose] public section


namespace Rudin.Elliptic
open Real

namespace Pattern
variable {p : Pattern}

theorem size (hc : p.c ≤ 2048) : log (p.base:ℝ) ≤ 22*log 2 := by
  have hh : p.base ≤ 2^22 := by
    unfold base
    exact (mul_le_mul (p.hbc.le.trans hc) hc p.hc.le (by norm_num)).trans (by norm_num)
  have he := log_le_log (by exact_mod_cast p.base_pos : 0 < (p.base:ℝ))
    (by exact_mod_cast hh : (p.base:ℝ) ≤ 2^22)
  rwa [log_pow,Nat.cast_ofNat] at he

theorem error_cap (hc : p.c ≤ 2048) : p.E.error ≤ 134/3*log 2 := by
  have hB := p.B_le.trans (pow_le_pow_left₀ p.hc.le hc 2)
  have hh : p.E.loss ≤ 2^134 := p.E.loss_le.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.E.pos.le hB 6) (by norm_num)).trans
      (by norm_num))
  have he := log_le_log (by exact_mod_cast p.E.loss_pos : 0 < (p.E.loss:ℝ))
    (by exact_mod_cast hh : (p.E.loss:ℝ) ≤ 2^134)
  rw [log_pow,Nat.cast_ofNat] at he
  unfold Split.error
  linarith only [he]

end Pattern

namespace Occurs
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} {p : Pattern} {i : ℕ} {d : ℤ}

theorem height_upper (o : Occurs n v p i d) (r : Rival n q a v) (hc : Profile.Comparison)
    (hs : p.c ≤ 2048) : p.E.height (o.frame r).Q < 1948 := by
  obtain ⟨j,hj,he⟩ := o.num_upper r
  let f := o.frame r
  have h₀ : (0:ℝ) < p.base := by exact_mod_cast p.base_pos
  have h₁ : (0:ℝ) < (q:ℝ)*j+a := by
    have hq : 0 < q := by have := r.step; omega
    have ha := r.positive
    positivity
  have hh := log_le_log (by exact_mod_cast f.z.up : 0 < (f.z.u:ℝ))
    (by exact_mod_cast he : (f.z.u:ℝ) ≤ p.base*((q:ℝ)*j+a))
  rw [log_mul h₀.ne' h₁.ne'] at hh
  apply lt_of_le_of_lt (p.E.height_estimate f.Q_outer).2
  rw [p.E.ht_pack f.Q_outer,f.pack,Split.Coord.h]
  linarith only [hh,r.endpoint_cap hc hj,Pattern.size hs,log_two_lt_d9]

theorem height_lower (o : Occurs n v p i d) (r : Rival n q a v)
    (hn : 152 ≤ n) (hs : p.c ≤ 2048) : 779 < p.E.height (o.frame r).Q := by
  let f := o.frame r
  have hq := r.step
  have h₀ : (0:ℝ) < p.base := by exact_mod_cast p.base_pos
  have h₁ : (0:ℝ) < f.z.u := by exact_mod_cast f.z.up
  have hl : 826 < log (q.natAbs:ℝ) := by
    by_cases h : n < 313
    · exact r.mid_log hn h
    have h' : (313:ℝ) ≤ n := by exact_mod_cast (show 313 ≤ n by omega)
    linarith only [h',r.log_lower (by omega)]
  have he : (q.natAbs:ℤ) ≤ p.base*f.z.u := by
    rw [Int.natAbs_of_nonneg (by omega : 0 ≤ q)]
    exact o.num_lower r
  have he' : (q.natAbs:ℝ) ≤ p.base*(f.z.u:ℝ) := by
    rw [←Int.cast_natCast]
    exact_mod_cast he
  have hh := log_le_log (by exact_mod_cast (show 0 < q.natAbs by omega) :
    0 < (q.natAbs:ℝ)) he'
  rw [log_mul h₀.ne' h₁.ne'] at hh
  apply lt_of_lt_of_le _ (p.E.height_estimate f.Q_outer).1
  rw [p.E.ht_pack f.Q_outer,f.pack,Split.Coord.h]
  linarith only [hl,hh,Pattern.size hs,Pattern.error_cap hs,log_two_lt_d9]

end Occurs
end Rudin.Elliptic
