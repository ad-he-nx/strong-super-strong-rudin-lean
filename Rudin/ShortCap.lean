/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastSquare

@[expose] public section


namespace Rudin
open Real
variable {n : ℕ} {a q : ℤ} {v : ℕ → ℕ}

def Capped (n : ℕ) (q a : ℤ) (v : ℕ → ℕ) :=
  ∀ ⦃j : ℕ⦄, j ≤ v n → log ((q:ℝ)*j+a) < 1932

theorem Rival.capped (r : Rival n q a v) (hc : Profile.Comparison) : Capped n q a v :=
  fun _ hj => r.endpoint_cap hc hj

set_option exponentiation.threshold 800 in
theorem Rival.short_cap (r : Rival n q a v) (hn : n ≤ 300) (hq : q ≤ 10^660) :
    Capped n q a v := by
  intro j hj
  have hp := r.many
  have hv : 0 < v n := by have := r.rise 0 n (by omega) le_rfl; omega
  have hu := r.short.trans (pos_strict.monotone hn)
  rw [show pos 300 = 33825 by decide] at hu
  have hx := Signs.log_cap (n:=33825) (a:=647) (b:=43) (x:=10.43)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  have ht := (log_le_log (by positivity : 0 < (v n:ℝ)) (by exact_mod_cast hu :
    (v n:ℝ) ≤ (33825:ℕ))).trans hx
  have hs : (4:ℝ) ≤ n := by exact_mod_cast hp
  have hd : (0:ℝ) < n := by linarith
  have h₀ : 0 < q := by have := r.step; omega
  have hq' : (q.natAbs:ℝ) = q := by rw [←Int.cast_natCast,Int.natAbs_of_nonneg h₀.le]
  have hl : log (q.natAbs:ℝ) < 1521 := by
    rw [hq']
    have hh := log_le_log (by exact_mod_cast h₀ : 0 < (q:ℝ))
      (by exact_mod_cast hq : (q:ℝ) ≤ 10^660)
    rw [log_pow,show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh,log_two_lt_d9,log_five_lt_d9]
  have hh : log (q.natAbs:ℝ)/n < 381 := (div_lt_iff₀ hd).mpr (by linarith)
  linarith only [r.log_value hj,ht,hl,hh]

namespace Elliptic.Occurs
variable {p : Pattern} {i : ℕ} {d : ℤ}

theorem height_capped (o : Occurs n v p i d) (r : Rival n q a v) (hc : Capped n q a v)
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
  linarith only [hh,hc hj,Pattern.size hs,log_two_lt_d9]

theorem limited (o : Occurs n v p i d) (r : Rival n q a v) (hc : Capped n q a v)
    (hs : p.c ≤ 2048) {k : ℕ} (he : (o.frame r).Q = k • p.P ∨ (o.frame r).Q = -(k • p.P))
    {L M : ℕ} (ht : p.z₀.cover ⟨L,M,[],false⟩ = true) : k ≤ M := by
  have h : p.E.height (o.frame r).Q = (k:ℝ)^2*p.z₀.canonical := by
    rcases he with he|he
    · rw [he,p.E.height_mul p.outer_P,p.E.height_pack p.outer_P,p.pack_P]
    · rw [he,p.E.height_neg (p.E.outer_mul p.outer_P k),p.E.height_mul p.outer_P,
        p.E.height_pack p.outer_P,p.pack_P]
  apply p.z₀.covered ht (large:=false)
  exact p.z₀.allowed_of_bounds (by rw [←h]; exact o.height_capped r hc hs) (by simp)

end Elliptic.Occurs
end Rudin
