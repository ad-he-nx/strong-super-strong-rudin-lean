/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanCriterion

@[expose] public section


/-!
Numerical bridge to the rank-one quartet tests. The larger value
bound accounts for the change from the original manuscript's height
estimates to the averaged five-hit inequality. No profile comparison
is needed. The rank and torsion tests are those of Rudin.Elliptic.
-/
namespace Rudin.Span
open Real Elliptic

def ValueBound (n : ℕ) (q a : ℤ) (v : ℕ → ℕ) (H : ℕ) : Prop :=
  ∀ ⦃j : ℕ⦄, j ≤ v n → log ((q:ℝ)*j+a) < (H:ℝ)-16

variable {n H : ℕ} {a q : ℤ} {v : ℕ → ℕ}

set_option exponentiation.threshold 1000 in
theorem value_small (r : Rival n q a v) (hu : n < 28) : ValueBound n q a v 1948 := by
  have he : q ≤ 10^660 := by
    have hh := (obstruction r).2 hu
    have hq : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
    rw [←hq]
    exact_mod_cast hh
  intro j hj
  simpa only [Nat.cast_ofNat,show (1948:ℝ)-16 = 1932 by norm_num] using
    r.short_cap (by omega) he hj

theorem value_large (r : Rival n q a v) (hl : 21 ≤ n) : ValueBound n q a v 2340 := by
  intro j hj
  have hn : n < 219 := lt_of_not_ge (fun he => excludes he r)
  have hv : 0 < v n := by have := r.rise 0 n (by omega) le_rfl; omega
  have hu := r.short.trans (pos_strict.monotone (show n ≤ 300 by omega))
  rw [show pos 300 = 33825 by decide] at hu
  have hx := Signs.log_cap (n:=33825) (a:=647) (b:=43) (x:=10.43)
    (by decide) (by decide) (by decide +kernel) (by norm_num)
  have ht := (log_le_log (by exact_mod_cast hv : 0 < (v n:ℝ))
    (by exact_mod_cast hu : (v n:ℝ) ≤ (33825:ℕ))).trans hx
  have hs : (21:ℝ) ≤ n := by exact_mod_cast hl
  have hd : (0:ℝ) < n := by linarith
  have h₀ : 0 < q.natAbs := by have := r.step; omega
  have hq := (obstruction r).1
  have cap : log (q.natAbs:ℝ) < 2197 := by
    have hh := log_lt_log (by positivity : 0 < (q.natAbs:ℝ))
      (by exact_mod_cast hq : (q.natAbs:ℝ) < 10^954)
    rw [log_pow,show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh,log_two_lt_d9,log_five_lt_d9]
  have hh : log (q.natAbs:ℝ)/n < 105 := (div_lt_iff₀ hd).mpr (by linarith)
  norm_num only [Nat.cast_ofNat]
  linarith only [r.log_value hj,ht,cap,hh]

variable {p : Pattern} {i : ℕ} {d : ℤ}

theorem point_height (o : Occurs n v p i d) (r : Rival n q a v)
    (hc : ValueBound n q a v H) (hs : p.c ≤ 2048) : p.E.height (o.frame r).Q < H := by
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

def heightTest (p : Pattern) (H L M : ℕ) : Bool :=
  decide (0 < p.z₀.lower L ∧ 300*(H:ℤ)*4^L ≤ 69*((M:ℤ)+1)^2*p.z₀.lower L)

theorem height_limit (o : Occurs n v p i d) (r : Rival n q a v)
    (hc : ValueBound n q a v H) (hs : p.c ≤ 2048) {k : ℕ}
    (he : (o.frame r).Q = k • p.P ∨ (o.frame r).Q = -(k • p.P))
    {L M : ℕ} (ht : heightTest p H L M = true) : k ≤ M := by
  have h : p.E.height (o.frame r).Q = (k:ℝ)^2*p.z₀.canonical := by
    rcases he with he|he
    · rw [he,p.E.height_mul p.outer_P,p.E.height_pack p.outer_P,p.pack_P]
    · rw [he,p.E.height_neg (p.E.outer_mul p.outer_P k),p.E.height_mul p.outer_P,
        p.E.height_pack p.outer_P,p.pack_P]
  have hu := point_height o r hc hs
  rw [h] at hu
  rw [heightTest,decide_eq_true_eq] at ht
  have hp : (0:ℝ) < (p.z₀.lower L:ℝ) := by exact_mod_cast ht.1
  have h₀ : (p.z₀.lower L:ℝ)*0.69 ≤ 3*4^L*p.z₀.canonical :=
    (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (0.69:ℝ) ≤ log 2)
      hp.le).trans (p.z₀.bit_bounds L).1.le
  have hh : (69:ℝ)*(k:ℝ)^2*(p.z₀.lower L:ℝ) < 300*H*4^L := by
    linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg (k:ℝ)),
      mul_lt_mul_of_pos_left hu (by positivity : (0:ℝ) < 4^L)]
  have he' : (69:ℤ)*(k:ℤ)^2*p.z₀.lower L < 300*H*4^L := by exact_mod_cast hh
  by_contra! hbad
  have hm := pow_le_pow_left₀ (by positivity) (show (M:ℤ)+1 ≤ k by omega) 2
  linarith only [ht.2,he',mul_le_mul_of_nonneg_right hm ht.1.le]

end Rudin.Span
