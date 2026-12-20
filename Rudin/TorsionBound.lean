/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Candidates

@[expose] public section


/-! A finite criterion for torsion on the outer component.
It suffices to search square numerators and denominators of doubles. -/
namespace Rudin.Elliptic.Split
open Real WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable (E : Split) {P : E.Pt}

theorem zero_cube (hp : E.Outer P) (hh : E.height P = 0) : (E.pack hp).u^3 ≤ E.loss := by
  have he := (E.height_estimate hp).1
  rw [hh,E.ht_pack hp,Coord.h,error] at he
  have hl : (0:ℝ) < E.loss := by exact_mod_cast E.loss_pos
  have hu := (E.pack hp).hp
  have ht : ((E.pack hp).u:ℝ)^3 ≤ E.loss := by
    apply (log_le_log_iff (by positivity) hl).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith only [he]
  exact_mod_cast ht

theorem zero_bound (hp : E.Outer P) (hh : E.height P = 0) :
    (E.pack hp).u < 2*E.B^2 ∧ (E.pack hp).v < 2*E.B := by
  have hb := E.pos
  have hu : (E.pack hp).u < 2*E.B^2 := by
    by_contra! h
    linarith only [E.zero_cube hp hh,E.loss_le,pow_le_pow_left₀ (by positivity) h 3,
      pow_pos hb 6]
  exact ⟨hu,lt_of_mul_lt_mul_left (by linarith only [(E.pack hp).outer,hu] :
    E.B*(E.pack hp).v < E.B*(2*E.B)) hb.le⟩

theorem finite_rep_pos {x : ℚ} (hp : E.Outer P) (he : P.xRep = ![x,1]) :
    0 < (E.pack hp).v := by
  by_contra! h
  have hf := E.pack_finite hp he
  rw [le_antisymm h (E.pack hp).vp,Int.cast_zero,mul_zero] at hf
  exact (E.pack hp).up.ne' (by exact_mod_cast hf)

theorem twice_squares (hp : E.Outer P) (hn : P ≠ 0) (ht : E.Twice P) :
    ∃ s w : ℕ, 0 < s ∧ 0 < w ∧ (E.pack hp).u = (s:ℤ)^2 ∧ (E.pack hp).v = (w:ℤ)^2 ∧
      Pattern.sq ((E.pack hp).u-E.B*(E.pack hp).v) = true ∧
      Pattern.sq ((E.pack hp).u-E.C*(E.pack hp).v) = true := by
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    obtain ⟨hx,hb,hc⟩ := E.square_of_twice (Point.xRep_some h) ht
    obtain ⟨r,hr⟩ := hx.inv.exists_sq _
    have hz : E.ratio (some x y h) = r^2 := by rwa [ratio_some,one_div]
    have hu : (E.pack hp).u = (r.den:ℤ)^2 := by simp only [pack,hz,Rat.den_pow,Nat.cast_pow]
    have hv : (E.pack hp).v = (r.num.natAbs:ℤ)^2 := by
      simp only [pack,hz,Rat.num_pow,Int.natAbs_sq]
    have hw : 0 < r.num.natAbs := by
      have hh := E.finite_rep_pos hp (Point.xRep_some h)
      rw [hv] at hh
      by_contra! hn'
      simp [Nat.eq_zero_of_le_zero hn'] at hh
    refine ⟨r.den,r.num.natAbs,r.den_pos,hw,hu,hv,?_⟩
    have hq : IsSquare ((E.pack hp).v:ℚ) := by
      rw [hv,Int.cast_pow]
      exact IsSquare.sq _
    rw [Pattern.sq_iff,Pattern.sq_iff]
    push_cast
    rw [E.pack_finite hp (Point.xRep_some h),←sub_mul,←sub_mul]
    exact ⟨hb.mul hq,hc.mul hq⟩

end Rudin.Elliptic.Split
