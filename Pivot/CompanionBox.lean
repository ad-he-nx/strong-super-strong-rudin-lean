module

public import Pivot.CompanionLarge

@[expose] public section

/-!
Every strict competitor lies in the stated box, including all of length
six. This is a finite reduction. No verification of the box is assumed
in the bounds on a strict competitor.
-/
set_option autoImplicit false
noncomputable section
open RudinsConjecture RudinPivotTransfer

namespace RudinCompanion

theorem step_limit {q L : ℕ} (hq : 0 < q) (hL : 0 < L) (short : L ≤ 3012)
    (p : 0.011595 * Real.log (q : ℝ) ≤
         7.725 * Real.log (L : ℝ) + 8 + max 9 (Real.log (7 * (L : ℝ)))) :
    q < 2^10100 := by
  have cap : (L:ℝ) ≤ 3012 := by exact_mod_cast short
  have u := log_cap 11 (by positivity : 0 < (L:ℝ)) (t:=0.5) (by norm_num)
    (cap.trans (by norm_num))
  have v := log_cap 14 (by positivity : 0 < 7*(L:ℝ)) (t:=0.5) (by norm_num)
    ((mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 7)).trans (by norm_num))
  norm_num only [Nat.cast_ofNat] at u v
  have mx : max 9 (Real.log (7*(L:ℝ))) ≤ 10.216 :=
    max_le (by norm_num) (by linarith only [v])
  have gap : Real.log (q:ℝ) < Real.log ((2:ℝ)^10100) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith only [p,u,mx,Real.log_two_gt_d9]
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp gap

/-- Two hits already give a joint size bound, without endpoint constraints. -/
theorem pair_limit {N q a i j : ℕ} (hq : 0 < q) (lt : i < j) (inside : j < N)
    (left : IsSquare (q*i+a)) (right : IsSquare (q*j+a)) :
    4*a < (q*N)^2 := by
  obtain ⟨x,hx⟩ := IsSquare.exists_sq _ left
  obtain ⟨y,hy⟩ := IsSquare.exists_sq _ right
  have gt : x^2 < y^2 := by
    rw [← hx,← hy]
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left lt hq) _
  have rise : x < y := lt_of_not_ge fun le => gt.not_ge (Nat.pow_le_pow_left le 2)
  have e := RudinShort.mul_gap rise.le lt.le hx hy
  have size : 2*x < q*N := by
    calc
      _ < y+x := by omega
      _ ≤ (y-x)*(y+x) := by
        have := Nat.mul_le_mul_right (y+x) (show 1 ≤ y-x by omega)
        simpa only [one_mul] using this
      _ = _ := e
      _ < _ := Nat.mul_lt_mul_of_pos_left ((Nat.sub_le j i).trans_lt inside) hq
  calc
    _ ≤ 4*x^2 := Nat.mul_le_mul_left 4 ((Nat.le_add_left _ _).trans_eq hx)
    _ = (2*x)^2 := by ring
    _ < _ := Nat.pow_lt_pow_left size (by decide)

theorem start_limit {N q a : ℕ} (len : N ≤ 1498500) (step : q < 2^10100)
    (joint : 4*a < (q*N)^2) : a < 2^20240 := by
  have width : N ≤ 2^21 := len.trans (by decide)
  have total : q*N ≤ 2^10100*2^21 := Nat.mul_le_mul step.le width
  have ident : ((2:ℕ)^10100*2^21)^2 = 4*2^20240 := by
    rw [← pow_add,← pow_mul,show (10100+21)*2=2+20240 by decide,pow_add,
      show (2:ℕ)^2 = 4 by decide]
  have small := joint.trans_le ((Nat.pow_le_pow_left total 2).trans_eq ident)
  exact lt_of_not_ge fun ge => small.not_ge (Nat.mul_le_mul_left _ ge)

end RudinCompanion

namespace RudinsConjecture
open RudinCompanion

theorem strict_box_of_data (height : RudinPivot.DataEstimate)
    {N q a : ℕ} (hN : 6 ≤ N) (good : IsNontrivial q a) (strict : Q N 24 1 < Q N q a) :
    5 ≤ Q N q a ∧ Q N q a ≤ 1999 ∧ 6 ≤ N ∧ N ≤ 1498500 ∧ q ≠ 24 ∧
    1 ≤ q ∧ q < 2^10100 ∧ 1 ≤ a ∧ a < 2^20240 ∧ 4*a < (q*N)^2 := by
  have four : 4 ≤ Q N 24 1 := canonical_four N 1 (by simpa using hN)
  have few := strict_small_hits_of_data height hN good strict
  have width : 8*N < 3*(Q N q a)^2 :=
    lt_of_not_ge fun ge => strict.not_ge (canonical_rank N _ ge)
  have len : N ≤ 1498500 := by
    have := Nat.pow_le_pow_left few 2
    omega
  obtain ⟨n,mono,hit,inside,short⟩ := short_five (q:=q) (a:=a) hN rfl strict
  have lt := mono (show (0:Fin 5) < 4 by decide)
  have p := RudinPivot.pivot_of_estimate height n q a good mono hit
  have step := step_limit good.1 (Nat.sub_pos_of_lt lt) (by omega) p
  have joint := pair_limit good.1 lt inside (hit 0) (hit 4)
  exact ⟨by omega, few, hN, len, different good.2.2.1 strict, good.1, step,
    good.2.1, start_limit len step joint, joint⟩

/-- The remaining finite comparison. No endpoint requirement, even for N = 6. -/
def FiniteBox : Prop :=
  ∀ N q a : ℕ, 6 ≤ N → N ≤ 1498500 → IsNontrivial q a → q ≠ 24 →
    q < 2^10100 → a < 2^20240 → 5 ≤ Q N q a → Q N q a ≤ 1999 →
    Q N q a ≤ Q N 24 1

theorem rudins_conjecture_strong_of_data_box (height : RudinPivot.DataEstimate)
    (box : FiniteBox) (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N := by
  apply (score_iff N).mpr
  intro q a good
  apply le_of_not_gt
  intro strict
  obtain ⟨five,few,_,len,ne,_,step,_,start,_⟩ := strict_box_of_data height hN good strict
  exact strict.not_ge (box N q a hN len good ne step start five few)

theorem rudins_conjecture_strong_iff_box (height : RudinPivot.DataEstimate) :
    (∀ N : ℕ, 6 ≤ N → Q N 24 1 = Qmax N) ↔ FiniteBox := by
  constructor
  · intro full N q a hN _ good _ _ _ _ _
    exact (score_iff N).mp (full N hN) q a good
  · exact rudins_conjecture_strong_of_data_box height

end RudinsConjecture
