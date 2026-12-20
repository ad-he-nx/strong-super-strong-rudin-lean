module

public import Pivot.Three

@[expose] public section

/-!
Bounds for each strict score at a step divisible by eight, and hence
for any strict score at the first failing length. No rank computations.
-/
set_option autoImplicit false
noncomputable section
open Real RudinsConjecture RudinPivotTransfer

namespace RudinWindow

theorem length401 {N K : ℕ} (strict : Q N 24 1 < K) (few : K ≤ 401) : N ≤ 60100 :=
  (length strict).trans ((ordered.monotone (Nat.sub_le_sub_right few 1)).trans (by decide))

theorem eight_bounds {N q a : ℕ} (hN : 6 ≤ N) (good : IsNontrivial q a)
    (eight : 8 ∣ q) (strict : Q N 24 1 < Q N q a) :
    Q N q a ≤ 401 ∧ q < 2^6900 := by
  obtain ⟨five,few,_,_,ne,_⟩ := strict_box hN good strict
  have hq := good.1
  have even : 2 ∣ q := dvd_trans (by decide : 2 ∣ 8) eight
  have up (z : ℝ) := RudinPivot.Block.upper (z:=z) hN good even rfl strict
  have cap : Q N q a ≤ 401 := by
    by_contra! top
    have high : (402:ℝ) ≤ Q N q a := by exact_mod_cast (show 402 ≤ Q N q a by omega)
    have width : 8*(N-1) < 3*(Q N q a)^2 :=
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt
        (lt_of_not_ge fun ge => strict.not_ge (canonical_rank N _ ge))
    obtain ⟨b,pos,cp,s,mono,thin,hits,start⟩ :=
      anchored (q:=q) (a:=a) (N:=N) (by omega : 0 < Q N q a) rfl good.2.1 good.2.2.1 eight width
    have m5 := RudinMiddle.large _ q b (by omega) few hq pos cp ne eight s mono thin hits
    obtain ⟨S,size,ps,ineq⟩ :=
      RudinDet.ps5 _ q b (by omega) few hq pos cp ne eight s mono thin hits start m5
    exact (up _ (sub_nonneg.mpr high) (by linarith)).not_ge
      ((long_floor (by omega) few size ps).trans ineq)
  refine ⟨cap,RudinPivot.Block.bits hq ?_⟩
  have v := up 0 le_rfl (by rw [add_zero]; exact_mod_cast (show Q N q a ≤ 402 by omega))
  simpa only [mul_zero,add_zero] using v

theorem long_eight {N q a : ℕ} (hN : 60101 ≤ N) (good : IsNontrivial q a)
    (eight : 8 ∣ q) : Q N q a ≤ Q N 24 1 := by
  by_contra! strict
  exact (Nat.not_le_of_gt hN) (length401 strict (eight_bounds (by omega) good eight strict).1)

theorem start401 {N q a : ℕ} (len : N ≤ 60100) (step : q < 2^6900)
    (joint : 4*a < (q*N)^2) : a < 2^13830 := by
  have width : N ≤ 2^16 := len.trans (by decide)
  have total : q*N ≤ 2^6900*2^16 := Nat.mul_le_mul step.le width
  have ident : ((2:ℕ)^6900*2^16)^2 = 4*2^13830 := by
    rw [← pow_add,← pow_mul,show (6900+16)*2=2+13830 by decide,pow_add,
      show (2:ℕ)^2 = 4 by decide]
  have small := joint.trans_le ((Nat.pow_le_pow_left total 2).trans_eq ident)
  exact lt_of_not_ge fun ge => small.not_ge (Nat.mul_le_mul_left _ ge)

end RudinWindow

namespace RudinsConjecture
open RudinWindow

theorem first_box {N q a : ℕ} (hN : 6 ≤ N)
    (earlier : ∀ M : ℕ, M < N → 6 ≤ M → Q M 24 1 = Qmax M)
    (good : IsNontrivial q a) (strict : Q N 24 1 < Q N q a) :
    5 ≤ Q N q a ∧ Q N q a ≤ 401 ∧ 6 ≤ N ∧ N ≤ 60100 ∧ q ≠ 24 ∧
     1 ≤ q ∧ q < 2^6900 ∧ 1 ≤ a ∧ a < 2^13830 ∧ 4*a < (q*N)^2 := by
  obtain ⟨five,_,_,_,ne,_,_,_,_,joint⟩ := strict_box hN good strict
  have combo : Q N q a ≤ 401 ∧ q < 2^6900 := by
    by_cases tiny : Q N q a ≤ 12
    · have short := (length strict).trans (twelve tiny)
      obtain ⟨n,mono,hits,inside,_⟩ := short_five (q:=q) (a:=a) hN rfl strict
      have cap := RudinPivot.base_power n q a good.1 good.2.1 good.2.2.1 mono hits (by omega)
      exact ⟨by omega,cap.trans_le (Nat.pow_le_pow_right (by decide) (by decide))⟩
    obtain ⟨n,mono,marks⟩ := positions (q:=q) (a:=a) (N:=N) rfl
    let r : Row (Q N q a) N q a :=
      ⟨hN,earlier,good,rfl,strict,by omega,n,mono,fun i => (marks i).1,fun i => (marks i).2⟩
    exact eight_bounds hN good r.eight strict
  have len := length401 strict combo.1
  exact ⟨five,combo.1,hN,len,ne,good.1,combo.2,good.2.1,start401 len combo.2 joint,joint⟩

end RudinsConjecture
