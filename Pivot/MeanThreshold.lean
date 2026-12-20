module

public import Pivot.MeanResult
public import Pivot.FoldEven

@[expose] public section

/-!
Bounds for each strict score at a step divisible by eight, and hence
for any strict score at the first failing length. No rank computations.
-/
set_option autoImplicit false
noncomputable section
open Real RudinsConjecture RudinPivotTransfer

namespace RudinWindow

theorem length219 {N K : ℕ} (strict : Q N 24 1 < K) (few : K ≤ 219) : N ≤ 17876 :=
  (length strict).trans ((ordered.monotone (Nat.sub_le_sub_right few 1)).trans (by decide))

theorem eight_mean {N q a : ℕ} (hN : 6 ≤ N) (good : IsNontrivial q a)
    (eight : 8 ∣ q) (strict : Q N 24 1 < Q N q a) (many : 13 ≤ Q N q a) :
    Q N q a ≤ 219 ∧ q < 2^3200 := by
  obtain ⟨five,few,_,_,ne,_⟩ := strict_box hN good strict
  have hq := good.1
  have width : 8*(N-1) < 3*(Q N q a)^2 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt
      (lt_of_not_ge fun ge => strict.not_ge (canonical_rank N _ ge))
  obtain ⟨b,pos,cp,s,mono,thin,hits,start⟩ :=
    anchored (q:=q) (a:=a) (N:=N) (by omega : 0 < Q N q a) rfl good.2.1 good.2.2.1 eight width
  have cap : Q N q a ≤ 219 := by
    by_contra! top
    have m5 := RudinMiddle.large _ q b (by omega) few hq pos cp ne eight s mono thin hits
    obtain ⟨S,size,ps,ineq⟩ :=
      RudinDet.ps5 _ q b (by omega) few hq pos cp ne eight s mono thin hits start m5
    exact conflict (by omega) few size ps ineq
      (RudinMean.averaged _ q b many few hq pos cp s mono thin hits)
  exact ⟨cap,bits hq (RudinMean.averaged.sharp _ q b many (by omega) hq
    pos cp s mono thin hits)⟩

theorem even_mean {N q a : ℕ} (hN : 6 ≤ N) (good : IsNontrivial q a)
    (even : 2 ∣ q) (strict : Q N 24 1 < Q N q a) (many : 13 ≤ Q N q a) :
    Q N q a ≤ 219 ∧ q < 2^3200 := by
  by_cases eight : 8 ∣ q
  · exact eight_mean hN good eight strict many
  obtain ⟨b,hb,le⟩ := RudinFold.twice good even eight (Nat.zero_le _ |>.trans_lt strict)
  have strong := strict.trans_le le
  have up : Q N (2*q) b ≤ 219 ∧ 2*q < 2^3200 := by
    by_cases more : 8 ∣ 2*q
    · exact eight_mean hN hb more strong (many.trans le)
    obtain ⟨c,hc,le'⟩ :=
      RudinFold.twice hb (dvd_mul_right _ _) more (Nat.zero_le _ |>.trans_lt strong)
    have top : 8 ∣ 2*(2*q) := by omega
    have u := eight_mean hN hc top (strong.trans_le le') (many.trans (le.trans le'))
    exact ⟨le'.trans u.1,(show 2*q ≤ 2*(2*q) by omega).trans_lt u.2⟩
  exact ⟨le.trans up.1,(show q ≤ 2*q by omega).trans_lt up.2⟩

theorem start219 {N q a : ℕ} (len : N ≤ 17876) (step : q < 2^6000)
    (joint : 4*a < (q*N)^2) : a < 2^12028 := by
  have width : N ≤ 2^15 := len.trans (by decide)
  have total : q*N ≤ 2^6000*2^15 := Nat.mul_le_mul step.le width
  have ident : ((2:ℕ)^6000*2^15)^2 = 4*2^12028 := by
    rw [← pow_add,← pow_mul,show (6000+15)*2=2+12028 by decide,pow_add,
      show (2:ℕ)^2 = 4 by decide]
  have small := joint.trans_le ((Nat.pow_le_pow_left total 2).trans_eq ident)
  exact lt_of_not_ge fun ge => small.not_ge (Nat.mul_le_mul_left _ ge)

end RudinWindow

namespace RudinsConjecture
open RudinWindow

theorem mean_box {N q a : ℕ} (hN : 6 ≤ N)
    (earlier : ∀ M : ℕ, M < N → 6 ≤ M → Q M 24 1 = Qmax M)
    (good : IsNontrivial q a) (strict : Q N 24 1 < Q N q a) :
    5 ≤ Q N q a ∧ Q N q a ≤ 219 ∧ 6 ≤ N ∧ N ≤ 17876 ∧ q ≠ 24 ∧
     1 ≤ q ∧ q < 2^6000 ∧ 1 ≤ a ∧ a < 2^12028 ∧ 4*a < (q*N)^2 := by
  obtain ⟨five,_,_,_,ne,_,_,_,_,joint⟩ := strict_box hN good strict
  have combo : Q N q a ≤ 219 ∧ q < 2^6000 := by
    by_cases tiny : Q N q a ≤ 12
    · have short := (length strict).trans (twelve tiny)
      obtain ⟨n,mono,hits,inside,_⟩ := short_five (q:=q) (a:=a) hN rfl strict
      have cap := RudinPivot.base_power n q a good.1 good.2.1 good.2.2.1 mono hits (by omega)
      exact ⟨by omega,cap⟩
    obtain ⟨n,mono,marks⟩ := positions (q:=q) (a:=a) (N:=N) rfl
    let r : Row (Q N q a) N q a :=
      ⟨hN,earlier,good,rfl,strict,by omega,n,mono,fun i => (marks i).1,fun i => (marks i).2⟩
    have h := eight_mean hN good r.eight strict (by omega)
    exact ⟨h.1,h.2.trans_le (Nat.pow_le_pow_right (by decide) (by decide))⟩
  have len := length219 strict combo.1
  exact ⟨five,combo.1,hN,len,ne,good.1,combo.2,good.2.1,start219 len combo.2 joint,joint⟩

theorem rudins_conjecture_strong_of_finite_small
    (base : Base) (early : Early 3200) (profile : Default)
    (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N :=
  rudins_conjecture_strong_of_windows base early profile RudinMiddle.short
    RudinMiddle.large RudinMean.averaged RudinDet.ps5 N hN

end RudinsConjecture
