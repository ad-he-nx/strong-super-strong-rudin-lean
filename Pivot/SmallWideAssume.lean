module

public import Pivot.SmallWidePack
public import Pivot.SmallWideDFS
public import Pivot.SmallFirst
public import Pivot.MiddleShort

@[expose] public section

/-!
The only way a strict witness can first occur after the two finite checks.
The finite formula keeps the original count, step, start and admissibility.
The prefix implication is sufficient, whereas the formula is equivalent.
-/
set_option autoImplicit false
noncomputable section

namespace RudinSmall.Dual
open RudinsConjecture RudinWindow RudinPivotTransfer

theorem too_few {G K N q a : ℕ} (sound : PackedOK G) (done : starts G = true)
    (r : Row K N q a) (few : K ≤ 21) (power : q < 2^3200) : False := by
  obtain ⟨rev,j,ix,A,s,link⟩ := r.choose_turn11 few
  have p := link.profile
  exact complete (sound.allowed_turn r few power link) p.mono p.zero p.tight p.saving done

theorem start_bound {K N q a : ℕ} (r : Row K N q a) : a < (q*(N-1))^2 := by
  obtain ⟨x,hx⟩ := IsSquare.exists_sq _ r.endpoints.1
  obtain ⟨y,hy⟩ := IsSquare.exists_sq _ r.endpoints.2
  have length := r.long
  have pos := Nat.mul_pos (show 0 < q from r.good.1) (show 0 < N-1 by omega)
  have lt : x < y := by
    by_contra! le
    have sq := Nat.pow_le_pow_left le 2
    omega
  have step := Nat.mul_le_mul_right (x+y) (show x+1 ≤ y from lt)
  have gap : x+y ≤ q*(N-1) := by nlinarith only [step, hx, hy]
  rw [hx]
  exact Nat.pow_lt_pow_left (show x < q*(N-1) by omega) (by decide)

def box (N q a : ℕ) : Prop :=
  157 ≤ N ∧ N ≤ 17876 ∧ 4*10^23 ≤ q ∧ q < 2^3200 ∧ 24 ∣ q ∧
  a < (q*(N-1))^2 ∧ IsNontrivial q a ∧ IsSquare a ∧ IsSquare (q*(N-1)+a) ∧
  22 ≤ Q N q a ∧ Q N q a ≤ 219 ∧ Q N 24 1 < Q N q a

variable {G : ℕ} (small : Base) (sound : PackedOK G) (done : starts G = true)
include small sound done

theorem first {N q a : ℕ} (hN : 6 ≤ N)
    (earlier : ∀ M : ℕ, M < N → 6 ≤ M → Q M 24 1 = Qmax M)
    (good : IsNontrivial q a) (strict : Q N 24 1 < Q N q a) :
    Nonempty (Row (Q N q a) N q a) ∧ box N q a := by
  obtain ⟨⟨r⟩,_,upper,_,cap,ne,div,power⟩ := next_row small hN earlier good strict
  have lo : 22 ≤ Q N q a := lt_of_not_ge (fun few => too_few sound done r few power)
  have eight : 8 ∣ q := dvd_trans (by decide : 8 ∣ 24) div
  have big := M4.lower RudinMiddle.short N q a (lt_of_lt_of_le (by decide) hN)
    good.1 good.2.1 good.2.2.1 ne eight lo cap
    ((Nat.mul_le_mul_left 8 (Nat.sub_le N 1)).trans_lt r.width)
  have h := (benchmark_iff (N:=N-1) (by decide : 0<21)).mp
    ((show 21 ≤ Q N q a-1 by omega).trans r.preceding)
  rw [show t 21 = 155 by decide] at h
  exact ⟨⟨r⟩,by omega,upper,big,power,div,start_bound r,good,r.endpoints.1,
    r.endpoints.2,lo,cap,strict⟩

theorem through (N : ℕ) (hN : 6 ≤ N) (hi : N ≤ 156) : Q N 24 1 = Qmax N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    apply (score_iff N).mpr
    intro q a good
    apply le_of_not_gt
    intro strict
    have earlier : ∀ M : ℕ, M < N → 6 ≤ M → Q M 24 1 = Qmax M :=
      fun M l six => ih M l six (l.le.trans hi)
    have lo := (first small sound done hN earlier good strict).2.1
    omega

theorem sufficient (profile : Default) (N : ℕ) (hN : 6 ≤ N) : Q N 24 1 = Qmax N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    apply (score_iff N).mpr
    intro q a good
    apply le_of_not_gt
    intro strict
    obtain ⟨⟨r⟩,_,_,big,power,div,_,_,_,_,lo,cap,_⟩ := first small sound done hN ih good strict
    have eight : 8 ∣ q := dvd_trans (by decide : 8 ∣ 24) div
    obtain ⟨b,pos,cp,s,mono,start,limits,hits⟩ :=
      rank_prefix r.n lo cap (RudinWindow.length strict) r.mono r.bound r.hit good
    exact profile q b big power.le pos cp (Or.inr eight) s mono start limits hits

theorem exact_box :
    (¬ ∀ N : ℕ, 6 ≤ N → Q N 24 1 = Qmax N) ↔ ∃ N q a : ℕ, box N q a := by
  constructor
  · intro no
    by_contra empty
    apply no
    intro N hN
    induction N using Nat.strong_induction_on with
    | h N ih =>
      apply (score_iff N).mpr
      intro q a good
      apply le_of_not_gt
      intro strict
      exact empty ⟨N,q,a,(first small sound done hN ih good strict).2⟩
  · rintro ⟨N,q,a,large,_,_,_,_,_,good,_,_,_,_,strict⟩ all
    exact strict.not_ge ((score_iff N).mp (all N (by omega)) q a good)


end RudinSmall.Dual
