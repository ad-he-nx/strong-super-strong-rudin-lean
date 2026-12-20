/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.SpanBitmap
public import Rudin.SpanCount
public import Rudin.Plus.OddCount

@[expose] public section


/-!
Prime counts for both parities, including the equality case.
The m-4 estimate appears in Alexey Kravatskiy's strong-rudin.tex.
The argument uses Evan Sinclair Smith's two centered estimates.
-/
namespace Rudin.Span
open RudinABC Layers
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n q a b : ℕ} {v : ℕ → ℕ}

def Enough (n s : ℕ) : Prop :=
  18 ≤ s ∧ n+1 ≤ s+4 ∧ (24 ≤ n → n+1 ≤ s+3)

theorem Enough.mono {s t : ℕ} (u : Enough n s) (h : s ≤ t) : Enough n t := by
  unfold Enough at *
  omega

theorem eight_count (r : Rival n q a v) (lo : 21 ≤ n) (dv : 8 ∣ q) :
    Enough n q.primeFactors.card := by
  let z (i : Fin (n+1)) := v i.val
  have sm : StrictMono z := by
    intro i j h
    exact r.rise _ _ h (by omega)
  have th (i : Fin (n+1)) : 8*z i < 3*(n+1)^2 :=
    (Nat.mul_le_mul_left 8 ((r.le (by omega : i.val ≤ n) le_rfl).trans r.short)).trans_lt
      (pos_bound n)
  have hi := (restrictions13 r).2.1
  obtain ⟨R,eq,⟨p⟩⟩ := RudinMiddle.build (by omega : 22 ≤ n+1)
    (show 0<q by have := r.step;omega) (show 0<a by have := r.positive;omega)
    (coprime r) (by have := r.other;omega) dv z sm th (roots r dv)

  have div : R ∣ q := by rw [eq]; exact dvd_mul_left _ _
  have sub := Nat.primeFactors_mono div (show q≠0 by have := r.step;omega)
  apply Enough.mono _ (Finset.card_le_card sub)
  exact ⟨p.eighteen (by omega),RudinSmall.Plus.Support.bound p (by omega),
    fun _ => RudinSmall.Plus.Support.improve p (by omega) (by omega)⟩

theorem twice_support (pos : 0 < q) (even : 2 ∣ q) :
    (2*q).primeFactors = q.primeFactors := by
  rw [Nat.primeFactors_mul (by decide) pos.ne',Nat.prime_two.primeFactors]
  exact Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos.ne'⟩))

theorem Initial.all_counts (init : Initial 21) (r : Rival n q a v) :
    Enough n q.primeFactors.card := by
  obtain ⟨lo,hi,nec,_,floor⟩ := init.constraints r
  rw [Int.natAbs_natCast] at nec floor
  have pos : 0 < q := by have := r.step;omega
  by_cases even : 2 ∣ q
  · by_cases e : 8 ∣ q
    · exact eight_count r lo e
    have r₁ := double_step r even e
    rw [←twice_support pos even]
    by_cases f : 8 ∣ 2*q
    · exact eight_count r₁ lo f
    rw [←twice_support (show 0<2*q by omega) (by omega)]
    exact eight_count (double_step r₁ (by omega) f) lo (by omega)
  have hund : 100 ≤ n := le_of_not_gt (fun h => even (nec.2.1 h))
  have fl := floor 1 (one_dvd _) ⟨0,rfl⟩
  unfold oddFloor at fl
  let z (i : Fin (n+1)) := v i.val
  have sm : StrictMono z := by
    intro i j h
    exact r.rise _ _ h (by omega)
  have th (i : Fin (n+1)) : 8*z i < 3*(n+1)^2 :=
    (Nat.mul_le_mul_left 8 ((r.le (by omega : i.val ≤ n) le_rfl).trans r.short)).trans_lt
      (pos_bound n)
  obtain ⟨p,_⟩ := RudinOddMiddle.buildAt (by omega : 22 ≤ n+1)
    (show 1<q by omega) (show 0<a by have := r.positive;omega)
    (coprime r) (Nat.odd_iff.mpr (by omega)) z sm th
    (fun i => natural_hit r (by omega : i.val ≤ n))
  have many := RudinSmall.Plus.Support.OddSide.eighteen p (by omega) (by omega) (by omega)
  exact ⟨many,RudinSmall.Plus.Support.OddSide.bound p (by omega) many,
    fun _ => RudinSmall.Plus.Support.OddSide.improve p (by omega) (by omega) many⟩

theorem Initial.sharper (init : Initial 21) :
    (¬ ∃ j s b, 21 ≤ j ∧ 8*oddFloor ≤ s ∧ Enough j s.primeFactors.card ∧ Flat j s b) ↔
      Strong ∧ SuperStrong ∧ AllScales := by
  rw [←no_flat_iff]
  constructor
  · rintro h ⟨j,s,b,f⟩
    have e := init.flat f
    obtain ⟨a,u,r⟩ := row_rival f.lo f.floor f.positive f.primitive (by rw [f.equal];omega)
    exact h ⟨j,s,b,e.1,e.2.2.1,init.all_counts r,f⟩
  · rintro h ⟨j,s,b,_,_,_,f⟩
    exact h ⟨j,s,b,f⟩

end Rudin.Span
