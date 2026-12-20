/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.First290
public import Rudin.FiveColumns

@[expose] public section


/-! The exact remaining finite decision problem. Its truth is a
hypothesis until a verified computation or a separate proof supplies it. -/
namespace Rudin
open RudinABC
namespace Test

def bottom (n : ℕ) := max 9240 (startAt n)

def needsPair (n q : ℕ) :=
  if 5 ≤ columns q then pairRow n q else true

def row290 (n : ℕ) := scan (needsPair n) (bottom n) (ceilingAt n-bottom n)

def remainder (s : ℕ) := scan row290 s (290-s)

theorem remainder_iff (s : ℕ) :
    remainder s = true ↔ ∀ (n q : ℕ), s ≤ n → n < 290 → bottom n ≤ q →
      q < ceilingAt n → 5 ≤ columns q → pairRow n q = true := by
  rw [remainder,scan_iff]
  constructor
  · intro h n q hn hu hq ht hj
    have he := (scan_iff _ _ _).mp (h n hn (by omega)) q hq (by omega)
    rwa [needsPair,ite_eq_left hj] at he
  · intro h n hn hu
    apply (scan_iff _ _ _).mpr
    intro q hq ht
    rw [needsPair]
    split
    next hj => exact h n q hn (by omega) hq (by omega) hj
    next => rfl

variable {s : ℕ}

theorem checked_remainder (hs : 4 ≤ s) (h : SpanLaw) : remainder s = true := by
  apply (remainder_iff _).mpr
  intro n q hn _ hq _ _
  have hu : 9240 ≤ q := (le_max_left _ _).trans hq
  exact pairRow_ok (by omega) fun _ _ ht => h n (by omega) ht

theorem remainder_span (h : Before s) (hc : Profile.Comparison)
    (ht : remainder s = true) : SpanLaw := by
  intro n _ q a v r
  obtain ⟨k,b,w,_,hf,hs,hb,hb',r'⟩ := r.first_window
  have hk : s ≤ k := le_of_not_gt fun hl => h k r'.many hl r' (r'.capped hc)
  have hu : k < 290 := lt_of_not_ge (fun h => exclude_290 hc.spectral k h r')
  have hp := r.five_columns
  have hm := five_min (by have := r.step; omega : 0 < q.natAbs) hp
  have hl : bottom k ≤ q.natAbs := by
    refine max_le hm ?_
    unfold startAt
    split
    · omega
    next hk => exact r'.mid_exponential (by omega)
  have he := (remainder_iff _).mp ht k q.natAbs hk hu hl (adaptive_limit hc.spectral r' (by omega)) hp
  have hq : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  have hh : Rival k q.natAbs ((b:ℤ)^2) w := hq.symm ▸ r'
  have hf' : FirstAt q.natAbs k := hq.symm ▸ hf
  exact Bool.false_ne_true ((pair_reject hh hf' hs hb hb').symm.trans he)

theorem decision (hs : 4 ≤ s) (h : Before s) (hc : Profile.Comparison) :
    remainder s = true ↔ Strong ∧ SuperStrong :=
  (Iff.intro (remainder_span h hc) (checked_remainder hs)).trans span_iff

theorem close_remainder (h : Before s) (hc : Profile.Comparison) (ht : remainder s = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  let he := remainder_span h hc ht
  ⟨strong_of_span he,super_of_span he,allScales_of_span he⟩

end Test

theorem reduced11 (hc : Profile.Comparison) (ht : Test.remainder 11 = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  Test.close_remainder before11 hc ht

end Rudin
