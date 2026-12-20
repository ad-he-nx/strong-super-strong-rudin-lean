/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FromLedger
public import Rudin.Twenty

@[expose] public section


/-! A sharper finite decision problem. It omits the steps through
20,000, uses both exponential bounds, and checks the pairing inequality
before evaluating a divisor row. -/
namespace Rudin
open RudinABC

theorem Rival.pair_filter {n : ℕ} {a q : ℤ} {v : ℕ → ℕ} (r : Rival n q a v)
    (hl : 16*pos n < q.natAbs) :
    2*n ≤ 2^columns q.natAbs + 2*(pos n^2/q.natAbs) := by
  obtain ⟨δ,Q,A,x,u,s⟩ := Opposite.scale r
  have he := s.base.eq
  have hu : q.natAbs ≤ 4*Q := by
    rcases s.base.scale with h|h <;> rw [h] at he <;> norm_num at he <;> omega
  have hv := r.short
  have hh := s.pair_inequality r (by omega)
  rw [slots_eq (by omega)] at hh
  have hdiv : v n^2/(4*Q) ≤ pos n^2/q.natAbs :=
    (Nat.div_le_div_right (Nat.pow_le_pow_left hv 2)).trans (Nat.div_le_div_left hu (by omega))
  omega

namespace Test

def lowerAt (n : ℕ) := max 20001 (max (startAt n)
    (if 288 ≤ n then 10^momentPower n + 1 else 0))

def inspectStep (n q : ℕ) :=
  if 5 ≤ columns q ∧ (16*pos n < q → 2*n ≤ 2^columns q + 2*(pos n^2/q)) then
    pairRow n q
  else true

def inspectRow (n : ℕ) := scan (inspectStep n) (lowerAt n) (ceilingAt n-lowerAt n)

def outstanding := scan inspectRow 12 278

theorem outstanding_iff :
    outstanding = true ↔ ∀ (n q : ℕ), 12 ≤ n → n < 290 → lowerAt n ≤ q →
      q < ceilingAt n → 5 ≤ columns q →
      (16*pos n < q → 2*n ≤ 2^columns q + 2*(pos n^2/q)) → pairRow n q = true := by
  rw [outstanding,scan_iff]
  constructor
  · intro h n q hn hu hq ht hj hf
    have he := (scan_iff _ _ _).mp (h n hn hu) q hq (by omega)
    rwa [inspectStep,ite_eq_left (And.intro hj hf)] at he
  · intro h n hn hu
    apply (scan_iff _ _ _).mpr
    intro q hq ht
    rw [inspectStep]
    split
    next hj => exact h n q hn hu hq (by omega) hj.1 hj.2
    next => rfl

theorem outstanding_of_span (h : SpanLaw) : outstanding = true := by
  apply outstanding_iff.mpr
  intro n q hn _ hq _ _ _
  have hu : 20001 ≤ q := (le_max_left _ _).trans hq
  exact pairRow_ok (by omega) fun _ _ ht => h n (by omega) ht

theorem span_of_outstanding (hc : Profile.Comparison) (ht : outstanding = true) : SpanLaw := by
  intro n _ q a v r
  obtain ⟨k,b,w,_,hf,hs,hb,hb',r'⟩ := r.first_window
  have hk : 12 ≤ k := le_of_not_gt fun hl => before12 k r'.many hl r' (r'.capped hc)
  have hu : k < 290 := lt_of_not_ge (fun h => exclude_290 hc.spectral k h r')
  have hp := r.five_columns
  have hm := r.over_twenty
  have hl : lowerAt k ≤ q.natAbs := by
    refine max_le (by omega) (max_le ?_ ?_)
    · unfold startAt
      split
      · omega
      next hk => exact r'.mid_exponential (by omega)
    · split
      next hk => exact r'.moment_step hk
      next => omega
  have he := outstanding_iff.mp ht k q.natAbs hk hu hl
    (adaptive_limit hc.spectral r' (by omega)) hp r'.pair_filter
  have hq : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  have hh : Rival k q.natAbs ((b:ℤ)^2) w := hq.symm ▸ r'
  have hf' : FirstAt q.natAbs k := hq.symm ▸ hf
  exact Bool.false_ne_true ((pair_reject hh hf' hs hb hb').symm.trans he)

end Test

theorem Profile.Comparison.criterion (hc : Profile.Comparison) :
    Test.outstanding = true ↔ Strong ∧ SuperStrong :=
  (Iff.intro (Test.span_of_outstanding hc) Test.outstanding_of_span).trans span_iff

theorem full_of_check (hc : Profile.Comparison) (ht : Test.outstanding = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  let he := Test.span_of_outstanding hc ht
  ⟨strong_of_span he,super_of_span he,allScales_of_span he⟩

theorem UP0621_of_check (hc : Profile.Comparison) (ht : Test.outstanding = true)
    (N : ℕ) (hN : 6 < N) :
    IsGreatest {m : ℕ | ∃ q a : ℤ, 0 < q ∧ 0 < a ∧ QZ N q a = m} (QZ N 24 1) :=
  positive_maximum (full_of_check hc ht).1 N hN

theorem UP0727_of_check (hc : Profile.Comparison) (ht : Test.outstanding = true) :
    ∀ (N : ℕ) (q a : ℤ), 8 ≤ N → Jump N → 0 < q → Squarefree (Int.gcd a q) →
      (QZ N q a = Qmax N ↔ q = 24 ∧ a = 1) :=
  (full_of_check hc ht).2.1

end Rudin
