/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Sweep
public import Rudin.Adaptive
public import Rudin.MidRange

@[expose] public section


/-! Conditional entry points with two explicit hypotheses. The analytic
hypothesis is the spectral comparison for the selected profile. The
arithmetic hypothesis is the value of one fully specified Boolean. -/
namespace Rudin
open RudinABC
namespace Test

def startAt (n : ℕ) := if n < 152 then 840 else 10^(358+3*(n-152))+1

def band (n : ℕ) := scan (pairRow n) (startAt n) (ceilingAt n - startAt n)

def finiteCheck := scan band 4 296

theorem finiteCheck_iff :
    finiteCheck = true ↔ ∀ (n q : ℕ), 4 ≤ n → n < 300 → startAt n ≤ q →
      q < ceilingAt n → pairRow n q = true := by
  rw [finiteCheck,scan_iff]
  constructor
  · intro h n q hn hu hq ht
    exact (scan_iff _ _ _).mp (h n hn hu) q hq (by omega)
  · intro h n hn hu
    apply (scan_iff _ _ _).mpr
    exact fun q hq ht => h n q hn hu hq (by omega)

theorem check_of_span (he : SpanLaw) : finiteCheck = true := by
  apply finiteCheck_iff.mpr
  intro n q hn _ hq _
  have hx : 840 ≤ startAt n := by
    unfold startAt
    split
    · exact le_rfl
    · have h := Nat.pow_le_pow_right (by decide : 0 < 10)
        (by omega : 3 ≤ 358+3*(n-152))
      omega
  exact pairRow_ok (hx.trans hq) (fun _ _ h => he n hn h)

theorem span_of_check (hc : Profile.Comparison) (ht : finiteCheck = true) : SpanLaw := by
  intro n _ q a v r
  obtain ⟨k,b,w,_,hf,hs,hb,hb',r'⟩ := r.first_window
  have hu : k < 300 := lt_of_not_ge (fun h => exclude_300 hc.spectral.height k h r')
  have hl : startAt k ≤ q.natAbs := by
    unfold startAt
    split
    · exact four_min (by have := r.step; omega) r.four_columns
    next hk => exact r'.mid_exponential (by omega)
  have he := finiteCheck_iff.mp ht k q.natAbs r'.many hu hl (adaptive_limit hc.spectral r' hu)
  have hq : (q.natAbs:ℤ) = q := Int.natAbs_of_nonneg (by have := r.step; omega)
  have hh : Rival k q.natAbs ((b:ℤ)^2) w := hq.symm ▸ r'
  have hf' : FirstAt q.natAbs k := hq.symm ▸ hf
  exact Bool.false_ne_true ((pair_reject hh hf' hs hb hb').symm.trans he)

theorem conditional_iff (hc : Profile.Comparison) :
    finiteCheck = true ↔ Strong ∧ SuperStrong :=
  (Iff.intro (span_of_check hc) check_of_span).trans span_iff

end Test

theorem conditional_both (hc : Profile.Comparison) (ht : Test.finiteCheck = true) :
    Strong ∧ SuperStrong ∧ AllScales :=
  let he := Test.span_of_check hc ht
  ⟨strong_of_span he,super_of_span he,allScales_of_span he⟩

theorem UP0621 (hc : Profile.Comparison) (ht : Test.finiteCheck = true)
    (N : ℕ) (hN : 6 < N) :
    IsGreatest {m : ℕ | ∃ q a : ℤ, 0 < q ∧ 0 < a ∧ QZ N q a = m} (QZ N 24 1) :=
  positive_maximum (conditional_both hc ht).1 N hN

theorem UP0727 (hc : Profile.Comparison) (ht : Test.finiteCheck = true) :
    ∀ (N : ℕ) (q a : ℤ), 8 ≤ N → Jump N → 0 < q → Squarefree (Int.gcd a q) →
      (QZ N q a = Qmax N ↔ q = 24 ∧ a = 1) :=
  (conditional_both hc ht).2.1

end Rudin
