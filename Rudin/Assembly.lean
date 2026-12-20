/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Eleven
public import Rudin.Large

@[expose] public section


/-! Explicit proof obligations for the strong conjectures. All-hit counts
here use n = number of hits minus one. The range endpoints are inclusive
at the left and exclusive at the right. -/
namespace Rudin
open RudinABC Real

def SmallStrong : Prop := ∀ n : ℕ, 5 ≤ n → n < 12 → Excluded n

structure SmallInput : Prop where
  later : SmallStrong
  eight : ∀ (q a : ℤ) (v : ℕ → ℕ), Rival 4 q a v → v 4 = 7 →
    [v 1, v 2, v 3] ∈ fiveList → False

/-- The computational and mathematical sides of a search are distinct. -/
structure Certificates where
  rules : Zone → Rules
  replay : ∀ z : Zone, z.band.check (rules z).accept = true
  arithmetic : ∀ (n : ℕ) (q a : ℤ) (v : ℕ → ℕ), Rival n q a v → 12 ≤ n → n < 313 →
    ∀ l k, k ≤ n → (zone n).band.Dense v l k → Legal (rules (zone n)) v l k

theorem later_of_inputs (h₀ : SmallStrong) (h₅ : FiveInput)
    (tables : Certificates) : ∀ n, 5 ≤ n → Excluded n := by
  intro n hn
  by_cases h : n < 12
  · exact h₀ n hn h
  by_cases hu : n < 313
  · intro q a v r
    exact finite_exclude (by omega) hu _ (tables.replay _) r
      (tables.arithmetic _ _ _ _ r (by omega) hu)
  · exact large_exclude h₅ _ (by omega)

theorem span_of_inputs (h₀ : SmallInput) (h₅ : FiveInput)
    (tables : Certificates) : SpanLaw := by
  intro n hn
  by_cases h : n = 4
  · subst n
    intro q a v r
    have hu := r.short
    rw [show pos 4 = 7 by decide] at hu
    have ht := r.five_candidates (by have := r.step; omega) hu
    exact h₀.eight q a v r ht.1 ht.2
  · exact later_of_inputs h₀.later h₅ tables _ (by omega)

theorem strong_of_inputs (h₀ : SmallStrong) (h₅ : FiveInput)
    (tables : Certificates) : Strong := by
  intro N hN
  by_cases hl : N ≤ 11
  · exact through_eleven N hN hl
  · exact sharp_at hN (later_of_inputs h₀ h₅ tables _ ((more_iff 4 N).mpr
      (by rw [show pos 4 = 7 by decide]; omega)))

/-- The five-hit uniqueness case is unnecessary for the maximum. -/
theorem UP0621_of_inputs (h₀ : SmallStrong) (h₅ : FiveInput)
    (tables : Certificates) (N : ℕ) (hN : 6 < N) :
    IsGreatest {m : ℕ | ∃ q a : ℤ, 0 < q ∧ 0 < a ∧ QZ N q a = m} (QZ N 24 1) :=
  positive_maximum (strong_of_inputs h₀ h₅ tables) N hN

theorem UP0727_of_inputs (h₀ : SmallInput) (h₅ : FiveInput)
    (tables : Certificates) : SuperStrong :=
  super_of_span (span_of_inputs h₀ h₅ tables)

theorem allScales_of_inputs (h₀ : SmallInput) (h₅ : FiveInput)
    (tables : Certificates) : AllScales :=
  allScales_of_span (span_of_inputs h₀ h₅ tables)

end Rudin
