/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Decimal

@[expose] public section


/-! A finite criterion for both target statements. This is a reference
decision procedure, not a practical implementation at these cutoffs. -/
namespace Rudin.Test
open Distances

def box (lo hi : ℕ) (cap : ℕ → ℕ) : Bool :=
  (List.range' lo (hi-lo)).all fun n =>
    (List.range' 840 (cap n-840)).all (row n)

theorem box_iff {lo hi : ℕ} {cap : ℕ → ℕ} :
    box lo hi cap = true ↔
      ∀ (n q : ℕ), lo ≤ n → n < hi → 840 ≤ q → q < cap n → n < slots q →
        ∀ (a : ℤ) (v : ℕ → ℕ), ¬ Rival n q a v := by
  constructor
  · intro h n q hn hu hq ht hs a v r
    have hh := List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨hn,by omega⟩)
    have h' := List.all_eq_true.mp hh q (List.mem_range'_1.mpr ⟨hq,by omega⟩)
    have hf := row_reject r (by rwa [Int.natAbs_natCast])
    rw [Int.natAbs_natCast] at hf
    exact Bool.false_ne_true (hf.symm.trans h')
  · intro he
    apply List.all_eq_true.mpr
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := List.mem_range'_1.mp hn
    apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨hq₁,hq₂⟩ := List.mem_range'_1.mp hq
    by_cases hs : n < slots q
    · exact row_of_excluded hq₁ (he _ _ hn₁ (by omega) hq₁ (by omega) hs)
    · simp [row,hs]

def completeTest := box 4 313 (fun n => 10^digits n)

theorem necessary (h : SpanLaw) : completeTest = true := by
  apply box_iff.mpr
  exact fun n _ hn _ _ _ _ _ _ r => h n hn r

theorem sufficient (h : HeightInput) (ht : completeTest = true) : SpanLaw := by
  intro n _ q a v r
  obtain ⟨m,_,hs,r'⟩ := r.shortest_prefix
  obtain ⟨hm,hq⟩ := limit h r'
  have hl := four_min (by have := r.step; omega : 0 < q.natAbs) r.four_columns
  have he := box_iff.mp ht m q.natAbs r'.many hm hl hq hs
  apply he a v
  rwa [Int.natAbs_of_nonneg (by have := r.step; omega : 0 ≤ q)]

theorem effective_iff (h : HeightInput) :
    completeTest = true ↔ Strong ∧ SuperStrong :=
  (Iff.intro (sufficient h) necessary).trans span_iff

theorem scaled (h : HeightInput) (ht : completeTest = true) : AllScales :=
  allScales_of_span (sufficient h ht)

end Rudin.Test
