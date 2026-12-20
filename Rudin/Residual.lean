/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.EarlyInterval
public import Rudin.Conditional

@[expose] public section


namespace Rudin.Test
variable {s : ℕ}

def remaining (s : ℕ) := scan band s (300-s)

theorem remaining_iff (s : ℕ) :
    remaining s = true ↔ ∀ (n q : ℕ), s ≤ n → n < 300 → startAt n ≤ q →
      q < ceilingAt n → pairRow n q = true := by
  rw [remaining,scan_iff]
  constructor
  · intro h n q hn hu hq ht
    exact (scan_iff _ _ _).mp (h n hn (by omega)) q hq (by omega)
  · intro h n hn hu
    apply (scan_iff _ _ _).mpr
    exact fun q hq ht => h n q hn (by omega) hq (by omega)

theorem remove_prefix (hs : 4 ≤ s) (h : Before s) (hc : Profile.Comparison) :
    remaining s = true ↔ finiteCheck = true := by
  rw [remaining_iff,finiteCheck_iff]
  constructor
  · intro he n q hn hu hq ht
    rcases lt_or_ge n s with hi|hi
    · have h₀ : 840 ≤ startAt n := by
        unfold startAt
        split
        · exact le_rfl
        · have := Nat.pow_le_pow_right (by decide : 0 < 10)
            (by omega : 3 ≤ 358+3*(n-152))
          omega
      exact pairRow_ok (h₀.trans hq) (fun _ _ r => (h n hn hi).excluded hc r)
    · exact he n q hi hu hq ht
  · exact fun he n q hn => he n q (hs.trans hn)

theorem residual_iff (hs : 4 ≤ s) (h : Before s) (hc : Profile.Comparison) :
    remaining s = true ↔ Strong ∧ SuperStrong :=
  (remove_prefix hs h hc).trans (conditional_iff hc)

theorem residual_conclusion (hs : 4 ≤ s) (h : Before s) (hc : Profile.Comparison)
    (ht : remaining s = true) : Strong ∧ SuperStrong ∧ AllScales :=
  conditional_both hc ((remove_prefix hs h hc).mp ht)

end Rudin.Test
