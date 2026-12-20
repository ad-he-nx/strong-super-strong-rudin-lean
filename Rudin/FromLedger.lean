/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Refinements
public import Rudin.Twelve

@[expose] public section


namespace Rudin
open Elliptic

/-- Only zones covering the chosen count need a table. -/
theorem Profile.Comparison.byZone (hc : Profile.Comparison) (n : ℕ) (s : Ledger)
    (ht : s.run (zone n) = true) (hn : 4 ≤ n) : Excluded n := by
  by_cases hu : n < 12
  · exact (before12 n hn hu).excluded hc
  by_cases hl : 290 ≤ n
  · exact exclude_290 hc.spectral n hl
  exact s.exclude hc (by omega) (by omega) ht

/-- A second computational route to both strong conclusions. The data are
six lists of arithmetic witnesses, one ledger per zone, with no logical
conditions attached other than a successful Boolean replay. -/
theorem Profile.Comparison.fromLedger (hc : Profile.Comparison) (tables : Zone → Ledger)
    (ht : Ledger.replay tables = true) : Strong ∧ SuperStrong ∧ AllScales :=
  hc.withTables (Ledger.certificates hc tables ht)

end Rudin

#check Rudin.Profile.Comparison.fromLedger
#check Rudin.Profile.Comparison.byZone
#print axioms Rudin.Profile.Comparison.fromLedger
#print axioms Rudin.Profile.Comparison.byZone
