/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.PairTest

@[expose] public section


/-! Short-circuit interval checks using only logarithmic recursion depth.
No list of all step sizes is allocated. -/
namespace Rudin.Test

def scan (p : ℕ → Bool) (start width : ℕ) : Bool :=
  if width = 0 then true
  else if width = 1 then p start
  else scan p start (width/2) && scan p (start+width/2) (width-width/2)
termination_by width
decreasing_by all_goals omega

theorem scan_iff (p : ℕ → Bool) (start width : ℕ) : scan p start width = true ↔
    ∀ q : ℕ, start ≤ q → q < start+width → p q = true := by
  induction width using Nat.strong_induction_on generalizing start with
  | h w ih =>
    rw [scan]
    split
    next hz => constructor <;> intros <;> first | rfl | omega
    split
    next ho =>
      constructor
      · intro hp q hq hu
        rwa [show q = start by omega]
      · intro hp
        exact hp _ le_rfl (by omega)
    rw [Bool.and_eq_true,ih (w/2) (by omega),ih (w-w/2) (by omega)]
    constructor
    · rintro ⟨hl,hr⟩ q hq hq'
      by_cases h : q < start + w/2
      · exact hl q hq h
      · exact hr q (by omega) (by omega)
    · intro h
      exact ⟨fun q hq hq' => h q hq (by omega),fun q hq hq' => h q (by omega) (by omega)⟩

def slab (lo hi : ℕ) := scan pairTest lo (hi-lo)

theorem slab_iff {lo hi : ℕ} (hl : 840 ≤ lo) :
    slab lo hi = true ↔ ∀ (q : ℕ), lo ≤ q → q < hi →
      ∀ (n : ℕ) (a : ℤ) (v : ℕ → ℕ), ¬ Rival n q a v := by
  rw [slab,scan_iff]
  constructor
  · intro h q hq hu
    exact (pair_iff (hl.trans hq)).mp (h q hq (by omega))
  · intro h q hq hu
    exact (pair_iff (hl.trans hq)).mpr (h q hq (by omega))

end Rudin.Test
