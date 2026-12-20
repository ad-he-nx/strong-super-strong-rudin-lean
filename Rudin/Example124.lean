/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.GroupCheck

@[expose] public section


namespace Rudin.Elliptic

def e124 : Pattern := ⟨1,2,4,by decide,by decide,by decide⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem group124 : GroupTests e124 :=
  e124.group_sound (mods:=[3,8]) (j:=1) (by decide +kernel)

theorem odd124 : e124.E.OddClass e124.P := e124.odd_sound (by decide +kernel)

theorem parent124 : e124.parentFree = true := by decide +kernel

theorem multiple124 {n i : ℕ} {a q d : ℤ} {v : ℕ → ℕ}
    (o : Occurs n v e124 i d) (r : Rival n q a v) :
    ∃ k : ℕ, Odd k ∧ k ≠ 1 ∧
      ((o.frame r).Q = k • e124.P ∨ (o.frame r).Q = -(k • e124.P)) :=
  o.multiple_P r group124 (by decide) (by decide +kernel) parent124

end Rudin.Elliptic
