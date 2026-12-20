/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_9_13 : Pattern := ⟨3,9,13,by decide,by decide,by decide⟩

theorem ready3_9_13 : c3_9_13.Ready 42 :=
  c3_9_13.prepare (d:=13) (g:=3) (j:=2) (L:=3) (mods:=[8, 9, 5, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_9_13x2 : Row.Valid 11 51 ⟨6,18,26⟩ :=
  Row.certifyTrial (d:=2) ready3_9_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
