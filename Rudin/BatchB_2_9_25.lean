/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_9_25 : Pattern := ⟨2,9,25,by decide,by decide,by decide⟩

theorem ready2_9_25 : c2_9_25.Ready 43 :=
  c2_9_25.prepare (d:=1) (g:=15) (j:=2) (L:=3) (mods:=[3, 8, 7, 5, 23])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_9_25x1 : Row.Valid 11 51 ⟨2,9,25⟩ :=
  Row.certifyTrial (d:=1) ready2_9_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
