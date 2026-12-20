/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_9 : Pattern := ⟨2,3,9,by decide,by decide,by decide⟩

theorem ready2_3_9 : c2_3_9.Ready 63 :=
  c2_3_9.prepare (d:=3) (g:=3) (j:=2) (L:=3) (mods:=[8, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_3_9x3 : Row.Valid 11 51 ⟨6,9,27⟩ :=
  Row.certifyTrial (d:=3) ready2_3_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
