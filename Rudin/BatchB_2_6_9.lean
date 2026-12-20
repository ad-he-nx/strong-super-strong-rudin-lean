/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_6_9 : Pattern := ⟨2,6,9,by decide,by decide,by decide⟩

theorem ready2_6_9 : c2_6_9.Ready 46 :=
  c2_6_9.prepare (d:=6) (g:=3) (j:=2) (L:=3) (mods:=[9, 8, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_6_9x3 : Row.Valid 11 51 ⟨6,18,27⟩ :=
  Row.certifyTrial (d:=3) ready2_6_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
