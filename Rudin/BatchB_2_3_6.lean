/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_6 : Pattern := ⟨2,3,6,by decide,by decide,by decide⟩

theorem ready2_3_6 : c2_3_6.Ready 49 :=
  c2_3_6.prepare (d:=2) (g:=3) (j:=2) (L:=3) (mods:=[9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_3_6x4 : Row.Valid 11 51 ⟨8,12,24⟩ :=
  Row.certifyTrial (d:=4) ready2_3_6 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
