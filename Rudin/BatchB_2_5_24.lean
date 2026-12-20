/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_5_24 : Pattern := ⟨2,5,24,by decide,by decide,by decide⟩

theorem ready2_5_24 : c2_5_24.Ready 41 :=
  c2_5_24.prepare (d:=30) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 11, 5, 19])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_5_24x1 : Row.Valid 11 51 ⟨2,5,24⟩ :=
  Row.certifyTrial (d:=1) ready2_5_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
