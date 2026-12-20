/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_8_24 : Pattern := ⟨5,8,24,by decide,by decide,by decide⟩

theorem ready5_8_24 : c5_8_24.Ready 41 :=
  c5_8_24.prepare (d:=3) (g:=8) (j:=2) (L:=3) (mods:=[3, 5, 32, 19])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_8_24x1 : Row.Valid 11 51 ⟨5,8,24⟩ :=
  Row.certifyTrial (d:=1) ready5_8_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
