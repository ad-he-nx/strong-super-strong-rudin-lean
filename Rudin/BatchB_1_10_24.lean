/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_10_24 : Pattern := ⟨1,10,24,by decide,by decide,by decide⟩

theorem ready1_10_24 : c1_10_24.Ready 44 :=
  c1_10_24.fastReady_sound (d:=15) (g:=4) (j:=2) (L:=3) (mods:=[3, 5, 8, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_10_24x1 : Row.Valid 11 51 ⟨1,10,24⟩ :=
  Row.certifyTrial (d:=1) ready1_10_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
