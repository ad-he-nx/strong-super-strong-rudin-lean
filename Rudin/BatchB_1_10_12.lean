/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_10_12 : Pattern := ⟨1,10,12,by decide,by decide,by decide⟩

theorem ready1_10_12 : c1_10_12.Ready 60 :=
  c1_10_12.fastReady_sound (d:=30) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 5, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_10_12x2 : Row.Valid 11 51 ⟨2,20,24⟩ :=
  Row.certifyTrial (d:=2) ready1_10_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
