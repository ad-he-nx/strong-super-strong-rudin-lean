/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_10_23 : Pattern := ⟨1,10,23,by decide,by decide,by decide⟩

theorem ready1_10_23 : c1_10_23.Ready 49 :=
  c1_10_23.fastReady_sound (d:=230) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 13, 5, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_10_23x1 : Row.Valid 11 51 ⟨1,10,23⟩ :=
  Row.certifyTrial (d:=1) ready1_10_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
