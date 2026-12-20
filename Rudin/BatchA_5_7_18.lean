/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_7_18 : Pattern := ⟨5,7,18,by decide,by decide,by decide⟩

theorem ready5_7_18 : c5_7_18.Ready 50 :=
  c5_7_18.fastReady_sound (d:=14) (g:=3) (j:=2) (L:=3) (mods:=[5, 3, 8, 13, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_7_18x1 : Row.Valid 9 51 ⟨5,7,18⟩ :=
  Row.certifyTrial (d:=1) ready5_7_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
