/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_7_13 : Pattern := ⟨5,7,13,by decide,by decide,by decide⟩

theorem ready5_7_13 : c5_7_13.Ready 41 :=
  c5_7_13.fastReady_sound (d:=91) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 3, 7, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_7_13x1 : Row.Valid 9 51 ⟨5,7,13⟩ :=
  Row.certifyTrial (d:=1) ready5_7_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
