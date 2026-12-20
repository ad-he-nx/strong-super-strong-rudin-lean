/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_7_16 : Pattern := ⟨6,7,16,by decide,by decide,by decide⟩

theorem ready6_7_16 : c6_7_16.Ready 46 :=
  c6_7_16.fastReady_sound (d:=7) (g:=4) (j:=2) (L:=3) (mods:=[3, 5, 8])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row6_7_16x1 : Row.Valid 9 51 ⟨6,7,16⟩ :=
  Row.certifyTrial (d:=1) ready6_7_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
