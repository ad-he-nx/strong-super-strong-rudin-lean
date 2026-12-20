/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_7_17 : Pattern := ⟨6,7,17,by decide,by decide,by decide⟩

theorem ready6_7_17 : c6_7_17.Ready 50 :=
  c6_7_17.fastReady_sound (d:=119) (g:=1) (j:=2) (L:=3) (mods:=[8, 7, 3, 11, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row6_7_17x1 : Row.Valid 9 51 ⟨6,7,17⟩ :=
  Row.certifyTrial (d:=1) ready6_7_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
