/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_7_22 : Pattern := ⟨6,7,22,by decide,by decide,by decide⟩

theorem ready6_7_22 : c6_7_22.Ready 41 :=
  c6_7_22.fastReady_sound (d:=154) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 11, 7, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row6_7_22x1 : Row.Valid 9 51 ⟨6,7,22⟩ :=
  Row.certifyTrial (d:=1) ready6_7_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
