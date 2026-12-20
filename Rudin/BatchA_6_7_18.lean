/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_7_18 : Pattern := ⟨6,7,18,by decide,by decide,by decide⟩

theorem ready6_7_18 : c6_7_18.Ready 38 :=
  c6_7_18.fastReady_sound (d:=14) (g:=3) (j:=2) (L:=3) (mods:=[8, 9, 7, 16, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row6_7_18x1 : Row.Valid 9 51 ⟨6,7,18⟩ :=
  Row.certifyTrial (d:=1) ready6_7_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
