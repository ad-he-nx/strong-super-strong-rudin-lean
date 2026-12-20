/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_8_19 : Pattern := ⟨6,8,19,by decide,by decide,by decide⟩

theorem ready6_8_19 : c6_8_19.Ready 38 :=
  c6_8_19.fastReady_sound (d:=38) (g:=2) (j:=2) (L:=3) (mods:=[8, 3, 13, 11, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row6_8_19x1 : Row.Valid 9 51 ⟨6,8,19⟩ :=
  Row.certifyTrial (d:=1) ready6_8_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
