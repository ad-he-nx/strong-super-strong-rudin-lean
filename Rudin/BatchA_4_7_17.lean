/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_7_17 : Pattern := ⟨4,7,17,by decide,by decide,by decide⟩

theorem ready4_7_17 : c4_7_17.Ready 46 :=
  c4_7_17.fastReady_sound (d:=119) (g:=1) (j:=2) (L:=3) (mods:=[5, 3, 8, 13, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_7_17x1 : Row.Valid 9 51 ⟨4,7,17⟩ :=
  Row.certifyTrial (d:=1) ready4_7_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
