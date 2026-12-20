/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_6_15 : Pattern := ⟨4,6,15,by decide,by decide,by decide⟩

theorem ready4_6_15 : c4_6_15.Ready 40 :=
  c4_6_15.fastReady_sound (d:=10) (g:=3) (j:=2) (L:=3) (mods:=[5, 8, 9, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_6_15x1 : Row.Valid 9 51 ⟨4,6,15⟩ :=
  Row.certifyTrial (d:=1) ready4_6_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
