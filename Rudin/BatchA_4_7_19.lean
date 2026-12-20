/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_7_19 : Pattern := ⟨4,7,19,by decide,by decide,by decide⟩

theorem ready4_7_19 : c4_7_19.Ready 56 :=
  c4_7_19.fastReady_sound (d:=133) (g:=1) (j:=2) (L:=3) (mods:=[9, 8, 5, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_7_19x1 : Row.Valid 9 51 ⟨4,7,19⟩ :=
  Row.certifyTrial (d:=1) ready4_7_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
