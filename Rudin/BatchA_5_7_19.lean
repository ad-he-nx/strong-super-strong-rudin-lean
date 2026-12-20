/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_7_19 : Pattern := ⟨5,7,19,by decide,by decide,by decide⟩

theorem ready5_7_19 : c5_7_19.Ready 48 :=
  c5_7_19.fastReady_sound (d:=133) (g:=1) (j:=2) (L:=3) (mods:=[8, 7, 9, 5, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_7_19x1 : Row.Valid 9 51 ⟨5,7,19⟩ :=
  Row.certifyTrial (d:=1) ready5_7_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
