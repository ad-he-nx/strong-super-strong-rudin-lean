/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_9_16 : Pattern := ⟨5,9,16,by decide,by decide,by decide⟩

theorem ready5_9_16 : c5_9_16.Ready 59 :=
  c5_9_16.fastReady_sound (d:=1) (g:=12) (j:=2) (L:=3) (mods:=[5, 8, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_9_16x1 : Row.Valid 9 51 ⟨5,9,16⟩ :=
  Row.certifyTrial (d:=1) ready5_9_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
