/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_9_16 : Pattern := ⟨3,9,16,by decide,by decide,by decide⟩

theorem ready3_9_16 : c3_9_16.Ready 47 :=
  c3_9_16.fastReady_sound (d:=1) (g:=12) (j:=2) (L:=3) (mods:=[9, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_9_16x1 : Row.Valid 9 51 ⟨3,9,16⟩ :=
  Row.certifyTrial (d:=1) ready3_9_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
