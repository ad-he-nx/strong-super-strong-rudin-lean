/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_10_16 : Pattern := ⟨3,10,16,by decide,by decide,by decide⟩

theorem ready3_10_16 : c3_10_16.Ready 46 :=
  c3_10_16.fastReady_sound (d:=10) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 5, 16, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_10_16x1 : Row.Valid 9 51 ⟨3,10,16⟩ :=
  Row.certifyTrial (d:=1) ready3_10_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
