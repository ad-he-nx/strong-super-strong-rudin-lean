/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_6_20 : Pattern := ⟨3,6,20,by decide,by decide,by decide⟩

theorem ready3_6_20 : c3_6_20.Ready 38 :=
  c3_6_20.fastReady_sound (d:=30) (g:=2) (j:=2) (L:=3) (mods:=[9, 8, 7, 5, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_6_20x1 : Row.Valid 9 51 ⟨3,6,20⟩ :=
  Row.certifyTrial (d:=1) ready3_6_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
