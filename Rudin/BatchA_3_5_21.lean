/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_5_21 : Pattern := ⟨3,5,21,by decide,by decide,by decide⟩

theorem ready3_5_21 : c3_5_21.Ready 37 :=
  c3_5_21.fastReady_sound (d:=105) (g:=1) (j:=2) (L:=3) (mods:=[8, 9, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_5_21x1 : Row.Valid 9 51 ⟨3,5,21⟩ :=
  Row.certifyTrial (d:=1) ready3_5_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
