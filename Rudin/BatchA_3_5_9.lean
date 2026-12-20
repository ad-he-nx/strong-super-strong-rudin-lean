/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_5_9 : Pattern := ⟨3,5,9,by decide,by decide,by decide⟩

theorem ready3_5_9 : c3_5_9.Ready 44 :=
  c3_5_9.fastReady_sound (d:=5) (g:=3) (j:=2) (L:=3) (mods:=[8, 9, 5, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_5_9x1 : Row.Valid 9 51 ⟨3,5,9⟩ :=
  Row.certifyTrial (d:=1) ready3_5_9 (by decide +kernel) (by decide) (by decide)

theorem row3_5_9x2 : Row.Valid 9 51 ⟨6,10,18⟩ :=
  Row.certifyTrial (d:=2) ready3_5_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
