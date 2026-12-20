/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_9 : Pattern := ⟨3,4,9,by decide,by decide,by decide⟩

theorem ready3_4_9 : c3_4_9.Ready 54 :=
  c3_4_9.fastReady_sound (d:=1) (g:=6) (j:=2) (L:=3) (mods:=[5, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_4_9x1 : Row.Valid 9 51 ⟨3,4,9⟩ :=
  Row.certifyTrial (d:=1) ready3_4_9 (by decide +kernel) (by decide) (by decide)

theorem row3_4_9x2 : Row.Valid 9 51 ⟨6,8,18⟩ :=
  Row.certifyTrial (d:=2) ready3_4_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
