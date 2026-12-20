/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_8 : Pattern := ⟨3,4,8,by decide,by decide,by decide⟩

theorem ready3_4_8 : c3_4_8.Ready 45 :=
  c3_4_8.fastReady_sound (d:=2) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_4_8x1 : Row.Valid 9 51 ⟨3,4,8⟩ :=
  Row.certifyTrial (d:=1) ready3_4_8 (by decide +kernel) (by decide) (by decide)

theorem row3_4_8x2 : Row.Valid 9 51 ⟨6,8,16⟩ :=
  Row.certifyTrial (d:=2) ready3_4_8 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
