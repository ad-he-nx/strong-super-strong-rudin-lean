/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_17 : Pattern := ⟨3,4,17,by decide,by decide,by decide⟩

theorem ready3_4_17 : c3_4_17.Ready 45 :=
  c3_4_17.fastReady_sound (d:=17) (g:=2) (j:=2) (L:=3) (mods:=[7, 3, 8, 13])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_4_17x1 : Row.Valid 9 51 ⟨3,4,17⟩ :=
  Row.certifyTrial (d:=1) ready3_4_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
