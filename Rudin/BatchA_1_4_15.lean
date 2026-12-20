/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_15 : Pattern := ⟨1,4,15,by decide,by decide,by decide⟩

theorem ready1_4_15 : c1_4_15.Ready 58 :=
  c1_4_15.fastReady_sound (d:=15) (g:=2) (j:=2) (L:=3) (mods:=[3, 5, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_4_15x1 : Row.Valid 9 51 ⟨1,4,15⟩ :=
  Row.certifyTrial (d:=1) ready1_4_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
