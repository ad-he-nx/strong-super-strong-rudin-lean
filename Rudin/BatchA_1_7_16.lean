/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_7_16 : Pattern := ⟨1,7,16,by decide,by decide,by decide⟩

theorem ready1_7_16 : c1_7_16.Ready 48 :=
  c1_7_16.fastReady_sound (d:=7) (g:=4) (j:=2) (L:=3) (mods:=[5, 9, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_7_16x1 : Row.Valid 9 51 ⟨1,7,16⟩ :=
  Row.certifyTrial (d:=1) ready1_7_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
