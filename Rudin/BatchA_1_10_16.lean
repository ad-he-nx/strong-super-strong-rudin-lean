/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_10_16 : Pattern := ⟨1,10,16,by decide,by decide,by decide⟩

theorem ready1_10_16 : c1_10_16.Ready 52 :=
  c1_10_16.fastReady_sound (d:=10) (g:=4) (j:=2) (L:=3) (mods:=[5, 8, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_10_16x1 : Row.Valid 9 51 ⟨1,10,16⟩ :=
  Row.certifyTrial (d:=1) ready1_10_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
