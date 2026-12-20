/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_10_19 : Pattern := ⟨1,10,19,by decide,by decide,by decide⟩

theorem ready1_10_19 : c1_10_19.Ready 52 :=
  c1_10_19.fastReady_sound (d:=190) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_10_19x1 : Row.Valid 11 51 ⟨1,10,19⟩ :=
  Row.certifyTrial (d:=1) ready1_10_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
