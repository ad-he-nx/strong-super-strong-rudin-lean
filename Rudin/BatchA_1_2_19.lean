/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_19 : Pattern := ⟨1,2,19,by decide,by decide,by decide⟩

theorem ready1_2_19 : c1_2_19.Ready 48 :=
  c1_2_19.fastReady_sound (d:=38) (g:=1) (j:=2) (L:=3) (mods:=[8, 3, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_2_19x1 : Row.Valid 9 51 ⟨1,2,19⟩ :=
  Row.certifyTrial (d:=1) ready1_2_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
