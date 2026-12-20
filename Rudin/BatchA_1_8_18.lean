/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_8_18 : Pattern := ⟨1,8,18,by decide,by decide,by decide⟩

theorem ready1_8_18 : c1_8_18.Ready 39 :=
  c1_8_18.fastReady_sound (d:=1) (g:=12) (j:=2) (L:=3) (mods:=[5, 3, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_8_18x1 : Row.Valid 9 51 ⟨1,8,18⟩ :=
  Row.certifyTrial (d:=1) ready1_8_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
