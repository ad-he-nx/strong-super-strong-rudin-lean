/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_6_18 : Pattern := ⟨1,6,18,by decide,by decide,by decide⟩

theorem ready1_6_18 : c1_6_18.Ready 39 :=
  c1_6_18.fastReady_sound (d:=3) (g:=6) (j:=2) (L:=3) (mods:=[8, 9, 5, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_6_18x1 : Row.Valid 9 51 ⟨1,6,18⟩ :=
  Row.certifyTrial (d:=1) ready1_6_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
