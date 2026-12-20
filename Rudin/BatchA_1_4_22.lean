/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_22 : Pattern := ⟨1,4,22,by decide,by decide,by decide⟩

theorem ready1_4_22 : c1_4_22.Ready 37 :=
  c1_4_22.fastReady_sound (d:=22) (g:=2) (j:=2) (L:=3) (mods:=[8, 9, 11, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_4_22x1 : Row.Valid 9 51 ⟨1,4,22⟩ :=
  Row.certifyTrial (d:=1) ready1_4_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
