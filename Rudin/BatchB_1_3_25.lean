/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_25 : Pattern := ⟨1,3,25,by decide,by decide,by decide⟩

theorem ready1_3_25 : c1_3_25.Ready 40 :=
  c1_3_25.prepare (d:=3) (g:=5) (j:=2) (L:=3) (mods:=[3, 8, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_3_25x1 : Row.Valid 11 51 ⟨1,3,25⟩ :=
  Row.certifyTrial (d:=1) ready1_3_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
