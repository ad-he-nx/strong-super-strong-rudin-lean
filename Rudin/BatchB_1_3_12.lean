/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_12 : Pattern := ⟨1,3,12,by decide,by decide,by decide⟩

theorem ready1_3_12 : c1_3_12.Ready 50 :=
  c1_3_12.prepare (d:=1) (g:=6) (j:=2) (L:=3) (mods:=[9, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_3_12x2 : Row.Valid 11 51 ⟨2,6,24⟩ :=
  Row.certifyTrial (d:=2) ready1_3_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
