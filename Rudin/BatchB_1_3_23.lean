/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_23 : Pattern := ⟨1,3,23,by decide,by decide,by decide⟩

theorem ready1_3_23 : c1_3_23.Ready 37 :=
  c1_3_23.prepare (d:=69) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 3, 11, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_3_23x1 : Row.Valid 11 51 ⟨1,3,23⟩ :=
  Row.certifyTrial (d:=1) ready1_3_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
