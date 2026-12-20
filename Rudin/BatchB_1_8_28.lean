/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_8_28 : Pattern := ⟨1,8,28,by decide,by decide,by decide⟩

theorem ready1_8_28 : c1_8_28.Ready 45 :=
  c1_8_28.prepare (d:=14) (g:=4) (j:=2) (L:=3) (mods:=[3, 5, 7, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_8_28x1 : Row.Valid 11 51 ⟨1,8,28⟩ :=
  Row.certifyTrial (d:=1) ready1_8_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
