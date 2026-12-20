/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_7_28 : Pattern := ⟨1,7,28,by decide,by decide,by decide⟩

theorem ready1_7_28 : c1_7_28.Ready 41 :=
  c1_7_28.prepare (d:=1) (g:=14) (j:=2) (L:=3) (mods:=[9, 8, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_7_28x1 : Row.Valid 11 51 ⟨1,7,28⟩ :=
  Row.certifyTrial (d:=1) ready1_7_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
