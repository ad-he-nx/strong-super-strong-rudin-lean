/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_5_28 : Pattern := ⟨1,5,28,by decide,by decide,by decide⟩

theorem ready1_5_28 : c1_5_28.Ready 49 :=
  c1_5_28.prepare (d:=35) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 7, 5, 23, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_5_28x1 : Row.Valid 11 51 ⟨1,5,28⟩ :=
  Row.certifyTrial (d:=1) ready1_5_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
