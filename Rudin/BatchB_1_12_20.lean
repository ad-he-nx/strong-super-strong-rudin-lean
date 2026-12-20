/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_12_20 : Pattern := ⟨1,12,20,by decide,by decide,by decide⟩

theorem ready1_12_20 : c1_12_20.Ready 40 :=
  c1_12_20.prepare (d:=15) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 11, 5, 9, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_12_20x1 : Row.Valid 11 51 ⟨1,12,20⟩ :=
  Row.certifyTrial (d:=1) ready1_12_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
