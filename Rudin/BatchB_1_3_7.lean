/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_7 : Pattern := ⟨1,3,7,by decide,by decide,by decide⟩

theorem ready1_3_7 : c1_3_7.Ready 58 :=
  c1_3_7.prepare (d:=21) (g:=1) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_3_7x4 : Row.Valid 11 51 ⟨4,12,28⟩ :=
  Row.certifyTrial (d:=4) ready1_3_7 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
