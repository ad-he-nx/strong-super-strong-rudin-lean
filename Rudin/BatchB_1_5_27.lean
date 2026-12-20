/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_5_27 : Pattern := ⟨1,5,27,by decide,by decide,by decide⟩

theorem ready1_5_27 : c1_5_27.Ready 36 :=
  c1_5_27.prepare (d:=15) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 13, 11, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_5_27x1 : Row.Valid 11 51 ⟨1,5,27⟩ :=
  Row.certifyTrial (d:=1) ready1_5_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
