/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_27 : Pattern := ⟨1,2,27,by decide,by decide,by decide⟩

theorem ready1_2_27 : c1_2_27.Ready 44 :=
  c1_2_27.prepare (d:=6) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 5, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_2_27x1 : Row.Valid 11 51 ⟨1,2,27⟩ :=
  Row.certifyTrial (d:=1) ready1_2_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
