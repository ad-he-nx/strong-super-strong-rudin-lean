/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_5_25 : Pattern := ⟨2,5,25,by decide,by decide,by decide⟩

theorem ready2_5_25 : c2_5_25.Ready 42 :=
  c2_5_25.prepare (d:=5) (g:=5) (j:=2) (L:=3) (mods:=[3, 8, 9, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_5_25x1 : Row.Valid 11 51 ⟨2,5,25⟩ :=
  Row.certifyTrial (d:=1) ready2_5_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
