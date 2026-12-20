/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_5_28 : Pattern := ⟨2,5,28,by decide,by decide,by decide⟩

theorem ready2_5_28 : c2_5_28.Ready 36 :=
  c2_5_28.prepare (d:=35) (g:=2) (j:=2) (L:=3) (mods:=[5, 8, 3, 7, 9, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_5_28x1 : Row.Valid 11 51 ⟨2,5,28⟩ :=
  Row.certifyTrial (d:=1) ready2_5_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
