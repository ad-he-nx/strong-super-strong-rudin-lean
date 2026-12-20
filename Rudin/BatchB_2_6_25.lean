/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_6_25 : Pattern := ⟨2,6,25,by decide,by decide,by decide⟩

theorem ready2_6_25 : c2_6_25.Ready 36 :=
  c2_6_25.prepare (d:=6) (g:=5) (j:=2) (L:=3) (mods:=[8, 3, 5, 9, 19, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_6_25x1 : Row.Valid 11 51 ⟨2,6,25⟩ :=
  Row.certifyTrial (d:=1) ready2_6_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
