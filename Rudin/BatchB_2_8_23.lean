/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_8_23 : Pattern := ⟨2,8,23,by decide,by decide,by decide⟩

theorem ready2_8_23 : c2_8_23.Ready 37 :=
  c2_8_23.prepare (d:=46) (g:=2) (j:=2) (L:=3) (mods:=[9, 8, 7, 5, 23])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_8_23x1 : Row.Valid 11 51 ⟨2,8,23⟩ :=
  Row.certifyTrial (d:=1) ready2_8_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
