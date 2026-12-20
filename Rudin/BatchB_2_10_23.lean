/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_10_23 : Pattern := ⟨2,10,23,by decide,by decide,by decide⟩

theorem ready2_10_23 : c2_10_23.Ready 38 :=
  c2_10_23.prepare (d:=230) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 3, 9, 7, 16, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_10_23x1 : Row.Valid 11 51 ⟨2,10,23⟩ :=
  Row.certifyTrial (d:=1) ready2_10_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
