/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_13 : Pattern := ⟨2,3,13,by decide,by decide,by decide⟩

theorem ready2_3_13 : c2_3_13.Ready 54 :=
  c2_3_13.prepare (d:=39) (g:=1) (j:=2) (L:=3) (mods:=[8, 3, 5, 11, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_3_13x2 : Row.Valid 11 51 ⟨4,6,26⟩ :=
  Row.certifyTrial (d:=2) ready2_3_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
