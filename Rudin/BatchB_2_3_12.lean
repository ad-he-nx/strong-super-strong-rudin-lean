/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_12 : Pattern := ⟨2,3,12,by decide,by decide,by decide⟩

theorem ready2_3_12 : c2_3_12.Ready 41 :=
  c2_3_12.prepare (d:=1) (g:=6) (j:=2) (L:=3) (mods:=[8, 9, 5, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_3_12x2 : Row.Valid 11 51 ⟨4,6,24⟩ :=
  Row.certifyTrial (d:=2) ready2_3_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
