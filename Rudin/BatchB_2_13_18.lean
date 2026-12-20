/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_13_18 : Pattern := ⟨2,13,18,by decide,by decide,by decide⟩

theorem ready2_13_18 : c2_13_18.Ready 41 :=
  c2_13_18.prepare (d:=26) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 11, 13, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_13_18x1 : Row.Valid 11 51 ⟨2,13,18⟩ :=
  Row.certifyTrial (d:=1) ready2_13_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
