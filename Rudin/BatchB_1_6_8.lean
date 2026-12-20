/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_6_8 : Pattern := ⟨1,6,8,by decide,by decide,by decide⟩

theorem ready1_6_8 : c1_6_8.Ready 49 :=
  c1_6_8.prepare (d:=3) (g:=4) (j:=2) (L:=3) (mods:=[8, 5, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_6_8x3 : Row.Valid 11 51 ⟨3,18,24⟩ :=
  Row.certifyTrial (d:=3) ready1_6_8 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
