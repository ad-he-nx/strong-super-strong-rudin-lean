/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_8 : Pattern := ⟨1,4,8,by decide,by decide,by decide⟩

theorem ready1_4_8 : c1_4_8.Ready 46 :=
  c1_4_8.prepare (d:=2) (g:=4) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_4_8x3 : Row.Valid 11 51 ⟨3,12,24⟩ :=
  Row.certifyTrial (d:=3) ready1_4_8 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
