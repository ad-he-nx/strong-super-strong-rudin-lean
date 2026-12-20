/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_8 : Pattern := ⟨1,3,8,by decide,by decide,by decide⟩

theorem ready1_3_8 : c1_3_8.Ready 58 :=
  c1_3_8.prepare (d:=6) (g:=2) (j:=2) (L:=3) (mods:=[5, 3, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_3_8x3 : Row.Valid 11 51 ⟨3,9,24⟩ :=
  Row.certifyTrial (d:=3) ready1_3_8 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
