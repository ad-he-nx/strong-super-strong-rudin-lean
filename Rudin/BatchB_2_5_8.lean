/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_5_8 : Pattern := ⟨2,5,8,by decide,by decide,by decide⟩

theorem ready2_5_8 : c2_5_8.Ready 47 :=
  c2_5_8.prepare (d:=10) (g:=2) (j:=2) (L:=3) (mods:=[5, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_5_8x3 : Row.Valid 11 51 ⟨6,15,24⟩ :=
  Row.certifyTrial (d:=3) ready2_5_8 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
