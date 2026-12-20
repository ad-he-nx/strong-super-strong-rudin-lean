/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_4_27 : Pattern := ⟨2,4,27,by decide,by decide,by decide⟩

theorem ready2_4_27 : c2_4_27.Ready 36 :=
  c2_4_27.prepare (d:=3) (g:=6) (j:=2) (L:=3) (mods:=[3, 5, 8, 23])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_4_27x1 : Row.Valid 11 51 ⟨2,4,27⟩ :=
  Row.certifyTrial (d:=1) ready2_4_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
