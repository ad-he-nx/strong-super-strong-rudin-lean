/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_8_27 : Pattern := ⟨3,8,27,by decide,by decide,by decide⟩

theorem ready3_8_27 : c3_8_27.Ready 57 :=
  c3_8_27.prepare (d:=6) (g:=6) (j:=2) (L:=3) (mods:=[8, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_8_27x1 : Row.Valid 11 51 ⟨3,8,27⟩ :=
  Row.certifyTrial (d:=1) ready3_8_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
