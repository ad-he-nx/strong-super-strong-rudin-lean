/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_8_12 : Pattern := ⟨3,8,12,by decide,by decide,by decide⟩

theorem ready3_8_12 : c3_8_12.Ready 43 :=
  c3_8_12.prepare (d:=6) (g:=4) (j:=2) (L:=3) (mods:=[9, 8, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_8_12x2 : Row.Valid 11 51 ⟨6,16,24⟩ :=
  Row.certifyTrial (d:=2) ready3_8_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
