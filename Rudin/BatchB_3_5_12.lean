/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_5_12 : Pattern := ⟨3,5,12,by decide,by decide,by decide⟩

theorem ready3_5_12 : c3_5_12.Ready 50 :=
  c3_5_12.prepare (d:=15) (g:=2) (j:=2) (L:=3) (mods:=[5, 9, 7])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_5_12x2 : Row.Valid 11 51 ⟨6,10,24⟩ :=
  Row.certifyTrial (d:=2) ready3_5_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
