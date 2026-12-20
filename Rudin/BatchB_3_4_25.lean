/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_25 : Pattern := ⟨3,4,25,by decide,by decide,by decide⟩

theorem ready3_4_25 : c3_4_25.Ready 48 :=
  c3_4_25.prepare (d:=1) (g:=10) (j:=2) (L:=3) (mods:=[3, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_4_25x1 : Row.Valid 11 51 ⟨3,4,25⟩ :=
  Row.certifyTrial (d:=1) ready3_4_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
