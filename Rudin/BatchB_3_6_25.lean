/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_6_25 : Pattern := ⟨3,6,25,by decide,by decide,by decide⟩

theorem ready3_6_25 : c3_6_25.Ready 45 :=
  c3_6_25.prepare (d:=6) (g:=5) (j:=2) (L:=3) (mods:=[9, 8, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_6_25x1 : Row.Valid 11 51 ⟨3,6,25⟩ :=
  Row.certifyTrial (d:=1) ready3_6_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
