/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_28 : Pattern := ⟨3,4,28,by decide,by decide,by decide⟩

theorem ready3_4_28 : c3_4_28.Ready 39 :=
  c3_4_28.prepare (d:=7) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 7, 5, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_4_28x1 : Row.Valid 11 51 ⟨3,4,28⟩ :=
  Row.certifyTrial (d:=1) ready3_4_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
