/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_10_28 : Pattern := ⟨5,10,28,by decide,by decide,by decide⟩

theorem ready5_10_28 : c5_10_28.Ready 36 :=
  c5_10_28.prepare (d:=70) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 7, 16, 32, 23])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_10_28x1 : Row.Valid 11 51 ⟨5,10,28⟩ :=
  Row.certifyTrial (d:=1) ready5_10_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
