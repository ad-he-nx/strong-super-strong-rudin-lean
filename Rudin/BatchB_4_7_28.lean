/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_7_28 : Pattern := ⟨4,7,28,by decide,by decide,by decide⟩

theorem ready4_7_28 : c4_7_28.Ready 36 :=
  c4_7_28.prepare (d:=1) (g:=14) (j:=2) (L:=3) (mods:=[9, 8, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_7_28x1 : Row.Valid 11 51 ⟨4,7,28⟩ :=
  Row.certifyTrial (d:=1) ready4_7_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
