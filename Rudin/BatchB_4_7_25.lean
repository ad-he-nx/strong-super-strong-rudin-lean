/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_7_25 : Pattern := ⟨4,7,25,by decide,by decide,by decide⟩

theorem ready4_7_25 : c4_7_25.Ready 56 :=
  c4_7_25.prepare (d:=7) (g:=5) (j:=2) (L:=3) (mods:=[7, 9, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_7_25x1 : Row.Valid 11 51 ⟨4,7,25⟩ :=
  Row.certifyTrial (d:=1) ready4_7_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
