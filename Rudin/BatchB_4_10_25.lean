/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_10_25 : Pattern := ⟨4,10,25,by decide,by decide,by decide⟩

theorem ready4_10_25 : c4_10_25.Ready 37 :=
  c4_10_25.prepare (d:=10) (g:=5) (j:=2) (L:=3) (mods:=[9, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_10_25x1 : Row.Valid 11 51 ⟨4,10,25⟩ :=
  Row.certifyTrial (d:=1) ready4_10_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
