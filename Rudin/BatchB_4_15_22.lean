/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_15_22 : Pattern := ⟨4,15,22,by decide,by decide,by decide⟩

theorem ready4_15_22 : c4_15_22.Ready 75 :=
  c4_15_22.prepare (d:=330) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 7, 5, 11])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_15_22x1 : Row.Valid 11 51 ⟨4,15,22⟩ :=
  Row.certifyTrial (d:=1) ready4_15_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
