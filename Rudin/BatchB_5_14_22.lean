/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_14_22 : Pattern := ⟨5,14,22,by decide,by decide,by decide⟩

theorem ready5_14_22 : c5_14_22.Ready 38 :=
  c5_14_22.prepare (d:=77) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 11, 16, 17])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_14_22x1 : Row.Valid 11 51 ⟨5,14,22⟩ :=
  Row.certifyTrial (d:=1) ready5_14_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
