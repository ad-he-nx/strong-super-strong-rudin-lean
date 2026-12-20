/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_13_20 : Pattern := ⟨4,13,20,by decide,by decide,by decide⟩

theorem ready4_13_20 : c4_13_20.Ready 39 :=
  c4_13_20.prepare (d:=65) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 5, 7, 32, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_13_20x1 : Row.Valid 11 51 ⟨4,13,20⟩ :=
  Row.certifyTrial (d:=1) ready4_13_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
