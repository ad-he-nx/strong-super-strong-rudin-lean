/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_11_20 : Pattern := ⟨4,11,20,by decide,by decide,by decide⟩

theorem ready4_11_20 : c4_11_20.Ready 38 :=
  c4_11_20.prepare (d:=55) (g:=2) (j:=2) (L:=3) (mods:=[5, 3, 8, 7, 11, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_11_20x1 : Row.Valid 11 51 ⟨4,11,20⟩ :=
  Row.certifyTrial (d:=1) ready4_11_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
