/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_5_29 : Pattern := ⟨4,5,29,by decide,by decide,by decide⟩

theorem ready4_5_29 : c4_5_29.Ready 74 :=
  c4_5_29.prepare (d:=145) (g:=1) (j:=2) (L:=3) (mods:=[5, 3, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_5_29x1 : Row.Valid 11 51 ⟨4,5,29⟩ :=
  Row.certifyTrial (d:=1) ready4_5_29 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
