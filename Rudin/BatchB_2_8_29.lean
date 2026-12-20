/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_8_29 : Pattern := ⟨2,8,29,by decide,by decide,by decide⟩

theorem ready2_8_29 : c2_8_29.Ready 36 :=
  c2_8_29.prepare (d:=58) (g:=2) (j:=2) (L:=3) (mods:=[8, 9, 7, 16, 29])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_8_29x1 : Row.Valid 11 51 ⟨2,8,29⟩ :=
  Row.certifyTrial (d:=1) ready2_8_29 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
