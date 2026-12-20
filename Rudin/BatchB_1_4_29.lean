/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_29 : Pattern := ⟨1,4,29,by decide,by decide,by decide⟩

theorem ready1_4_29 : c1_4_29.Ready 48 :=
  c1_4_29.prepare (d:=29) (g:=2) (j:=2) (L:=3) (mods:=[8, 9, 7])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_4_29x1 : Row.Valid 11 51 ⟨1,4,29⟩ :=
  Row.certifyTrial (d:=1) ready1_4_29 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
