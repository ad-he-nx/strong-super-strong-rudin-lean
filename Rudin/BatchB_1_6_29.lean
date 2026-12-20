/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_6_29 : Pattern := ⟨1,6,29,by decide,by decide,by decide⟩

theorem ready1_6_29 : c1_6_29.Ready 41 :=
  c1_6_29.prepare (d:=174) (g:=1) (j:=2) (L:=3) (mods:=[7, 3, 8, 9, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_6_29x1 : Row.Valid 11 51 ⟨1,6,29⟩ :=
  Row.certifyTrial (d:=1) ready1_6_29 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
