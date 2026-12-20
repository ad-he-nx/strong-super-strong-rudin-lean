/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_13 : Pattern := ⟨1,2,13,by decide,by decide,by decide⟩

theorem ready1_2_13 : c1_2_13.Ready 48 :=
  c1_2_13.prepare (d:=26) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 9, 11])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_2_13x2 : Row.Valid 11 51 ⟨2,4,26⟩ :=
  Row.certifyTrial (d:=2) ready1_2_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
