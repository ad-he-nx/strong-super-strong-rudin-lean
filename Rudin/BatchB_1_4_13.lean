/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_13 : Pattern := ⟨1,4,13,by decide,by decide,by decide⟩

theorem ready1_4_13 : c1_4_13.Ready 66 :=
  c1_4_13.prepare (d:=13) (g:=2) (j:=2) (L:=3) (mods:=[8, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_4_13x2 : Row.Valid 11 51 ⟨2,8,26⟩ :=
  Row.certifyTrial (d:=2) ready1_4_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
