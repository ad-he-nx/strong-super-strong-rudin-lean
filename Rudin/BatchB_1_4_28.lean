/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_28 : Pattern := ⟨1,4,28,by decide,by decide,by decide⟩

theorem ready1_4_28 : c1_4_28.Ready 36 :=
  c1_4_28.prepare (d:=7) (g:=4) (j:=2) (L:=3) (mods:=[9, 7, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_4_28x1 : Row.Valid 11 51 ⟨1,4,28⟩ :=
  Row.certifyTrial (d:=1) ready1_4_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
