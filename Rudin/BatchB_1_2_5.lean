/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_5 : Pattern := ⟨1,2,5,by decide,by decide,by decide⟩

theorem ready1_2_5 : c1_2_5.Ready 72 :=
  c1_2_5.prepare (d:=10) (g:=1) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_2_5x5 : Row.Valid 11 51 ⟨5,10,25⟩ :=
  Row.certifyTrial (d:=5) ready1_2_5 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
