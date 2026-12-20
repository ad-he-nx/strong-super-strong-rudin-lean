/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_3_9 : Pattern := ⟨1,3,9,by decide,by decide,by decide⟩

theorem ready1_3_9 : c1_3_9.Ready 44 :=
  c1_3_9.prepare (d:=3) (g:=3) (j:=2) (L:=3) (mods:=[9, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_3_9x3 : Row.Valid 11 51 ⟨3,9,27⟩ :=
  Row.certifyTrial (d:=3) ready1_3_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
