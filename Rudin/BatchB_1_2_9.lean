/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_9 : Pattern := ⟨1,2,9,by decide,by decide,by decide⟩

theorem ready1_2_9 : c1_2_9.Ready 55 :=
  c1_2_9.prepare (d:=2) (g:=3) (j:=2) (L:=3) (mods:=[3, 7])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_2_9x3 : Row.Valid 11 51 ⟨3,6,27⟩ :=
  Row.certifyTrial (d:=3) ready1_2_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
