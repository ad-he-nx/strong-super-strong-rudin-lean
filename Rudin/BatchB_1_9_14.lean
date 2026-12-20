/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_9_14 : Pattern := ⟨1,9,14,by decide,by decide,by decide⟩

theorem ready1_9_14 : c1_9_14.Ready 52 :=
  c1_9_14.prepare (d:=14) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 7, 5, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_9_14x2 : Row.Valid 11 51 ⟨2,18,28⟩ :=
  Row.certifyTrial (d:=2) ready1_9_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
