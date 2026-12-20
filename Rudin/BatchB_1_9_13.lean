/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_9_13 : Pattern := ⟨1,9,13,by decide,by decide,by decide⟩

theorem ready1_9_13 : c1_9_13.Ready 54 :=
  c1_9_13.prepare (d:=13) (g:=3) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_9_13x2 : Row.Valid 11 51 ⟨2,18,26⟩ :=
  Row.certifyTrial (d:=2) ready1_9_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
