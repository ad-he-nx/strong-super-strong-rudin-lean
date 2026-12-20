/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_9_28 : Pattern := ⟨4,9,28,by decide,by decide,by decide⟩

theorem ready4_9_28 : c4_9_28.Ready 41 :=
  c4_9_28.prepare (d:=7) (g:=6) (j:=2) (L:=3) (mods:=[3, 5, 7, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_9_28x1 : Row.Valid 11 51 ⟨4,9,28⟩ :=
  Row.certifyTrial (d:=1) ready4_9_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
