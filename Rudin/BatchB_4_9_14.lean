/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_9_14 : Pattern := ⟨4,9,14,by decide,by decide,by decide⟩

theorem ready4_9_14 : c4_9_14.Ready 41 :=
  c4_9_14.prepare (d:=14) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_9_14x2 : Row.Valid 11 51 ⟨8,18,28⟩ :=
  Row.certifyTrial (d:=2) ready4_9_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
