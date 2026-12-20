/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_9_19 : Pattern := ⟨4,9,19,by decide,by decide,by decide⟩

theorem ready4_9_19 : c4_9_19.Ready 56 :=
  c4_9_19.prepare (d:=19) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 19, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_9_19x1 : Row.Valid 11 51 ⟨4,9,19⟩ :=
  Row.certifyTrial (d:=1) ready4_9_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
