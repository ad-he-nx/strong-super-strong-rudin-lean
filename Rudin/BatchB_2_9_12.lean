/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_9_12 : Pattern := ⟨2,9,12,by decide,by decide,by decide⟩

theorem ready2_9_12 : c2_9_12.Ready 44 :=
  c2_9_12.prepare (d:=3) (g:=6) (j:=2) (L:=3) (mods:=[5, 8, 7, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_9_12x2 : Row.Valid 11 51 ⟨4,18,24⟩ :=
  Row.certifyTrial (d:=2) ready2_9_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
