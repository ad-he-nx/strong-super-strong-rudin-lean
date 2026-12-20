/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_12_23 : Pattern := ⟨4,12,23,by decide,by decide,by decide⟩

theorem ready4_12_23 : c4_12_23.Ready 37 :=
  c4_12_23.prepare (d:=69) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 9, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_12_23x1 : Row.Valid 11 51 ⟨4,12,23⟩ :=
  Row.certifyTrial (d:=1) ready4_12_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
