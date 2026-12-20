/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_7_24 : Pattern := ⟨4,7,24,by decide,by decide,by decide⟩

theorem ready4_7_24 : c4_7_24.Ready 41 :=
  c4_7_24.prepare (d:=42) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 5, 7, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_7_24x1 : Row.Valid 11 51 ⟨4,7,24⟩ :=
  Row.certifyTrial (d:=1) ready4_7_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
