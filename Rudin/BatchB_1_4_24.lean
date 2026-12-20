/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_24 : Pattern := ⟨1,4,24,by decide,by decide,by decide⟩

theorem ready1_4_24 : c1_4_24.Ready 41 :=
  c1_4_24.prepare (d:=6) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 5, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_4_24x1 : Row.Valid 11 51 ⟨1,4,24⟩ :=
  Row.certifyTrial (d:=1) ready1_4_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
