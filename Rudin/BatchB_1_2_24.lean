/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_24 : Pattern := ⟨1,2,24,by decide,by decide,by decide⟩

theorem ready1_2_24 : c1_2_24.Ready 41 :=
  c1_2_24.prepare (d:=3) (g:=4) (j:=2) (L:=2) (mods:=[8, 9, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_2_24x1 : Row.Valid 11 51 ⟨1,2,24⟩ :=
  Row.certifyTrial (d:=1) ready1_2_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
