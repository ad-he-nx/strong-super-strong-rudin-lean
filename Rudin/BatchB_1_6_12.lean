/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_6_12 : Pattern := ⟨1,6,12,by decide,by decide,by decide⟩

theorem ready1_6_12 : c1_6_12.Ready 43 :=
  c1_6_12.prepare (d:=2) (g:=6) (j:=2) (L:=3) (mods:=[5, 9, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_6_12x2 : Row.Valid 11 51 ⟨2,12,24⟩ :=
  Row.certifyTrial (d:=2) ready1_6_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
