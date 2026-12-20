/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_5_24 : Pattern := ⟨1,5,24,by decide,by decide,by decide⟩

theorem ready1_5_24 : c1_5_24.Ready 51 :=
  c1_5_24.prepare (d:=30) (g:=2) (j:=2) (L:=3) (mods:=[5, 8, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_5_24x1 : Row.Valid 11 51 ⟨1,5,24⟩ :=
  Row.certifyTrial (d:=1) ready1_5_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
