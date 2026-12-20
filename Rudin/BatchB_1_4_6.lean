/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_6 : Pattern := ⟨1,4,6,by decide,by decide,by decide⟩

theorem ready1_4_6 : c1_4_6.Ready 65 :=
  c1_4_6.prepare (d:=6) (g:=2) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_4_6x4 : Row.Valid 11 51 ⟨4,16,24⟩ :=
  Row.certifyTrial (d:=4) ready1_4_6 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
