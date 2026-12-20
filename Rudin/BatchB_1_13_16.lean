/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_13_16 : Pattern := ⟨1,13,16,by decide,by decide,by decide⟩

theorem ready1_13_16 : c1_13_16.Ready 76 :=
  c1_13_16.prepare (d:=13) (g:=4) (j:=2) (L:=3) (mods:=[9, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_13_16x1 : Row.Valid 11 51 ⟨1,13,16⟩ :=
  Row.certifyTrial (d:=1) ready1_13_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
