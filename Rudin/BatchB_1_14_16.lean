/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_14_16 : Pattern := ⟨1,14,16,by decide,by decide,by decide⟩

theorem ready1_14_16 : c1_14_16.Ready 45 :=
  c1_14_16.prepare (d:=14) (g:=4) (j:=2) (L:=3) (mods:=[8, 7, 3, 9, 5, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_14_16x1 : Row.Valid 11 51 ⟨1,14,16⟩ :=
  Row.certifyTrial (d:=1) ready1_14_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
