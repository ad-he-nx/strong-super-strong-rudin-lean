/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_12_21 : Pattern := ⟨2,12,21,by decide,by decide,by decide⟩

theorem ready2_12_21 : c2_12_21.Ready 39 :=
  c2_12_21.prepare (d:=7) (g:=6) (j:=2) (L:=3) (mods:=[8, 9, 5, 7, 16, 19])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_12_21x1 : Row.Valid 11 51 ⟨2,12,21⟩ :=
  Row.certifyTrial (d:=1) ready2_12_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
