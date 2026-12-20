/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_12_19 : Pattern := ⟨2,12,19,by decide,by decide,by decide⟩

theorem ready2_12_19 : c2_12_19.Ready 39 :=
  c2_12_19.prepare (d:=57) (g:=2) (j:=2) (L:=3) (mods:=[5, 8, 7, 9, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_12_19x1 : Row.Valid 11 51 ⟨2,12,19⟩ :=
  Row.certifyTrial (d:=1) ready2_12_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
