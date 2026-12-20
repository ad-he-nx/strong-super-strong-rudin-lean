/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_11_16 : Pattern := ⟨2,11,16,by decide,by decide,by decide⟩

theorem ready2_11_16 : c2_11_16.Ready 41 :=
  c2_11_16.prepare (d:=11) (g:=4) (j:=2) (L:=3) (mods:=[5, 8, 3, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_11_16x1 : Row.Valid 11 51 ⟨2,11,16⟩ :=
  Row.certifyTrial (d:=1) ready2_11_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
