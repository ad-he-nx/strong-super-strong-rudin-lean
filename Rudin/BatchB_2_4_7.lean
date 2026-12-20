/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_4_7 : Pattern := ⟨2,4,7,by decide,by decide,by decide⟩

theorem ready2_4_7 : c2_4_7.Ready 47 :=
  c2_4_7.prepare (d:=7) (g:=2) (j:=2) (L:=3) (mods:=[5, 8, 7])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_4_7x4 : Row.Valid 11 51 ⟨8,16,28⟩ :=
  Row.certifyTrial (d:=4) ready2_4_7 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
