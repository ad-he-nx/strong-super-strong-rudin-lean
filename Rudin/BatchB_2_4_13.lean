/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_4_13 : Pattern := ⟨2,4,13,by decide,by decide,by decide⟩

theorem ready2_4_13 : c2_4_13.Ready 41 :=
  c2_4_13.prepare (d:=13) (g:=2) (j:=2) (L:=3) (mods:=[3, 8, 16, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row2_4_13x2 : Row.Valid 11 51 ⟨4,8,26⟩ :=
  Row.certifyTrial (d:=2) ready2_4_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
