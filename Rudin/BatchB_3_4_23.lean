/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_23 : Pattern := ⟨3,4,23,by decide,by decide,by decide⟩

theorem ready3_4_23 : c3_4_23.Ready 51 :=
  c3_4_23.prepare (d:=23) (g:=2) (j:=2) (L:=3) (mods:=[8, 3, 5, 9, 19])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_4_23x1 : Row.Valid 11 51 ⟨3,4,23⟩ :=
  Row.certifyTrial (d:=1) ready3_4_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
