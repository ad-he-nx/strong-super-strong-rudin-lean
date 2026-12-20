/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_9 : Pattern := ⟨3,4,9,by decide,by decide,by decide⟩

theorem ready3_4_9 : c3_4_9.Ready 54 :=
  c3_4_9.prepare (d:=1) (g:=6) (j:=2) (L:=3) (mods:=[5, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_4_9x3 : Row.Valid 11 51 ⟨9,12,27⟩ :=
  Row.certifyTrial (d:=3) ready3_4_9 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
