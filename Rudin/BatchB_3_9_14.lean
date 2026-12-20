/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_9_14 : Pattern := ⟨3,9,14,by decide,by decide,by decide⟩

theorem ready3_9_14 : c3_9_14.Ready 57 :=
  c3_9_14.prepare (d:=14) (g:=3) (j:=2) (L:=3) (mods:=[5, 9, 8, 11])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_9_14x2 : Row.Valid 11 51 ⟨6,18,28⟩ :=
  Row.certifyTrial (d:=2) ready3_9_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
