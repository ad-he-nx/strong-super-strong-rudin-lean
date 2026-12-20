/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_9_20 : Pattern := ⟨3,9,20,by decide,by decide,by decide⟩

theorem ready3_9_20 : c3_9_20.Ready 45 :=
  c3_9_20.prepare (d:=5) (g:=6) (j:=2) (L:=3) (mods:=[8, 9, 5, 11, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_9_20x1 : Row.Valid 11 51 ⟨3,9,20⟩ :=
  Row.certifyTrial (d:=1) ready3_9_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
