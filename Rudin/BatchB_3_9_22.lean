/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_9_22 : Pattern := ⟨3,9,22,by decide,by decide,by decide⟩

theorem ready3_9_22 : c3_9_22.Ready 48 :=
  c3_9_22.prepare (d:=22) (g:=3) (j:=2) (L:=3) (mods:=[9, 8, 11, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_9_22x1 : Row.Valid 11 51 ⟨3,9,22⟩ :=
  Row.certifyTrial (d:=1) ready3_9_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
