/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_13_19 : Pattern := ⟨3,13,19,by decide,by decide,by decide⟩

theorem ready3_13_19 : c3_13_19.Ready 45 :=
  c3_13_19.prepare (d:=247) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 5, 19])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_13_19x1 : Row.Valid 11 51 ⟨3,13,19⟩ :=
  Row.certifyTrial (d:=1) ready3_13_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
