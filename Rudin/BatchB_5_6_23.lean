/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_6_23 : Pattern := ⟨5,6,23,by decide,by decide,by decide⟩

theorem ready5_6_23 : c5_6_23.Ready 58 :=
  c5_6_23.prepare (d:=138) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 5, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_6_23x1 : Row.Valid 11 51 ⟨5,6,23⟩ :=
  Row.certifyTrial (d:=1) ready5_6_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
