/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_6_12 : Pattern := ⟨5,6,12,by decide,by decide,by decide⟩

theorem ready5_6_12 : c5_6_12.Ready 41 :=
  c5_6_12.prepare (d:=2) (g:=6) (j:=2) (L:=3) (mods:=[9, 8, 7])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_6_12x2 : Row.Valid 11 51 ⟨10,12,24⟩ :=
  Row.certifyTrial (d:=2) ready5_6_12 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
