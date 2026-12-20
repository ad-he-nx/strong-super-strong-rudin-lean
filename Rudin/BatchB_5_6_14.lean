/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_6_14 : Pattern := ⟨5,6,14,by decide,by decide,by decide⟩

theorem ready5_6_14 : c5_6_14.Ready 47 :=
  c5_6_14.prepare (d:=21) (g:=2) (j:=2) (L:=3) (mods:=[3, 5, 7])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_6_14x2 : Row.Valid 11 51 ⟨10,12,28⟩ :=
  Row.certifyTrial (d:=2) ready5_6_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
