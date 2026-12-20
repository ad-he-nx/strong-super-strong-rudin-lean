/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_8_14 : Pattern := ⟨5,8,14,by decide,by decide,by decide⟩

theorem ready5_8_14 : c5_8_14.Ready 41 :=
  c5_8_14.prepare (d:=7) (g:=4) (j:=2) (L:=3) (mods:=[8, 9, 5, 7, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_8_14x2 : Row.Valid 11 51 ⟨10,16,28⟩ :=
  Row.certifyTrial (d:=2) ready5_8_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
