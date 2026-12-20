/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_6_28 : Pattern := ⟨5,6,28,by decide,by decide,by decide⟩

theorem ready5_6_28 : c5_6_28.Ready 36 :=
  c5_6_28.prepare (d:=42) (g:=2) (j:=2) (L:=3) (mods:=[8, 7, 3, 16, 9, 5, 23])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_6_28x1 : Row.Valid 11 51 ⟨5,6,28⟩ :=
  Row.certifyTrial (d:=1) ready5_6_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
