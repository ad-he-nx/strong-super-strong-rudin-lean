/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_11_25 : Pattern := ⟨5,11,25,by decide,by decide,by decide⟩

theorem ready5_11_25 : c5_11_25.Ready 37 :=
  c5_11_25.prepare (d:=11) (g:=5) (j:=2) (L:=3) (mods:=[8, 3, 11, 7, 16, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_11_25x1 : Row.Valid 11 51 ⟨5,11,25⟩ :=
  Row.certifyTrial (d:=1) ready5_11_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
