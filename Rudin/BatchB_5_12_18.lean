/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_12_18 : Pattern := ⟨5,12,18,by decide,by decide,by decide⟩

theorem ready5_12_18 : c5_12_18.Ready 39 :=
  c5_12_18.prepare (d:=6) (g:=6) (j:=2) (L:=3) (mods:=[5, 8, 9, 7, 13, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_12_18x1 : Row.Valid 11 51 ⟨5,12,18⟩ :=
  Row.certifyTrial (d:=1) ready5_12_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
