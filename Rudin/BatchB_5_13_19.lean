/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_13_19 : Pattern := ⟨5,13,19,by decide,by decide,by decide⟩

theorem ready5_13_19 : c5_13_19.Ready 39 :=
  c5_13_19.prepare (d:=247) (g:=1) (j:=2) (L:=3) (mods:=[8, 7, 3, 13, 9, 5, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_13_19x1 : Row.Valid 11 51 ⟨5,13,19⟩ :=
  Row.certifyTrial (d:=1) ready5_13_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
