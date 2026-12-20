/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_9_19 : Pattern := ⟨5,9,19,by decide,by decide,by decide⟩

theorem ready5_9_19 : c5_9_19.Ready 46 :=
  c5_9_19.prepare (d:=19) (g:=3) (j:=2) (L:=3) (mods:=[5, 8, 7, 3, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_9_19x1 : Row.Valid 11 51 ⟨5,9,19⟩ :=
  Row.certifyTrial (d:=1) ready5_9_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
