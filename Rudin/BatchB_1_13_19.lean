/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_13_19 : Pattern := ⟨1,13,19,by decide,by decide,by decide⟩

theorem ready1_13_19 : c1_13_19.Ready 41 :=
  c1_13_19.prepare (d:=247) (g:=1) (j:=2) (L:=3) (mods:=[8, 9, 16, 13, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_13_19x1 : Row.Valid 11 51 ⟨1,13,19⟩ :=
  Row.certifyTrial (d:=1) ready1_13_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
