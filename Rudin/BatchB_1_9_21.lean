/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_9_21 : Pattern := ⟨1,9,21,by decide,by decide,by decide⟩

theorem ready1_9_21 : c1_9_21.Ready 39 :=
  c1_9_21.prepare (d:=21) (g:=3) (j:=2) (L:=3) (mods:=[9, 7, 5, 8, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_9_21x1 : Row.Valid 11 51 ⟨1,9,21⟩ :=
  Row.certifyTrial (d:=1) ready1_9_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
