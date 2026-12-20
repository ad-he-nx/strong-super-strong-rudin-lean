/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_14_17 : Pattern := ⟨1,14,17,by decide,by decide,by decide⟩

theorem ready1_14_17 : c1_14_17.Ready 53 :=
  c1_14_17.prepare (d:=238) (g:=1) (j:=2) (L:=3) (mods:=[8, 3, 13, 9, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_14_17x1 : Row.Valid 11 51 ⟨1,14,17⟩ :=
  Row.certifyTrial (d:=1) ready1_14_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
