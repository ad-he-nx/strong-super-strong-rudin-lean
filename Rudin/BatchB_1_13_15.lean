/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_13_15 : Pattern := ⟨1,13,15,by decide,by decide,by decide⟩

theorem ready1_13_15 : c1_13_15.Ready 54 :=
  c1_13_15.prepare (d:=195) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_13_15x1 : Row.Valid 11 51 ⟨1,13,15⟩ :=
  Row.certifyTrial (d:=1) ready1_13_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
