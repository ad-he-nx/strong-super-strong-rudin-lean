/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_13_21 : Pattern := ⟨1,13,21,by decide,by decide,by decide⟩

theorem ready1_13_21 : c1_13_21.Ready 45 :=
  c1_13_21.prepare (d:=273) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 5, 16, 7, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_13_21x1 : Row.Valid 11 51 ⟨1,13,21⟩ :=
  Row.certifyTrial (d:=1) ready1_13_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
