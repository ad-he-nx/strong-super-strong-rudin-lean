/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_13_21 : Pattern := ⟨4,13,21,by decide,by decide,by decide⟩

theorem ready4_13_21 : c4_13_21.Ready 83 :=
  c4_13_21.prepare (d:=273) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 7, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_13_21x1 : Row.Valid 11 51 ⟨4,13,21⟩ :=
  Row.certifyTrial (d:=1) ready4_13_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
