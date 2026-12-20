/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_11_21 : Pattern := ⟨5,11,21,by decide,by decide,by decide⟩

theorem ready5_11_21 : c5_11_21.Ready 54 :=
  c5_11_21.prepare (d:=231) (g:=1) (j:=2) (L:=3) (mods:=[3, 5, 8, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row5_11_21x1 : Row.Valid 11 51 ⟨5,11,21⟩ :=
  Row.certifyTrial (d:=1) ready5_11_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
