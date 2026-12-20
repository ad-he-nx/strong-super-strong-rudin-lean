/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_21 : Pattern := ⟨3,4,21,by decide,by decide,by decide⟩

theorem ready3_4_21 : c3_4_21.Ready 43 :=
  c3_4_21.prepare (d:=21) (g:=2) (j:=2) (L:=3) (mods:=[9, 8, 17, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_4_21x1 : Row.Valid 11 51 ⟨3,4,21⟩ :=
  Row.certifyTrial (d:=1) ready3_4_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
