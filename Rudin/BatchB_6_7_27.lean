/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_7_27 : Pattern := ⟨6,7,27,by decide,by decide,by decide⟩

theorem ready6_7_27 : c6_7_27.Ready 54 :=
  c6_7_27.prepare (d:=21) (g:=3) (j:=2) (L:=3) (mods:=[7, 9, 5, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_7_27x1 : Row.Valid 11 51 ⟨6,7,27⟩ :=
  Row.certifyTrial (d:=1) ready6_7_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
