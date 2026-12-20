/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_10_27 : Pattern := ⟨3,10,27,by decide,by decide,by decide⟩

theorem ready3_10_27 : c3_10_27.Ready 42 :=
  c3_10_27.prepare (d:=30) (g:=3) (j:=2) (L:=3) (mods:=[5, 9, 8, 17])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_10_27x1 : Row.Valid 11 51 ⟨3,10,27⟩ :=
  Row.certifyTrial (d:=1) ready3_10_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
