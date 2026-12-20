/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_14 : Pattern := ⟨3,4,14,by decide,by decide,by decide⟩

theorem ready3_4_14 : c3_4_14.Ready 40 :=
  c3_4_14.prepare (d:=14) (g:=2) (j:=2) (L:=3) (mods:=[5, 8, 3, 7, 16, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_4_14x2 : Row.Valid 11 51 ⟨6,8,28⟩ :=
  Row.certifyTrial (d:=2) ready3_4_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
