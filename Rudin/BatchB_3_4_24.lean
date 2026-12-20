/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_24 : Pattern := ⟨3,4,24,by decide,by decide,by decide⟩

theorem ready3_4_24 : c3_4_24.Ready 36 :=
  c3_4_24.prepare (d:=6) (g:=4) (j:=2) (L:=3) (mods:=[5, 9, 7])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_4_24x1 : Row.Valid 11 51 ⟨3,4,24⟩ :=
  Row.certifyTrial (d:=1) ready3_4_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
