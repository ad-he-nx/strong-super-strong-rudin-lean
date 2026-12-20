/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_11_17 : Pattern := ⟨3,11,17,by decide,by decide,by decide⟩

theorem ready3_11_17 : c3_11_17.Ready 46 :=
  c3_11_17.prepare (d:=187) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 7, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_11_17x1 : Row.Valid 11 51 ⟨3,11,17⟩ :=
  Row.certifyTrial (d:=1) ready3_11_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
