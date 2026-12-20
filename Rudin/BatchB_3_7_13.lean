/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_7_13 : Pattern := ⟨3,7,13,by decide,by decide,by decide⟩

theorem ready3_7_13 : c3_7_13.Ready 48 :=
  c3_7_13.prepare (d:=91) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 7, 5, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_7_13x2 : Row.Valid 11 51 ⟨6,14,26⟩ :=
  Row.certifyTrial (d:=2) ready3_7_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
