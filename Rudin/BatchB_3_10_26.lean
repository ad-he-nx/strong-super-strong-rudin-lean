/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_10_26 : Pattern := ⟨3,10,26,by decide,by decide,by decide⟩

theorem ready3_10_26 : c3_10_26.Ready 37 :=
  c3_10_26.prepare (d:=65) (g:=2) (j:=2) (L:=3) (mods:=[8, 3, 7, 13, 5, 9, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_10_26x1 : Row.Valid 11 51 ⟨3,10,26⟩ :=
  Row.certifyTrial (d:=1) ready3_10_26 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
