/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_4_26 : Pattern := ⟨3,4,26,by decide,by decide,by decide⟩

theorem ready3_4_26 : c3_4_26.Ready 36 :=
  c3_4_26.prepare (d:=26) (g:=2) (j:=2) (L:=3) (mods:=[8, 3, 13, 11, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_4_26x1 : Row.Valid 11 51 ⟨3,4,26⟩ :=
  Row.certifyTrial (d:=1) ready3_4_26 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
