/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_5_26 : Pattern := ⟨3,5,26,by decide,by decide,by decide⟩

theorem ready3_5_26 : c3_5_26.Ready 53 :=
  c3_5_26.prepare (d:=130) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 5, 16, 13, 7])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_5_26x1 : Row.Valid 11 51 ⟨3,5,26⟩ :=
  Row.certifyTrial (d:=1) ready3_5_26 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
