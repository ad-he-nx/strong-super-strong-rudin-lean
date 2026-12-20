/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_10_13 : Pattern := ⟨1,10,13,by decide,by decide,by decide⟩

theorem ready1_10_13 : c1_10_13.Ready 56 :=
  c1_10_13.fastReady_sound (d:=130) (g:=1) (j:=2) (L:=3) (mods:=[9, 8, 13, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_10_13x2 : Row.Valid 11 51 ⟨2,20,26⟩ :=
  Row.certifyTrial (d:=2) ready1_10_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
