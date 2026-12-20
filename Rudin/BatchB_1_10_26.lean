/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_10_26 : Pattern := ⟨1,10,26,by decide,by decide,by decide⟩

theorem ready1_10_26 : c1_10_26.Ready 47 :=
  c1_10_26.fastReady_sound (d:=65) (g:=2) (j:=2) (L:=3) (mods:=[5, 8, 13])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_10_26x1 : Row.Valid 11 51 ⟨1,10,26⟩ :=
  Row.certifyTrial (d:=1) ready1_10_26 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
