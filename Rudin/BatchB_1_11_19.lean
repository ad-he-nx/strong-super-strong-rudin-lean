/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_11_19 : Pattern := ⟨1,11,19,by decide,by decide,by decide⟩

theorem ready1_11_19 : c1_11_19.Ready 40 :=
  c1_11_19.fastReady_sound (d:=209) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 5, 19, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_11_19x1 : Row.Valid 11 51 ⟨1,11,19⟩ :=
  Row.certifyTrial (d:=1) ready1_11_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
