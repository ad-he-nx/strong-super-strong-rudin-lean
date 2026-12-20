/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_11_14 : Pattern := ⟨1,11,14,by decide,by decide,by decide⟩

theorem ready1_11_14 : c1_11_14.Ready 64 :=
  c1_11_14.fastReady_sound (d:=154) (g:=1) (j:=2) (L:=3) (mods:=[8, 7, 5, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_11_14x2 : Row.Valid 11 51 ⟨2,22,28⟩ :=
  Row.certifyTrial (d:=2) ready1_11_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
