/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_11_16 : Pattern := ⟨1,11,16,by decide,by decide,by decide⟩

theorem ready1_11_16 : c1_11_16.Ready 51 :=
  c1_11_16.fastReady_sound (d:=11) (g:=4) (j:=2) (L:=3) (mods:=[3, 8, 11, 9, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_11_16x1 : Row.Valid 11 51 ⟨1,11,16⟩ :=
  Row.certifyTrial (d:=1) ready1_11_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
