/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_11_17 : Pattern := ⟨1,11,17,by decide,by decide,by decide⟩

theorem ready1_11_17 : c1_11_17.Ready 41 :=
  c1_11_17.fastReady_sound (d:=187) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 3, 16, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_11_17x1 : Row.Valid 11 51 ⟨1,11,17⟩ :=
  Row.certifyTrial (d:=1) ready1_11_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
