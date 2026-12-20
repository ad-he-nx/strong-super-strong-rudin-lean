/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_6_17 : Pattern := ⟨1,6,17,by decide,by decide,by decide⟩

theorem ready1_6_17 : c1_6_17.Ready 47 :=
  c1_6_17.fastReady_sound (d:=102) (g:=1) (j:=2) (L:=3) (mods:=[5, 3, 8, 9, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_6_17x1 : Row.Valid 9 51 ⟨1,6,17⟩ :=
  Row.certifyTrial (d:=1) ready1_6_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
