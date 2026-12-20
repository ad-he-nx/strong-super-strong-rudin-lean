/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_7_10 : Pattern := ⟨1,7,10,by decide,by decide,by decide⟩

theorem ready1_7_10 : c1_7_10.Ready 71 :=
  c1_7_10.fastReady_sound (d:=70) (g:=1) (j:=2) (L:=3) (mods:=[9, 8, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_7_10x1 : Row.Valid 9 51 ⟨1,7,10⟩ :=
  Row.certifyTrial (d:=1) ready1_7_10 (by decide +kernel) (by decide) (by decide)

theorem row1_7_10x2 : Row.Valid 9 51 ⟨2,14,20⟩ :=
  Row.certifyTrial (d:=2) ready1_7_10 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
