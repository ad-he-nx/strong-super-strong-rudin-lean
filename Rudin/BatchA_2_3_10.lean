/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_10 : Pattern := ⟨2,3,10,by decide,by decide,by decide⟩

theorem ready2_3_10 : c2_3_10.Ready 43 :=
  c2_3_10.fastReady_sound (d:=30) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 3, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_3_10x1 : Row.Valid 9 51 ⟨2,3,10⟩ :=
  Row.certifyTrial (d:=1) ready2_3_10 (by decide +kernel) (by decide) (by decide)

theorem row2_3_10x2 : Row.Valid 9 51 ⟨4,6,20⟩ :=
  Row.certifyTrial (d:=2) ready2_3_10 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
