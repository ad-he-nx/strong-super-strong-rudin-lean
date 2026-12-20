/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_5_10 : Pattern := ⟨4,5,10,by decide,by decide,by decide⟩

theorem ready4_5_10 : c4_5_10.Ready 43 :=
  c4_5_10.fastReady_sound (d:=2) (g:=5) (j:=2) (L:=3) (mods:=[8, 3, 16, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_5_10x1 : Row.Valid 9 51 ⟨4,5,10⟩ :=
  Row.certifyTrial (d:=1) ready4_5_10 (by decide +kernel) (by decide) (by decide)

theorem row4_5_10x2 : Row.Valid 9 51 ⟨8,10,20⟩ :=
  Row.certifyTrial (d:=2) ready4_5_10 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
