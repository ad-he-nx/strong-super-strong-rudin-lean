/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_5_11 : Pattern := ⟨4,5,11,by decide,by decide,by decide⟩

theorem ready4_5_11 : c4_5_11.Ready 51 :=
  c4_5_11.fastReady_sound (d:=55) (g:=1) (j:=2) (L:=3) (mods:=[5, 3, 11, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row4_5_11x1 : Row.Valid 9 51 ⟨4,5,11⟩ :=
  Row.certifyTrial (d:=1) ready4_5_11 (by decide +kernel) (by decide) (by decide)

theorem row4_5_11x2 : Row.Valid 9 51 ⟨8,10,22⟩ :=
  Row.certifyTrial (d:=2) ready4_5_11 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
