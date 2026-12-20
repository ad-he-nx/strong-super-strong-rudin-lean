/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_3_11 : Pattern := ⟨2,3,11,by decide,by decide,by decide⟩

theorem ready2_3_11 : c2_3_11.Ready 70 :=
  c2_3_11.fastReady_sound (d:=33) (g:=1) (j:=2) (L:=3) (mods:=[3])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_3_11x1 : Row.Valid 9 51 ⟨2,3,11⟩ :=
  Row.certifyTrial (d:=1) ready2_3_11 (by decide +kernel) (by decide) (by decide)

theorem row2_3_11x2 : Row.Valid 9 51 ⟨4,6,22⟩ :=
  Row.certifyTrial (d:=2) ready2_3_11 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
