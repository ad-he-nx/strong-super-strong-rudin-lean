/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c2_4_7 : Pattern := ⟨2,4,7,by decide,by decide,by decide⟩

theorem ready2_4_7 : c2_4_7.Ready 47 :=
  c2_4_7.fastReady_sound (d:=7) (g:=2) (j:=2) (L:=3) (mods:=[5, 8, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row2_4_7x1 : Row.Valid 9 51 ⟨2,4,7⟩ :=
  Row.certifyTrial (d:=1) ready2_4_7 (by decide +kernel) (by decide) (by decide)

theorem row2_4_7x2 : Row.Valid 9 51 ⟨4,8,14⟩ :=
  Row.certifyTrial (d:=2) ready2_4_7 (by decide +kernel) (by decide) (by decide)

theorem row2_4_7x3 : Row.Valid 9 51 ⟨6,12,21⟩ :=
  Row.certifyTrial (d:=3) ready2_4_7 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
