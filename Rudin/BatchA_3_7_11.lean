/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_7_11 : Pattern := ⟨3,7,11,by decide,by decide,by decide⟩

theorem ready3_7_11 : c3_7_11.Ready 43 :=
  c3_7_11.fastReady_sound (d:=77) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 7, 9, 11, 32])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_7_11x1 : Row.Valid 9 51 ⟨3,7,11⟩ :=
  Row.certifyTrial (d:=1) ready3_7_11 (by decide +kernel) (by decide) (by decide)

theorem row3_7_11x2 : Row.Valid 9 51 ⟨6,14,22⟩ :=
  Row.certifyTrial (d:=2) ready3_7_11 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
