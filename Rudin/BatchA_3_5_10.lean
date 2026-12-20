/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_5_10 : Pattern := ⟨3,5,10,by decide,by decide,by decide⟩

theorem ready3_5_10 : c3_5_10.Ready 62 :=
  c3_5_10.fastReady_sound (d:=2) (g:=5) (j:=2) (L:=3) (mods:=[8, 7, 3, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_5_10x1 : Row.Valid 9 51 ⟨3,5,10⟩ :=
  Row.certifyTrial (d:=1) ready3_5_10 (by decide +kernel) (by decide) (by decide)

theorem row3_5_10x2 : Row.Valid 9 51 ⟨6,10,20⟩ :=
  Row.certifyTrial (d:=2) ready3_5_10 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
