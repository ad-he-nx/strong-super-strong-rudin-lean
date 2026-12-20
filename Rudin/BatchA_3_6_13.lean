/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_6_13 : Pattern := ⟨3,6,13,by decide,by decide,by decide⟩

theorem ready3_6_13 : c3_6_13.Ready 56 :=
  c3_6_13.fastReady_sound (d:=78) (g:=1) (j:=2) (L:=3) (mods:=[5, 9, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_6_13x1 : Row.Valid 9 51 ⟨3,6,13⟩ :=
  Row.certifyTrial (d:=1) ready3_6_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
