/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_7_15 : Pattern := ⟨6,7,15,by decide,by decide,by decide⟩

theorem ready6_7_15 : c6_7_15.Ready 47 :=
  c6_7_15.fastReady_sound (d:=105) (g:=1) (j:=2) (L:=3) (mods:=[9, 8, 5, 16, 7])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row6_7_15x1 : Row.Valid 9 51 ⟨6,7,15⟩ :=
  Row.certifyTrial (d:=1) ready6_7_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
