/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c5_6_15 : Pattern := ⟨5,6,15,by decide,by decide,by decide⟩

theorem ready5_6_15 : c5_6_15.Ready 52 :=
  c5_6_15.fastReady_sound (d:=10) (g:=3) (j:=2) (L:=3) (mods:=[9, 8, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row5_6_15x1 : Row.Valid 9 51 ⟨5,6,15⟩ :=
  Row.certifyTrial (d:=1) ready5_6_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
