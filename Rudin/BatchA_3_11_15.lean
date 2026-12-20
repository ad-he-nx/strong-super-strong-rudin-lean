/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_11_15 : Pattern := ⟨3,11,15,by decide,by decide,by decide⟩

theorem ready3_11_15 : c3_11_15.Ready 42 :=
  c3_11_15.fastReady_sound (d:=165) (g:=1) (j:=2) (L:=3) (mods:=[9, 8, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_11_15x1 : Row.Valid 9 51 ⟨3,11,15⟩ :=
  Row.certifyTrial (d:=1) ready3_11_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
