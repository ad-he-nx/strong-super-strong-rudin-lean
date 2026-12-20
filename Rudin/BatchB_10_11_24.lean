/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c10_11_24 : Pattern := ⟨10,11,24,by decide,by decide,by decide⟩

theorem ready10_11_24 : c10_11_24.Ready 36 :=
  c10_11_24.fastReady_sound (d:=66) (g:=2) (j:=2) (L:=3) (mods:=[5, 8, 7, 3, 11, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row10_11_24x1 : Row.Valid 11 51 ⟨10,11,24⟩ :=
  Row.certifyTrial (d:=1) ready10_11_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
