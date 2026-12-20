/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c10_12_23 : Pattern := ⟨10,12,23,by decide,by decide,by decide⟩

theorem ready10_12_23 : c10_12_23.Ready 37 :=
  c10_12_23.fastReady_sound (d:=69) (g:=2) (j:=2) (L:=3) (mods:=[5, 8, 3, 16, 9, 11, 23])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row10_12_23x1 : Row.Valid 11 51 ⟨10,12,23⟩ :=
  Row.certifyTrial (d:=1) ready10_12_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
