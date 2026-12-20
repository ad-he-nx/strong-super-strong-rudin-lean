/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c10_11_25 : Pattern := ⟨10,11,25,by decide,by decide,by decide⟩

theorem ready10_11_25 : c10_11_25.Ready 45 :=
  c10_11_25.fastReady_sound (d:=11) (g:=5) (j:=2) (L:=3) (mods:=[8, 7, 3, 9, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row10_11_25x1 : Row.Valid 11 51 ⟨10,11,25⟩ :=
  Row.certifyTrial (d:=1) ready10_11_25 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
