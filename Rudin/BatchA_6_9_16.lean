/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_9_16 : Pattern := ⟨6,9,16,by decide,by decide,by decide⟩

theorem ready6_9_16 : c6_9_16.Ready 39 :=
  c6_9_16.fastReady_sound (d:=1) (g:=12) (j:=2) (L:=3) (mods:=[8, 9, 5, 7, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row6_9_16x1 : Row.Valid 9 51 ⟨6,9,16⟩ :=
  Row.certifyTrial (d:=1) ready6_9_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
