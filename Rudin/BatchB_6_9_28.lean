/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_9_28 : Pattern := ⟨6,9,28,by decide,by decide,by decide⟩

theorem ready6_9_28 : c6_9_28.Ready 36 :=
  c6_9_28.prepare (d:=7) (g:=6) (j:=2) (L:=3) (mods:=[8, 9, 11, 7, 32, 19])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_9_28x1 : Row.Valid 11 51 ⟨6,9,28⟩ :=
  Row.certifyTrial (d:=1) ready6_9_28 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
