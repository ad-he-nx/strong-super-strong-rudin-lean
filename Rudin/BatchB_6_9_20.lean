/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_9_20 : Pattern := ⟨6,9,20,by decide,by decide,by decide⟩

theorem ready6_9_20 : c6_9_20.Ready 38 :=
  c6_9_20.prepare (d:=5) (g:=6) (j:=2) (L:=3) (mods:=[5, 8, 9, 7, 11, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_9_20x1 : Row.Valid 11 51 ⟨6,9,20⟩ :=
  Row.certifyTrial (d:=1) ready6_9_20 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
