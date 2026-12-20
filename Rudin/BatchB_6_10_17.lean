/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_10_17 : Pattern := ⟨6,10,17,by decide,by decide,by decide⟩

theorem ready6_10_17 : c6_10_17.Ready 39 :=
  c6_10_17.prepare (d:=170) (g:=1) (j:=2) (L:=3) (mods:=[8, 3, 11, 5, 16, 7, 17])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_10_17x1 : Row.Valid 11 51 ⟨6,10,17⟩ :=
  Row.certifyTrial (d:=1) ready6_10_17 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
