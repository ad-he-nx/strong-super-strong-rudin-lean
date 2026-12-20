/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_7_26 : Pattern := ⟨6,7,26,by decide,by decide,by decide⟩

theorem ready6_7_26 : c6_7_26.Ready 36 :=
  c6_7_26.prepare (d:=182) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 7, 3, 13, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_7_26x1 : Row.Valid 11 51 ⟨6,7,26⟩ :=
  Row.certifyTrial (d:=1) ready6_7_26 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
