/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_6_26 : Pattern := ⟨1,6,26,by decide,by decide,by decide⟩

theorem ready1_6_26 : c1_6_26.Ready 36 :=
  c1_6_26.prepare (d:=39) (g:=2) (j:=2) (L:=3) (mods:=[8, 3, 16, 9, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_6_26x1 : Row.Valid 11 51 ⟨1,6,26⟩ :=
  Row.certifyTrial (d:=1) ready1_6_26 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
