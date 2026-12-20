/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_6_13 : Pattern := ⟨4,6,13,by decide,by decide,by decide⟩

theorem ready4_6_13 : c4_6_13.Ready 49 :=
  c4_6_13.prepare (d:=78) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_6_13x2 : Row.Valid 11 51 ⟨8,12,26⟩ :=
  Row.certifyTrial (d:=2) ready4_6_13 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
