/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_7_14 : Pattern := ⟨4,7,14,by decide,by decide,by decide⟩

theorem ready4_7_14 : c4_7_14.Ready 40 :=
  c4_7_14.prepare (d:=2) (g:=7) (j:=2) (L:=3) (mods:=[8, 3, 16, 9, 5, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_7_14x2 : Row.Valid 11 51 ⟨8,14,28⟩ :=
  Row.certifyTrial (d:=2) ready4_7_14 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
