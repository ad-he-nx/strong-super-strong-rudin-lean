/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_6_27 : Pattern := ⟨4,6,27,by decide,by decide,by decide⟩

theorem ready4_6_27 : c4_6_27.Ready 36 :=
  c4_6_27.prepare (d:=2) (g:=9) (j:=2) (L:=3) (mods:=[8, 9, 7, 16, 23])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_6_27x1 : Row.Valid 11 51 ⟨4,6,27⟩ :=
  Row.certifyTrial (d:=1) ready4_6_27 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
