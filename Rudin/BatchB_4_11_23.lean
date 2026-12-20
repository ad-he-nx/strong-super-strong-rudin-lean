/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_11_23 : Pattern := ⟨4,11,23,by decide,by decide,by decide⟩

theorem ready4_11_23 : c4_11_23.Ready 53 :=
  c4_11_23.prepare (d:=253) (g:=1) (j:=2) (L:=3) (mods:=[8, 7, 3, 11, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_11_23x1 : Row.Valid 11 51 ⟨4,11,23⟩ :=
  Row.certifyTrial (d:=1) ready4_11_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
