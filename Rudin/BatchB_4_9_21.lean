/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_9_21 : Pattern := ⟨4,9,21,by decide,by decide,by decide⟩

theorem ready4_9_21 : c4_9_21.Ready 54 :=
  c4_9_21.prepare (d:=21) (g:=3) (j:=2) (L:=3) (mods:=[8, 9, 7, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_9_21x1 : Row.Valid 11 51 ⟨4,9,21⟩ :=
  Row.certifyTrial (d:=1) ready4_9_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
