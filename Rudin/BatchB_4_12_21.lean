/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_12_21 : Pattern := ⟨4,12,21,by decide,by decide,by decide⟩

theorem ready4_12_21 : c4_12_21.Ready 38 :=
  c4_12_21.prepare (d:=7) (g:=6) (j:=2) (L:=3) (mods:=[9, 8, 17, 7, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_12_21x1 : Row.Valid 11 51 ⟨4,12,21⟩ :=
  Row.certifyTrial (d:=1) ready4_12_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
