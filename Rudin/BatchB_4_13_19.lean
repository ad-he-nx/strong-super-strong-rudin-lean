/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c4_13_19 : Pattern := ⟨4,13,19,by decide,by decide,by decide⟩

theorem ready4_13_19 : c4_13_19.Ready 46 :=
  c4_13_19.prepare (d:=247) (g:=1) (j:=2) (L:=3) (mods:=[5, 9, 8, 13, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row4_13_19x1 : Row.Valid 11 51 ⟨4,13,19⟩ :=
  Row.certifyTrial (d:=1) ready4_13_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
