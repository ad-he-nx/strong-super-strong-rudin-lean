/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c7_10_19 : Pattern := ⟨7,10,19,by decide,by decide,by decide⟩

theorem ready7_10_19 : c7_10_19.Ready 45 :=
  c7_10_19.prepare (d:=190) (g:=1) (j:=2) (L:=3) (mods:=[9, 7, 8, 16, 5, 19])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row7_10_19x1 : Row.Valid 11 51 ⟨7,10,19⟩ :=
  Row.certifyTrial (d:=1) ready7_10_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
