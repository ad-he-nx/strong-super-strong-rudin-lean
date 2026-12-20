/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_9_23 : Pattern := ⟨6,9,23,by decide,by decide,by decide⟩

theorem ready6_9_23 : c6_9_23.Ready 47 :=
  c6_9_23.prepare (d:=23) (g:=3) (j:=2) (L:=3) (mods:=[9, 8, 7, 16, 23])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_9_23x1 : Row.Valid 11 51 ⟨6,9,23⟩ :=
  Row.certifyTrial (d:=1) ready6_9_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
