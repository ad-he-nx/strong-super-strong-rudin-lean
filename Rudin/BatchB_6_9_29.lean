/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_9_29 : Pattern := ⟨6,9,29,by decide,by decide,by decide⟩

theorem ready6_9_29 : c6_9_29.Ready 40 :=
  c6_9_29.prepare (d:=29) (g:=3) (j:=2) (L:=3) (mods:=[9, 8, 32, 5, 29])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_9_29x1 : Row.Valid 11 51 ⟨6,9,29⟩ :=
  Row.certifyTrial (d:=1) ready6_9_29 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
