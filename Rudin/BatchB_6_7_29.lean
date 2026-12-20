/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_7_29 : Pattern := ⟨6,7,29,by decide,by decide,by decide⟩

theorem ready6_7_29 : c6_7_29.Ready 44 :=
  c6_7_29.prepare (d:=203) (g:=1) (j:=2) (L:=3) (mods:=[8, 3, 7, 16, 9, 29])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_7_29x1 : Row.Valid 11 51 ⟨6,7,29⟩ :=
  Row.certifyTrial (d:=1) ready6_7_29 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
