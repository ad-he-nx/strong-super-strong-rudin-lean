/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_11_23 : Pattern := ⟨6,11,23,by decide,by decide,by decide⟩

theorem ready6_11_23 : c6_11_23.Ready 50 :=
  c6_11_23.prepare (d:=253) (g:=1) (j:=2) (L:=3) (mods:=[3, 8, 5, 32])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_11_23x1 : Row.Valid 11 51 ⟨6,11,23⟩ :=
  Row.certifyTrial (d:=1) ready6_11_23 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
