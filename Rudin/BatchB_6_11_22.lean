/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_11_22 : Pattern := ⟨6,11,22,by decide,by decide,by decide⟩

theorem ready6_11_22 : c6_11_22.Ready 37 :=
  c6_11_22.prepare (d:=2) (g:=11) (j:=2) (L:=3) (mods:=[5, 8, 3, 16, 9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_11_22x1 : Row.Valid 11 51 ⟨6,11,22⟩ :=
  Row.certifyTrial (d:=1) ready6_11_22 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
