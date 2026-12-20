/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c6_13_21 : Pattern := ⟨6,13,21,by decide,by decide,by decide⟩

theorem ready6_13_21 : c6_13_21.Ready 63 :=
  c6_13_21.prepare (d:=273) (g:=1) (j:=2) (L:=3) (mods:=[9, 7, 8, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row6_13_21x1 : Row.Valid 11 51 ⟨6,13,21⟩ :=
  Row.certifyTrial (d:=1) ready6_13_21 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
