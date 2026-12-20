/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_11_18 : Pattern := ⟨3,11,18,by decide,by decide,by decide⟩

theorem ready3_11_18 : c3_11_18.Ready 47 :=
  c3_11_18.prepare (d:=22) (g:=3) (j:=2) (L:=3) (mods:=[5, 9, 7, 16])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_11_18x1 : Row.Valid 11 51 ⟨3,11,18⟩ :=
  Row.certifyTrial (d:=1) ready3_11_18 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
