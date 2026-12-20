/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_11_24 : Pattern := ⟨1,11,24,by decide,by decide,by decide⟩

theorem ready1_11_24 : c1_11_24.Ready 44 :=
  c1_11_24.prepare (d:=66) (g:=2) (j:=2) (L:=3) (mods:=[8, 5, 9, 16, 11, 13])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_11_24x1 : Row.Valid 11 51 ⟨1,11,24⟩ :=
  Row.certifyTrial (d:=1) ready1_11_24 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
