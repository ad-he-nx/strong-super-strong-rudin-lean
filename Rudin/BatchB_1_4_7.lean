/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_7 : Pattern := ⟨1,4,7,by decide,by decide,by decide⟩

theorem ready1_4_7 : c1_4_7.Ready 64 :=
  c1_4_7.prepare (d:=7) (g:=2) (j:=2) (L:=3) (mods:=[9])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_4_7x4 : Row.Valid 11 51 ⟨4,16,28⟩ :=
  Row.certifyTrial (d:=4) ready1_4_7 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
