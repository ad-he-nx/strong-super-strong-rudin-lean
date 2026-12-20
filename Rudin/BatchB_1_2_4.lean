/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_4 : Pattern := ⟨1,2,4,by decide,by decide,by decide⟩

theorem ready1_2_4 : c1_2_4.Ready 56 :=
  c1_2_4.prepare (d:=2) (g:=2) (j:=2) (L:=3) (mods:=[3, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row1_2_4x6 : Row.Valid 11 51 ⟨6,12,24⟩ :=
  Row.certifyTrial (d:=6) ready1_2_4 (by decide +kernel) (by decide) (by decide)

theorem row1_2_4x7 : Row.Valid 11 51 ⟨7,14,28⟩ :=
  Row.certifyTrial (d:=7) ready1_2_4 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
