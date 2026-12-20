/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_12_16 : Pattern := ⟨3,12,16,by decide,by decide,by decide⟩

theorem ready3_12_16 : c3_12_16.Ready 41 :=
  c3_12_16.prepare (d:=3) (g:=8) (j:=2) (L:=3) (mods:=[9, 8])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_12_16x1 : Row.Valid 11 51 ⟨3,12,16⟩ :=
  Row.certifyTrial (d:=1) ready3_12_16 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
