/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Hot

@[expose] public section


namespace Rudin.Elliptic.Tables.PB

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_14_19 : Pattern := ⟨3,14,19,by decide,by decide,by decide⟩

theorem ready3_14_19 : c3_14_19.Ready 47 :=
  c3_14_19.prepare (d:=266) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 7, 9, 11])
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row3_14_19x1 : Row.Valid 11 51 ⟨3,14,19⟩ :=
  Row.certifyTrial (d:=1) ready3_14_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PB
