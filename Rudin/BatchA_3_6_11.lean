/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c3_6_11 : Pattern := ⟨3,6,11,by decide,by decide,by decide⟩

theorem ready3_6_11 : c3_6_11.Ready 52 :=
  c3_6_11.fastReady_sound (d:=66) (g:=1) (j:=2) (L:=3) (mods:=[9, 5, 8, 11])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row3_6_11x1 : Row.Valid 9 51 ⟨3,6,11⟩ :=
  Row.certifyTrial (d:=1) ready3_6_11 (by decide +kernel) (by decide) (by decide)

theorem row3_6_11x2 : Row.Valid 9 51 ⟨6,12,22⟩ :=
  Row.certifyTrial (d:=2) ready3_6_11 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
