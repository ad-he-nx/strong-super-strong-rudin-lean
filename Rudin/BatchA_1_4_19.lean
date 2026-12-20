/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_19 : Pattern := ⟨1,4,19,by decide,by decide,by decide⟩

theorem ready1_4_19 : c1_4_19.Ready 45 :=
  c1_4_19.fastReady_sound (d:=19) (g:=2) (j:=2) (L:=3) (mods:=[9, 5, 8, 16, 19])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_4_19x1 : Row.Valid 9 51 ⟨1,4,19⟩ :=
  Row.certifyTrial (d:=1) ready1_4_19 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
