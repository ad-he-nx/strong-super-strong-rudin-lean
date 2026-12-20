/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_9_11 : Pattern := ⟨1,9,11,by decide,by decide,by decide⟩

theorem ready1_9_11 : c1_9_11.Ready 47 :=
  c1_9_11.fastReady_sound (d:=11) (g:=3) (j:=2) (L:=3) (mods:=[3, 8, 11, 16])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_9_11x1 : Row.Valid 9 51 ⟨1,9,11⟩ :=
  Row.certifyTrial (d:=1) ready1_9_11 (by decide +kernel) (by decide) (by decide)

theorem row1_9_11x2 : Row.Valid 9 51 ⟨2,18,22⟩ :=
  Row.certifyTrial (d:=2) ready1_9_11 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
