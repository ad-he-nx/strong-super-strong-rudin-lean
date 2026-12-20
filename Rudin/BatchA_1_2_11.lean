/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_11 : Pattern := ⟨1,2,11,by decide,by decide,by decide⟩

theorem ready1_2_11 : c1_2_11.Ready 58 :=
  c1_2_11.fastReady_sound (d:=22) (g:=1) (j:=2) (L:=3) (mods:=[8, 5])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_2_11x1 : Row.Valid 9 51 ⟨1,2,11⟩ :=
  Row.certifyTrial (d:=1) ready1_2_11 (by decide +kernel) (by decide) (by decide)

theorem row1_2_11x2 : Row.Valid 9 51 ⟨2,4,22⟩ :=
  Row.certifyTrial (d:=2) ready1_2_11 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
