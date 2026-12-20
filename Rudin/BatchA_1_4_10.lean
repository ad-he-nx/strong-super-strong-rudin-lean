/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_4_10 : Pattern := ⟨1,4,10,by decide,by decide,by decide⟩

theorem ready1_4_10 : c1_4_10.Ready 44 :=
  c1_4_10.fastReady_sound (d:=10) (g:=2) (j:=2) (L:=3) (mods:=[5, 8, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_4_10x1 : Row.Valid 9 51 ⟨1,4,10⟩ :=
  Row.certifyTrial (d:=1) ready1_4_10 (by decide +kernel) (by decide) (by decide)

theorem row1_4_10x2 : Row.Valid 9 51 ⟨2,8,20⟩ :=
  Row.certifyTrial (d:=2) ready1_4_10 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
