/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.Trial

@[expose] public section


namespace Rudin.Elliptic.Tables.PA

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_11_15 : Pattern := ⟨1,11,15,by decide,by decide,by decide⟩

theorem ready1_11_15 : c1_11_15.Ready 55 :=
  c1_11_15.fastReady_sound (d:=165) (g:=1) (j:=2) (L:=3) (mods:=[5, 8, 3, 7, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_11_15x1 : Row.Valid 9 51 ⟨1,11,15⟩ :=
  Row.certifyTrial (d:=1) ready1_11_15 (by decide +kernel) (by decide) (by decide)

end Rudin.Elliptic.Tables.PA
