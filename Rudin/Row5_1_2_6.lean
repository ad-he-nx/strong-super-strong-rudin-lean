/- Module and visibility declarations added for Lean 4.35.0. -/
module

public import Rudin.FastParent

@[expose] public section


namespace Rudin.Elliptic.Tables

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def c1_2_6 : Pattern := ⟨1,2,6,by decide,by decide,by decide⟩

theorem ready1_2_6 : c1_2_6.Ready 49 :=
  c1_2_6.fastReady_sound (d:=3) (g:=2) (j:=2) (L:=3) (mods:=[5, 3, 9])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem row1_2_6x2_5 : Row.Valid 7 26 ⟨2,4,12⟩ :=
  Row.certify (d:=2) ready1_2_6 (by decide +kernel) (by decide) (by decide)


end Rudin.Elliptic.Tables
